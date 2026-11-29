#!/usr/bin/env node
/**
 * 编程猫社区聊天服务器
 * 端口: 3002 (独立运行，不干扰64mowan)
 * 数据文件: codemao_data/ 目录
 */

const express = require('express');
const http = require('http');
const https = require('https');
const os = require('os');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const nodemailer = require('nodemailer');
const { WebSocketServer } = require('ws');
const moderation = require('./moderation');
const blockSanitize = require('./block-sanitize');
const { spawn } = require('child_process');   // ★ 2026-10-18：拉起 K4 后端渲染服务   // ★ 2026-09-23：积木消息（别人发来的 HTML 字符串）入库前清洗

// ===== 敏感词拦截工具 =====
// 对用户生成内容（消息/帖子/评论/公告）做保守判定
// 策略：命中违禁词 -> 打码为*** + 返回 moderated:true；未命中 -> 原样返回
// ★ 返回值新增 hits（[{word,category,n}]）供调用方决定「要不要送审」。
function checkModeration(text, label) {
    if (!text) return { pass: true, masked: text || '', moderated: false, hits: [] };
    const m = moderation.mask(text);
    if (m.count > 0) {
        console.log('[MOD] 打码 ' + label + ': ' + String(text).substring(0, 50) + ' -> ' + m.masked.substring(0, 50));
        return { pass: true, masked: m.masked, moderated: true, hits: m.hits || [] };
    }
    return { pass: true, masked: text, moderated: false, hits: [] };
}

/* ★ wr33l：论坛帖「自动放行 vs 送审」的统一判定。
 *   用户原话：「每个帖子都要经过管理员审核很麻烦」→ 命中违禁词才送审，没命中直接发布。
 *   返回 { status, hits, moderated }：
 *     - 有命中：status='pending'（进管理员队列，作者自己可见），内容已打码
 *     - 无命中：status='published'（直接放行）
 *   ⚠️ 已经 published 的老帖重编辑时若又命中，要退回 pending 重新审，
 *      否则作者可以把被驳回的内容改成脏话绕过去。 */
function forumPostGate(title, content) {
    const mt = checkModeration(title || '', '论坛帖标题');
    const mc = checkModeration(content || '', '论坛帖正文');
    const hits = (mt.hits || []).concat(mc.hits || []);
    return {
        title: mt.masked,
        content: mc.masked,
        status: hits.length ? 'pending' : 'published',
        hits: hits,
        moderated: hits.length > 0
    };
}

const PORT = Number(process.env.PORT) || 3003;
const DATA_DIR = path.join(__dirname, 'codemao_data');

// 确保数据目录存在
if (!fs.existsSync(DATA_DIR)) fs.mkdirSync(DATA_DIR, { recursive: true });
const CHAT_IMG_DIR = path.join(DATA_DIR, 'chat_images');
if (!fs.existsSync(CHAT_IMG_DIR)) fs.mkdirSync(CHAT_IMG_DIR, { recursive: true });
const USER_BG_DIR = path.join(__dirname, 'public', 'chatcrx', 'user_bg');
if (!fs.existsSync(USER_BG_DIR)) fs.mkdirSync(USER_BG_DIR, { recursive: true });

// ===== 邮件发送配置 =====
// 路径可用环境变量 MAIL_CONFIG_FILE 覆盖（便于本地测试）
const MAIL_CONFIG_FILE = process.env.MAIL_CONFIG_FILE || '/etc/64mowan/mail-config.json';
let _mailTransport = null; // 兼容旧引用：指向 safety 账号的 transport
const _mailTransports = {}; // accountName -> nodemailer transporter（按账号缓存）

// 通知/协作类邮件专用账号（notifaction@codechat.codemao.cn）
// 第三方客户码由管理员提供；若 mail-config.json 提供 accounts.notify 则以配置为准
const NOTIFY_MAIL_DEFAULT = {
    user: process.env.NOTIFY_MAIL_USER || 'notifaction@codechat.codemao.cn',
    /* 开源版本：密码必须通过环境变量或 /etc/64mowan/mail-config.json 提供。
       不要把密码写进代码 —— 仓库是公开的。 */
    pass: process.env.NOTIFY_MAIL_PASS || ''
};

// 邮件分类 -> 发件账号 映射
//   safety    : 安全/账号相关（邮箱验证、安全提醒、解绑确认）—— 沿用原 safety 账号
//   notifaction: 通知/协作相关（邀请、加入、申请、审批结果、投稿结果）—— 走 notifaction 账号
const MAIL_CATEGORY_ACCOUNT = {
    verify: 'safety',     // 邮箱绑定验证
    security: 'safety',   // 安全提醒
    unbind: 'safety',     // 解绑确认（安全事件）
    join: 'notifaction',  // 邀请/加入协作通知 + 审批结果通知申请方
    apply: 'notifaction', // 收到协作申请通知作者
    submission: 'notifaction', // 首页投稿审批结果
    privacy: 'notifaction',  // 隐私政策变更（合规，必须发，绕过偏好）
    notify: 'notifaction' // 默认通知类
};
// 未列出的分类默认回退到 notifaction（通知/协作是绝大多数场景）
function getCategoryAccount(category) {
    if (category && MAIL_CATEGORY_ACCOUNT[category]) return MAIL_CATEGORY_ACCOUNT[category];
    return 'notifaction';
}

// 各账号发件显示名（仅展示用，不影响路由）
const MAIL_ACCOUNT_NAME = {
    safety: 'CodeChat 安全',
    notifaction: 'CodeChat 通知'
};

/**
 * mail-config.json 格式：
 * {
 *   "host": "smtp.example.com",
 *   "port": 465,
 *   "secure": true,
 *   "user": "postmaster@codechat.codemao.64mowan.top",
 *   "pass": "your-smtp-password-or-api-key",
 *   "from": "\"CodeChat\" <postmaster@codechat.codemao.64mowan.top>"
 * }
 * 若文件不存在或配置不完整，邮件功能禁用（bind-request 返回友好提示）。
 */
function loadMailConfig() {
    try {
        if (fs.existsSync(MAIL_CONFIG_FILE)) {
            const cfg = JSON.parse(fs.readFileSync(MAIL_CONFIG_FILE, 'utf-8'));
            if (cfg && cfg.host && cfg.port && cfg.user && cfg.pass) return cfg;
        }
    } catch (e) { console.error('[MAIL] 配置加载失败:', e.message); }
    return null;
}

// 已知国内 SMTP 证书链不完整的 host 白名单（仅对这些 host 放宽 TLS 校验）
const _TLS_RELAX_HOSTS = [
    'smtp.qq.com', 'smtp.exmail.qq.com',
    'smtp.163.com', 'smtp.126.com',
    'smtp.aliyun.com', 'smtpdm.aliyun.com',
    'smtp.sina.net', 'smtp.sohu.com'
];

/**
 * 解析某账号的完整 SMTP 配置（合并顶层配置 + accounts[账号] 覆盖 + 内置默认）
 * @param {string} accountName - 'safety' | 'notifaction'
 * @returns {object|null} { host, port, secure, user, pass, transport, siteUrl }
 */
function getAccountCfg(accountName) {
    const cfg = loadMailConfig();
    if (!cfg) return null;
    // safety 账号即顶层默认配置
    if (accountName === 'safety' || !accountName) {
        return {
            host: cfg.host, port: cfg.port, secure: cfg.secure,
            user: cfg.user, pass: cfg.pass,
            transport: cfg.transport, siteUrl: cfg.siteUrl,
            tlsRejectUnauthorized: cfg.tlsRejectUnauthorized
        };
    }
    // notifaction 等扩展账号
    const acc = (cfg.accounts && cfg.accounts[accountName]) || {};
    if (accountName === 'notifaction') {
        // 未显式配置时回退到内置默认（账号 + 第三方客户码）
        var user = acc.user || NOTIFY_MAIL_DEFAULT.user;
        var pass = acc.pass || NOTIFY_MAIL_DEFAULT.pass;
        if (!user || !pass) return null;
        return {
            host: acc.host || cfg.host,
            port: (acc.port != null ? acc.port : cfg.port),
            secure: (acc.secure != null ? acc.secure : cfg.secure),
            user: user, pass: pass,
            transport: acc.transport || cfg.transport,
            siteUrl: cfg.siteUrl,
            tlsRejectUnauthorized: (acc.tlsRejectUnauthorized != null ? acc.tlsRejectUnauthorized : cfg.tlsRejectUnauthorized)
        };
    }
    // 其它自定义账号：必须完整配置
    if (!acc.host || !acc.user || !acc.pass) return null;
    return {
        host: acc.host, port: acc.port, secure: acc.secure,
        user: acc.user, pass: acc.pass,
        transport: acc.transport, siteUrl: cfg.siteUrl,
        tlsRejectUnauthorized: acc.tlsRejectUnauthorized
    };
}

/** 取某账号的发件地址（RFC 5322 格式字符串，强制显示名，防止 SMTP 服务器覆写为用户名） */
function getFromForAccount(accountName, displayName) {
    const acc = getAccountCfg(accountName);
    const address = acc ? acc.user : (loadMailConfig() && loadMailConfig().user);
    const name = displayName || (MAIL_ACCOUNT_NAME[accountName] || 'CodeChat');
    // 用 RFC 5322 字符串格式而非 {name,address} 对象——部分企业邮箱 SMTP（如阿里云）
    // 会忽略对象格式的 name 字段，直接用认证用户名作为显示名
    return '"' + name.replace(/"/g, '') + '" <' + address + '>';
}

function _buildTransport(accountName, acc) {
    // 测试/开发用：jsonTransport 只构建邮件不真正发送（便于本地验证路由）
    if (acc.transport === 'json') {
        console.log('[MAIL] 🧪 使用 jsonTransport（不实际发送）account=' + accountName);
        return nodemailer.createTransport({ jsonTransport: true });
    }
    try {
        var host = (acc.host || '').toLowerCase();
        var relaxTls = _TLS_RELAX_HOSTS.some(function(h) { return host === h || host.endsWith('.' + h); });
        if (acc.tlsRejectUnauthorized === false) relaxTls = true;
        if (acc.tlsRejectUnauthorized === true) relaxTls = false;
        if (relaxTls) {
            console.warn('[MAIL] ⚠️ TLS 证书校验已放宽（host=' + acc.host + ', account=' + accountName + '）— 存在中间人风险，请尽快修正证书链');
        }
        var t = nodemailer.createTransport({
            host: acc.host,
            port: acc.port,
            secure: acc.secure !== false,
            auth: { user: acc.user, pass: acc.pass },
            tls: { rejectUnauthorized: !relaxTls }
        });
        console.log('[MAIL] ✅ SMTP 已连接(' + accountName + '):', acc.host + ':' + acc.port, '(TLS校验=' + (!relaxTls ? 'ON' : 'OFF') + ')');
        return t;
    } catch (e) {
        console.error('[MAIL] Transport 创建失败(' + accountName + '):', e.message);
        return null;
    }
}

/** 按账号名获取（并缓存）transport */
function getMailTransportForAccount(accountName) {
    if (_mailTransports[accountName]) return _mailTransports[accountName];
    const acc = getAccountCfg(accountName);
    if (!acc) return null;
    const t = _buildTransport(accountName, acc);
    if (t) _mailTransports[accountName] = t;
    return t;
}

/** 兼容旧调用：默认返回 safety 账号 transport */
function getMailTransport() {
    return getMailTransportForAccount('safety');
}

// ===== 邮件配置热重载：监听 mail-config.json 变更，自动重建 transport =====
let _mailConfigMtime = 0;
function _initMailConfigWatch() {
    try {
        if (!fs.existsSync(MAIL_CONFIG_FILE)) return;
        _mailConfigMtime = fs.statSync(MAIL_CONFIG_FILE).mtimeMs;
        fs.watch(MAIL_CONFIG_FILE, function(event) {
            if (event !== 'change') return;
            try {
                var newMtime = fs.statSync(MAIL_CONFIG_FILE).mtimeMs;
                if (newMtime <= _mailConfigMtime) return; // 防重复触发
                _mailConfigMtime = newMtime;
                console.log('[MAIL] 🔄 检测到配置变更，重建 SMTP transport...');
                // 销毁所有账号的旧连接（如果有）
                Object.keys(_mailTransports).forEach(function(k) {
                    try { _mailTransports[k].close(); } catch(e) {}
                    delete _mailTransports[k];
                });
                _mailTransport = null;
                // 立即预创建（验证新配置是否可用）
                var testTransport = getMailTransport();
                if (testTransport) {
                    console.log('[MAIL] ✅ 配置热重载成功');
                } else {
                    console.error('[MAIL] ❌ 新配置无效，保持离线状态直到修复');
                }
            } catch(e) {
                console.error('[MAIL] 配置热重载异常:', e.message);
            }
        });
        console.log('[MAIL] 🔍 已启用配置热重载监听:', MAIL_CONFIG_FILE);
    } catch(e) {
        console.warn('[MAIL] 配置文件监听初始化失败（非致命）:', e.message);
    }
}

// ===== 邮件发送失败重试队列（指数退避，最多 3 次）=====
const _mailRetryQueue = [];       // { mailOptions, attempt, nextAttemptAt, category, createdAt }
const RETRY_MAX_ATTEMPTS = 3;     // 含首次发送，最多重试 2 次
const RETRY_BASE_DELAY = 5000;    // 首次重试 5s，第二次 15s（×3）
let _retryTimer = null;

/**
 * 安全发送邮件：成功则 resolve；失败则自动入队重试（不阻塞调用方）
 * @param {object} mailOptions - nodemailer mailOptions
 * @param {string} [category] - 邮件分类（用于日志）
 * @returns {Promise}
 */
function sendMailWithRetry(mailOptions, category) {
    return new Promise(function(resolve, reject) {
        var accountName = getCategoryAccount(category);
        var transport = getMailTransportForAccount(accountName);
        if (!transport) return reject(new Error('邮件服务未配置 (' + accountName + ')'));
        // 未显式指定发件人时，按账号自动补全 from（显示名 + 地址）
        if (!mailOptions.from) {
            mailOptions.from = getFromForAccount(accountName);
        }
        transport.sendMail(mailOptions, function(err, info) {
            if (err) {
                console.error('[MAIL-RETRY] 发送失败，入队重试 (' + (category || '') + ', account=' + accountName + '):', err.message);
                _enqueueRetry(mailOptions, category, accountName);
                // 调用方收到 reject 但邮件会在后台重试
                return reject(err);
            }
            console.log('[MAIL] ✅ 邮件已发送 →', mailOptions.to, '(cat=' + (category || '') + ', account=' + accountName + ', from=' + (mailOptions.from.address || mailOptions.from) + ')');
            resolve(info);
        });
    });
}

/** 入队 */
function _enqueueRetry(mailOptions, category, accountName) {
    _mailRetryQueue.push({
        mailOptions: mailOptions,
        attempt: 1,
        nextAttemptAt: Date.now() + RETRY_BASE_DELAY,
        category: category || 'unknown',
        accountName: accountName || getCategoryAccount(category),
        createdAt: Date.now()
    });
    _ensureRetryTimer();
}

/** 确保重试定时器运行 */
function _ensureRetryTimer() {
    if (_retryTimer) return;
    _retryTimer = setInterval(function() { _processRetryQueue(); }, 3000); // 每 3 秒检查一次
    // 不 unref——需要保持进程活跃来处理重试
}

/** 处理重试队列 */
function _processRetryQueue() {
    var now = Date.now();
    var stillPending = [];
    var failedPermanent = [];
    for (var i = 0; i < _mailRetryQueue.length; i++) {
        var item = _mailRetryQueue[i];
        if (now < item.nextAttemptAt) { stillPending.push(item); continue; }
        if (item.attempt >= RETRY_MAX_ATTEMPTS) {
            failedPermanent.push(item);
            continue;
        }
        // 执行重试
        (function(it) {
            var transport = getMailTransportForAccount(it.accountName);
            if (!transport) {
                // transport 不可用，延迟到下次再试
                it.nextAttemptAt = Date.now() + RETRY_BASE_DELAY * Math.pow(3, it.attempt);
                stillPending.push(it);
                return;
            }
            transport.sendMail(it.mailOptions, function(err) {
                if (err) {
                    it.attempt++;
                    it.nextAttemptAt = Date.now() + RETRY_BASE_DELAY * Math.pow(3, it.attempt);
                    console.warn('[MAIL-RETRY] 第 ' + it.attempt + '/' + RETRY_MAX_ATTEMPTS + ' 次重试失败 (' + it.category + ', account=' + it.accountName + '):', err.message);
                    if (it.attempt < RETRY_MAX_ATTEMPTS) {
                        _mailRetryQueue.push(it); // 重新入队
                    } else {
                        console.error('[MAIL-RETRY] ❌ 最终失败，丢弃 (' + it.category + ', account=' + it.accountName + ') to=' + it.mailOptions.to + ':', err.message);
                    }
                } else {
                    console.log('[MAIL-RETRY] ✅ 重试成功 (' + it.category + ') →', it.mailOptions.to, '(第' + it.attempt + '次)');
                }
            });
        })(item);
    }
    // 替换队列（已处理的移除，待重试的保留）
    _mailRetryQueue.length = 0;
    for (var j = 0; j < stillPending.length; j++) _mailRetryQueue.push(stillPending[j]);
    // 报告永久失败的
    for (var k = 0; k < failedPermanent.length; k++) {
        var fp = failedPermanent[k];
        console.error('[MAIL-RETRY] 💀 最终失败(' + fp.category + ') to=' + fp.mailOptions.to + ' — 已达到最大重试次数');
    }
    // 队列空时可以停止定时器节省资源
    if (_mailRetryQueue.length === 0 && _retryTimer) {
        clearInterval(_retryTimer);
        _retryTimer = null;
    }
}

// ★ 2026-09-22：招募帖封面可能是「本地文件名」（上传转存）或「编程猫 CDN 直链」（新版不再转存）。
//   本地名必须确认文件真的在，否则前端拿到 404 → 破图。
/* ★ wr33i：作者没传封面时，退回第一张介绍图 —— 用户实拍「这个也没有封面」。 */
function _recruitFirstIntro(images) {
    if (!Array.isArray(images)) return '';
    for (var i = 0; i < images.length; i++) {
        var r = _recruitCoverRef(images[i]) ||
            (typeof images[i] === 'string' && /^https?:\/\//i.test(images[i]) ? images[i] : '');
        if (r) return r;
    }
    return '';
}
function _recruitCoverRef(coverImage) {
    var s = String(coverImage == null ? '' : coverImage).trim();
    if (!s) return '';
    if (/^https?:\/\//i.test(s)) return safeImgUrl(s) || '';
    try {
        var fp = safeJoin(RECRUIT_IMG_DIR, s);
        return (fp && fs.existsSync(fp)) ? ('/api/kitten4/recruitment/images/' + s) : '';
    } catch (e) { return ''; }
}

// ===== email-join token 单次使用标记（防重放）=====
const _usedEmailJoinTokens = new Set(); // 已使用的 email-join token（内存，重启清空——token 本身 24h 过期）

/**
 * 标记 email-join token 为已使用
 * @param {string} token - base64url 编码的 token
 */
function markEmailJoinTokenUsed(token) {
    _usedEmailJoinTokens.add(token);
    // 定期清理（保留 25 小时 > token 的 24h 有效期）
    if (_usedEmailJoinTokens.size > 10000) { // 防内存泄漏：超过 1 万条时清理
        var dummy = new Set(_usedEmailJoinTokens); // 浅拷贝避免迭代中修改
        // 简单策略：直接清空（重启也会清空；正常流量不会积累这么多）
        _usedEmailJoinTokens.clear();
        console.log('[EMAIL-JOIN] 🧹 已清理使用过的 token 缓存（超过 10000 条）');
    }
}

/**
 * 检查 email-join token 是否已被使用
 * @param {string} token
 * @returns {boolean}
 */
function isEmailJoinTokenUsed(token) {
    return _usedEmailJoinTokens.has(token);
}

// ===== 邮箱验证 token 存储（内存 Map，重启即失效——合理：验证链接有时效）=====
const EMAIL_VERIFY_TOKENS = new Map(); // key=token → { userId, email, expiresAt, createdAt }
const EMAIL_TOKEN_TTL = 15 * 60 * 1000; // 15 分钟有效
const EMAIL_TOKEN_LEN = 48; // crypto.randomBytes(24) → 48 hex chars

function genEmailToken(userId, email) {
    const token = crypto.randomBytes(EMAIL_TOKEN_LEN / 2).toString('hex'); // 48 hex = 24 bytes
    EMAIL_VERIFY_TOKENS.set(token, {
        userId: String(userId),
        email: String(email).toLowerCase().trim(),
        expiresAt: Date.now() + EMAIL_TOKEN_TTL,
        createdAt: Date.now()
    });
    // 清理过期 token（每次生成时顺手清理）
    const now = Date.now();
    EMAIL_VERIFY_TOKENS.forEach((v, k) => { if (now > v.expiresAt) EMAIL_VERIFY_TOKENS.delete(k); });
    return token;
}

// 安全删除聊天图片（防目录穿越）
function deleteChatImage(imgRef) {
    if (!imgRef || typeof imgRef !== 'string') return;
    const fname = path.basename(imgRef.replace(/^.*\//, ''));
    if (!fname || fname.includes('..') || fname.includes('/')) return;
    const fp = path.join(CHAT_IMG_DIR, fname);
    try {
        if (fs.existsSync(fp)) {
            fs.unlinkSync(fp);
            console.log(`[CHAT_IMG] 🗑️ 已删除图片: ${fname}`);
        }
        // ★ 2026-10-11：删文件的同时把「账号存储空间」的记账也扣掉。
        //   之前只删磁盘不扣账 —— 撤回/自动清理后存储用量永远不降。
        //   文件不存在时也照样扣（顺手清掉历史幽灵记录）。
        try { _usRemove(fp); } catch(e) {}
    } catch(e) { console.error(`[CHAT_IMG] 删除失败 ${fname}:`, e.message); }
}

// ★ 2026-10-11 存储账本对账：记录指向的文件已不在磁盘上 → 直接销账。
//   兜底所有漏网场景（手动删文件、历史 bug 遗留的幽灵记录）。
//   启动跑一次 + 每 6 小时一次，与孤儿图片扫描同频。
function _usReconcile() {
    try {
        var d = _usAll(), changed = false, cleaned = 0;
        for (var uid in d) {
            var f = d[uid] && d[uid].files;
            if (!f) continue;
            for (var p in f) {
                var ok = false;
                try { ok = fs.existsSync(p); } catch (e) {}
                if (!ok) { delete f[p]; changed = true; cleaned++; }
            }
        }
        if (changed) { _usSave(d); console.log('[USER_STORE] 对账销账 ' + cleaned + ' 条幽灵记录'); }
    } catch (e) {}
}

const app = express();
app.use(express.json({ limit: '10mb' }));
// ===== 2026-09-16 签名会话（替换可伪造的明文 codechat_uid）=====
// 背景：codechat_uid 是明文 uid cookie，JS 可读写 → 任何人在官网按 F12 改成别人的 id 就能冒充。
// 现在服务端用密钥签发 HMAC 票据 codechat_token（HttpOnly），鉴权只认票据。
// 兼容开关：codemao_data/auth_config.json 里 {"allowLegacy":true|false}（热加载，10 秒缓存）。
//   过渡期保持 true（老版本扩展还能用）；确认所有人都更新后再改 false 才算真正收口。
const _AUTH_SECRET_FILE = path.join(DATA_DIR, 'auth_secret.json');
const _AUTH_CONFIG_FILE = path.join(DATA_DIR, 'auth_config.json');
const AUTH_TTL_MS = 30 * 24 * 3600 * 1000;
let _AUTH_SECRET = null;
function _authSecret() {
    if (_AUTH_SECRET) return _AUTH_SECRET;
    try {
        if (fs.existsSync(_AUTH_SECRET_FILE)) {
            const j = JSON.parse(fs.readFileSync(_AUTH_SECRET_FILE, 'utf8'));
            if (j && j.secret) { _AUTH_SECRET = String(j.secret); return _AUTH_SECRET; }
        }
    } catch (e) {}
    _AUTH_SECRET = crypto.randomBytes(48).toString('base64url');
    try { fs.writeFileSync(_AUTH_SECRET_FILE, JSON.stringify({ secret: _AUTH_SECRET, createdAt: Date.now() }), { mode: 0o600 }); } catch (e) {}
    console.log('[AUTH] 已生成新的会话签名密钥');
    return _AUTH_SECRET;
}
let _authCfgCache = { at: 0, allowLegacy: true };
function _allowLegacyAuth() {
    try {
        const now = Date.now();
        if (now - _authCfgCache.at > 10000) {
            _authCfgCache.at = now;
            if (fs.existsSync(_AUTH_CONFIG_FILE)) {
                const j = JSON.parse(fs.readFileSync(_AUTH_CONFIG_FILE, 'utf8'));
                _authCfgCache.allowLegacy = !(j && j.allowLegacy === false);
            } else { _authCfgCache.allowLegacy = true; }
        }
    } catch (e) {}
    return _authCfgCache.allowLegacy !== false;
}
function _signSession(uid) {
    const exp = Date.now() + AUTH_TTL_MS;
    const payload = String(uid) + '.' + exp;
    const sig = crypto.createHmac('sha256', _authSecret()).update(payload).digest('base64url');
    return payload + '.' + sig;
}
function _verifySession(token) {
    try {
        if (!token || typeof token !== 'string' || token.length > 400) return null;
        const parts = token.split('.');
        if (parts.length !== 3) return null;
        const uid = parts[0], exp = parseInt(parts[1], 10);
        if (!uid || !exp || Date.now() > exp) return null;
        const want = crypto.createHmac('sha256', _authSecret()).update(uid + '.' + exp).digest('base64url');
        const a = Buffer.from(parts[2]), b = Buffer.from(want);
        if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) return null;
        return { uid: uid, exp: exp };
    } catch (e) { return null; }
}
function _readAuthToken(req) {
    try {
        /* ★★★ 2026-11-08：支持 Authorization: Bearer（扩展 SW 的 fetch 不带 cookie，
           用 chrome.cookies 拿 token 后显式带 header → 绕开 SameSite/host_permissions 问题） */
        const auth = String(req.headers['authorization'] || '');
        if (/^Bearer\s+/i.test(auth)) return auth.replace(/^Bearer\s+/i, '').trim();
        const m = (req.headers.cookie || '').match(/(?:^|;\s*)codechat_token=([^;]+)/);
        return m ? decodeURIComponent(m[1]) : '';
    } catch (e) { return ''; }
}
function _legacyUid(req) {
    try {
        const m = (req.headers.cookie || '').match(/(?:^|;\s*)codechat_uid=([^;]+)/);
        return m ? decodeURIComponent(m[1]) : '';
    } catch (e) { return ''; }
}
function _setSessionCookies(res, uid) {
    try {
        const tok = _signSession(uid);
        /* ★ 2026-11-29：改为 host-only（与扩展 2.7.1.4 保持一致）。
           扩展侧已把 codechat_token/codechat_uid 收窄为官网主机专属；
           服务端若继续写 Domain=.64mowan.top，会与扩展写的同名 host-only cookie 并存，
           浏览器两个都发 → 服务端可能读到旧的那个 → 表现为「莫名掉登录」。
           实测确认：只有 codechat.codemao.64mowan.top 使用 chatcrx 站点，
           www.64mowan.top 是主站、不依赖这两个 cookie。 */
        const attrs = '; Path=/; Secure; SameSite=None; Max-Age=' + Math.floor(AUTH_TTL_MS / 1000);
        res.append('Set-Cookie', 'codechat_token=' + tok + attrs + '; HttpOnly');
        res.append('Set-Cookie', 'codechat_uid=' + encodeURIComponent(uid) + attrs);
        /* 清理老版本写下的域级同名 cookie：不删的话浏览器会同时发 host-only 与域级两份，
           服务端可能读到旧的那个。Max-Age=0 立即失效，只对 .64mowan.top 作用域生效。 */
        try {
            res.append('Set-Cookie', 'codechat_token=; Path=/; Domain=.64mowan.top; Secure; SameSite=None; Max-Age=0; HttpOnly');
            res.append('Set-Cookie', 'codechat_uid=; Path=/; Domain=.64mowan.top; Secure; SameSite=None; Max-Age=0');
        } catch (e) {}
        return tok;
    } catch (e) { return ''; }
}
// 当前请求的身份：优先验证签名的会话票据；没有票据时（过渡期）才回退到明文 codechat_uid
function _reqUid(req) {
    try {
        const t = _readAuthToken(req);
        if (t) {
            const s = _verifySession(t);
            if (s) {
                let uid = String(s.uid);
                // ★ CC 层 v2：旧 uid → 新号段（全部 HTTP 鉴权统一走这里，幂等）
                if (/^\d+$/.test(uid) && !_ccIsNewUid(uid)) {
                    const nu = _ccGetOrCreate('sq:' + uid);
                    _ccLegacyUpgradeIfNeeded(uid, nu);
                    uid = nu;
                } else if (/^cc_/.test(uid)) {
                    const nu = _ccGetOrCreate('pc:' + uid.slice(3));
                    _ccLegacyUpgradeIfNeeded(uid, nu);
                    uid = nu;
                }
                return uid;
            }
        }
        // 明文 legacy uid（旧客户端过渡）：同样升级
        const lu = _allowLegacyAuth() ? _legacyUid(req) : '';
        if (lu && /^\d+$/.test(lu) && !_ccIsNewUid(lu)) {
            const nu = _ccGetOrCreate('sq:' + lu);
            _ccLegacyUpgradeIfNeeded(lu, nu);
            return nu;
        }
        return lu;
    } catch (e) { return ''; }
}
function _reqGate(req, userId) {
    var self = _reqUid(req);
    if (!self) return false;
    if (String(self) === String(userId)) return true;
    // ★ CC 层 v2：旧客户端传的 userId 是编程猫 uid，而 self 已是 ccUid → 归一化后比对（防 403）
    try { if (_ccNormalizeUid(userId) === String(self)) return true; } catch (e) {}
    return false;
}
// 来源白名单：自家所有 *.64mowan.top 站点、编程猫社区页面（插件注入场景）、扩展本体。
// 第三方恶意站点无法伪造 Origin/Referer（浏览器强制），据此阻断跨站伪造请求。
function _reqOriginOk(req) {
    var o = '';
    try { o = String(req.headers.origin || '') + ' ' + String(req.headers.referer || ''); } catch (e) { return false; }
    if (!o.trim()) return false;
    if (/https:\/\/([a-z0-9-]+\.)*64mowan\.top(\/|\s|$)/i.test(o)) return true;
    // ★ 2026-09-13：编程猫各站都可能注入扩展（shequ / kitten4 / kn ...），统一放行 *.codemao.cn，
    //   否则 kitten4 页面点“全部已读”会因来源不在白名单被 403。
    if (/https:\/\/([a-z0-9-]+\.)*codemao\.cn(\/|\s|$)/i.test(o)) return true;
    // ★ 2026-11-01：PICKCAT 面板注入（cc 身份层），放行 pickcat.dao3.fun
    if (/^https:\/\/pickcat\.dao3\.fun(\/|\s|$)/i.test(o)) return true;
    if (/chrome-extension:\/\//i.test(o)) return true;
    return false;
}
// 身份校验：cookie 精确匹配本人，或来源在白名单（自家站点/社区页/扩展）
function _reqAllowed(req, userId) {
    return _reqGate(req, userId) || _reqOriginOk(req);
}

// ===== 2026-09-14 安全加固：IDOR / 上传 / XSS =====
// 敏感写操作身份校验：请求 cookie 里的 codechat_uid 必须等于目标 uid。
// （旧代码大量接口只拿 body 里的 userId 当身份 → 任何人改个 uid 就能操作别人的数据）
function _reqSelf(req, userId) {
    var self = _reqUid(req);
    if (!self || !userId) return false;
    if (String(self) === String(userId)) return true;
    // ★ CC 层 v2：旧客户端传编程猫 uid、self 已是 ccUid → 同一账号的归一化比对
    try { if (_ccNormalizeUid(userId) === String(self)) return true; } catch (e) {}
    return false;
}

/* ══════════════════════════════════════════════════════════════════════════
 * ★ 2026-10-11 安全加固（wr53）：身份伪造 / 越权破坏 / 滥用
 * 背景：审计发现一批接口把「我是谁」直接写在请求体里（uid / authorId / senderId），
 *   服务端照着信 ⇒ 任何人冒名发帖、伪造评分、清空别人项目聊天记录。
 * 统一策略：**身份只认服务端签名会话**（codechat_token），请求体里的 uid 只能
 *   用来「声明自己是谁」，且必须与会话一致，否则一律 403。
 *
 * ★ 兼容阀（万一扩展出现回归，不用改代码也能立刻回退）：
 *   codemao_data/auth_config.json 里加 {"k4AllowNoSession": true} 即恢复旧行为，10 秒热生效。
 *   默认 false = 严格模式。**不要长期开着。**
 * ══════════════════════════════════════════════════════════════════════════ */
var _k4CfgCache = { v: null, at: 0 };
function _allowK4NoSession() {
    try {
        if (Date.now() - _k4CfgCache.at > 10000) {
            _k4CfgCache.v = null;
            try { _k4CfgCache.v = JSON.parse(fs.readFileSync(_AUTH_CONFIG_FILE, 'utf8')); } catch (e) {}
            _k4CfgCache.at = Date.now();
        }
        return !!(_k4CfgCache.v && _k4CfgCache.v.k4AllowNoSession === true);
    } catch (e) { return false; }
}
function _reqIp(req) {
    try { return String(req.ip || (req.connection && req.connection.remoteAddress) || '').slice(0, 45); } catch (e) { return ''; }
}
/* 严格身份闸：返回可信 uid；返回 '' 表示已经写过响应，调用方必须立刻 return。
 * ★ allowNoSession 只有 K4 那几个「插件可能没带 cookie」的接口才传 true
 *   —— 传了才会读 k4AllowNoSession 兼容阀。网站自己调的接口一律不传，永远严格。
 *   （2026-10-11 修：最初把兼容阀写在闸内对所有调用生效，导致网站侧也被放行。） */
function _strictUid(req, res, claimed, label, allowNoSession) {
    var me = _reqUid(req);
    if (!me) {
        if (allowNoSession && _allowK4NoSession()) {
            console.log('[SEC][compat] ' + label + ' 无会话，兼容模式放行 claimed=' + claimed);
            return String(claimed || '');
        }
        console.log('[SEC] ' + label + ' 拒绝：无会话 ip=' + _reqIp(req));
        res.status(403).json({ error: 'no_session', msg: '无权操作：请先在官网登录 CodeChat（或重开编辑器页面同步登录态）' });
        return '';
    }
    if (claimed && String(claimed) !== String(me)) {
        // ★ CC 层 v2：旧客户端声明的是编程猫 uid、me 已是 ccUid → 同一账号放行（防 403 风暴）
        if (_ccNormalizeUid(claimed) === String(me)) return String(me);
        console.log('[SEC] ' + label + ' 拒绝：声明身份与服务端会话不一致 claimed=' + claimed + ' session=' + me);
        res.status(403).json({ error: 'uid_mismatch', msg: '无权操作：身份不一致' });
        return '';
    }
    return String(me);
}
/* 安全事件通知：发给**所有**管理员（不只超管），同一事件 10 分钟内最多 2 条，防止被刷爆 */
function _notifyAllAdmins(title, body, key) {
    try {
        if (key && !rateLimit('secnoti_' + key, 2, 10 * 60 * 1000)) return;
        var admins = (typeof ADMIN_USERS !== 'undefined' && ADMIN_USERS && Array.isArray(ADMIN_USERS.admins)) ? ADMIN_USERS.admins : [];
        admins.forEach(function (a) {
            if (!a || !a.id) return;
            try {
                addNotification({
                    toUserId: String(a.id), type: 'admin_security',
                    title: title, body: body, link: '/admin', fromNickname: '安全中心'
                });
            } catch (e) {}
        });
        console.log('[SEC][通知] ' + title + ' | ' + body);
    } catch (e) {}
}
/* ── K4 项目归属：projectId → ownerUid ──
 * 服务端此前没有任何「这个项目是谁的」的记录，所以没法判越权。
 * 现在：① 招募帖作者是最强证据（有就直接采信）；② 否则首次操作即认领并锁定。 */
var K4_OWNER_FILE = path.join(DATA_DIR, 'k4_owners.json');
function _k4OwnersRead() {
    try { var d = JSON.parse(fs.readFileSync(K4_OWNER_FILE, 'utf8')); return (d && typeof d === 'object') ? d : {}; } catch (e) { return {}; }
}
function _k4OwnersWrite(d) { try { fs.writeFileSync(K4_OWNER_FILE, JSON.stringify(d, null, 2), 'utf8'); } catch (e) {} }
function _k4OwnerJudge(pid, uid) {
    var id = String(pid || '');
    if (!id) return 'no';
    // ① 招募帖作者 —— 权威来源
    try {
        var post = (typeof recruitPostLatestByWorkId === 'function') ? recruitPostLatestByWorkId(id) : null;
        if (post && post.post && post.post.authorId) {
            var owner = String(post.post.authorId);
            var d0 = _k4OwnersRead();
            if (!d0[id] || String(d0[id].uid) !== owner) { d0[id] = { uid: owner, at: Date.now(), src: 'recruit' }; _k4OwnersWrite(d0); }
            return _ccUidEq(owner, uid) ? 'yes' : 'no';   // ★ CC 层 v2
        }
    } catch (e) {}
    // ② 已认领记录
    var d = _k4OwnersRead();
    if (d[id] && d[id].uid) return _ccUidEq(d[id].uid, uid) ? 'yes' : 'no';   // ★ CC 层 v2
    // ③ 首次操作 = 认领（之后锁定，别人再改就是 no）
    d[id] = { uid: String(uid), at: Date.now(), src: 'claim' };
    _k4OwnersWrite(d);
    console.log('[SEC][K4] 项目 ' + id + ' 首次认领作者 = ' + uid);
    return 'yes';
}
/* K4 项目写操作闸：会话 + 身份一致 + 项目归属 */
function _k4OwnerGuard(req, res, pid, claimed, label) {
    var me = _strictUid(req, res, claimed, label, true);
    if (!me) return '';
    if (_allowK4NoSession() && !_reqUid(req)) return me;   // 兼容模式不校验归属
    if (_k4OwnerJudge(pid, me) !== 'yes') {
        console.log('[SEC] ' + label + ' 拒绝：非项目作者 uid=' + me + ' project=' + pid);
        res.status(403).json({ error: 'not_owner', msg: '无权操作：只有该作品的作者可以执行此操作' });
        return '';
    }
    return me;
}
// ★ 2026-09-19 消息引用：只保留紧凑快照（id/昵称/摘要/是否图片），截断超长文本，防止被当作传播媒介
function _cleanQuote(q) {
    try {
        if (!q || typeof q !== 'object') return null;
        const id = String(q.id || '').slice(0, 60);
        const name = String(q.name || '').slice(0, 40);
        let text = String(q.text || '').replace(/\s+/g, ' ').trim().slice(0, 120);
        const image = !!q.image;
        if (!id && !text && !image) return null;
        return { id: id, name: name, text: text, image: image };
    } catch (e) { return null; }
}
// 轻量内存限流：key 在 windowMs 内最多 max 次
const _rateBuckets = new Map();
function rateLimit(key, max, windowMs) {
    try {
        var now = Date.now();
        var arr = (_rateBuckets.get(key) || []).filter(function(t) { return now - t < windowMs; });
        if (arr.length >= max) { _rateBuckets.set(key, arr); return false; }
        arr.push(now);
        _rateBuckets.set(key, arr);
        if (_rateBuckets.size > 5000) {
            for (const [k, v] of _rateBuckets) {
                if (!v.length || now - v[v.length - 1] > 3600000) _rateBuckets.delete(k);
            }
        }
        return true;
    } catch (e) { return true; }
}
// 图片 URL 白名单：防止把 `x" onerror="...` 这类属性注入写进评论头像/等级图（XSS）
const _IMG_HOST_ALLOW = /^https:\/\/([a-z0-9-]+\.)*(bcmcdn\.com|codemao\.cn|64mowan\.top)\//i;
function safeImgUrl(u) {
    var s = String(u == null ? '' : u).trim();
    if (!s || s.length > 500) return '';
    if (/["'<>\\`\s]/.test(s)) return '';   // 属性注入字符一律拒绝
    if (s.indexOf('data:') === 0) return '';
    if (!_IMG_HOST_ALLOW.test(s)) return '';
    return s;
}
// 图片魔数嗅探（客户端可以谎报 mimetype，必须看真实字节）
function sniffImageExt(buf) {
    if (!buf || buf.length < 12) return '';
    if (buf[0] === 0xFF && buf[1] === 0xD8 && buf[2] === 0xFF) return '.jpg';
    if (buf[0] === 0x89 && buf[1] === 0x50 && buf[2] === 0x4E && buf[3] === 0x47) return '.png';
    if (buf[0] === 0x47 && buf[1] === 0x49 && buf[2] === 0x46) return '.gif';
    if (buf.slice(0, 4).toString('ascii') === 'RIFF' && buf.slice(8, 12).toString('ascii') === 'WEBP') return '.webp';
    if (buf[0] === 0x42 && buf[1] === 0x4D) return '.bmp';
    return '';
}
// 校验已落盘的上传文件：真实图片才留；并把扩展名纠正为嗅探结果（防止 evil.html 冒充图片被当 HTML 渲染）
function verifyUploadedImage(filePath) {
    try {
        var fd = fs.openSync(filePath, 'r');
        var buf = Buffer.alloc(16);
        fs.readSync(fd, buf, 0, 16, 0);
        fs.closeSync(fd);
        var ext = sniffImageExt(buf);
        if (!ext) { try { fs.unlinkSync(filePath); } catch (e) {} return ''; }
        var cur = path.extname(filePath).toLowerCase();
        if (cur !== ext) {
            var want = filePath.slice(0, filePath.length - cur.length) + ext;
            try { fs.renameSync(filePath, want); return path.basename(want); } catch (e) { return path.basename(filePath); }
        }
        return path.basename(filePath);
    } catch (e) {
        try { fs.unlinkSync(filePath); } catch (e2) {}
        return '';
    }
}
// 图片响应安全头：禁止 MIME 嗅探 + 禁止脚本执行（即使被塞了 svg/html 也跑不起来）
function setImageHeaders(res) {
    res.set('X-Content-Type-Options', 'nosniff');
    res.set('Content-Security-Policy', "default-src 'none'; sandbox");
}
app.use(express.urlencoded({ limit: '10mb', extended: true }));

/* ★ 2026-10-07：【禁止发帖】统一闸门
 *   命中「发内容」类 POST 接口时，先看这个人是否处于 post/ban 处罚中；
 *   是则直接 403，不让博文/评论/招募/开源/论坛任何一处发出去。
 *   （like / fav / view / read 等不算发内容，不拦。） */
app.use(function (req, res, next) {
    try {
        if (req.method !== 'POST') return next();
        var p = String(req.path || '');
        var hit = /^\/api\/(reviews\/works|forum\/posts|opensource|kitten4\/(recruitment|message))/.test(p);
        if (!hit) return next();
        if (/\/(like|fav|view|read|preview|get)(\/|$)/.test(p)) return next();
        var uid = _reqUid(req);
        if (!uid) return next();
        var pun = _blockingPostPunishment(uid);
        if (pun) {
            return res.status(403).json(Object.assign({ success: false, error: 'punish_blocked', msg: '你当前正被' + (PUN_TYPE_TEXT[pun.type] || '限制') + '，暂时无法发布内容（至 ' + _punUntilText(pun) + '）' }, _punishGatePayload(pun)));
        }
    } catch (e) {}
    next();
});

// ===== 安全防护：路径穿越 / 空字节（2026-09-13 安全加固）=====
// 背景：所有「用户可控 id 拼文件名」的地方此前都直接把字符串丢进 path.join，
// 一旦请求绕过 nginx（或 nginx 配置变更）即可 ../ 读任意文件（含 mail-config.json 等凭据）。
// 这里做两层防护：① 全局中间件拦截解码后仍含 ".." 的请求；② 各落盘点用 safeFile/safeJoin 兜底。
function safeFile(part) {
    // 单段「文件名片段」校验：禁止分隔符、空字节、".."
    const s = String(part == null ? '' : part);
    if (!s || s.length > 160) return '';
    if (s.indexOf('/') !== -1 || s.indexOf('\\') !== -1) return '';
    if (s.indexOf('\0') !== -1) return '';
    if (s.indexOf('..') !== -1) return '';
    return s;
}
function safeJoin(dir, name) {
    // 拼接后必须仍落在 dir 内，否则返回 null
    const base = path.resolve(dir);
    const full = path.resolve(base, String(name));
    if (full !== base && full.indexOf(base + path.sep) !== 0) return null;
    return full;
}
// 仅允许「纯文件名 + 图片后缀」（用于客户端传入的 coverImage / introImages）
const IMG_NAME_RE = /^[A-Za-z0-9_\-.()\u4e00-\u9fa5]+\.(jpg|jpeg|png|gif|webp|bmp)$/i;
function safeImgName(v) {
    const s = String(v == null ? '' : v).trim();
    if (!s || s.length > 180) return '';
    if (s.indexOf('..') !== -1 || s.indexOf('/') !== -1 || s.indexOf('\\') !== -1 || s.indexOf('\0') !== -1) return '';
    if (!IMG_NAME_RE.test(s)) return '';
    return s;
}
// coverImage 允许两种形态：本地安全图片名 / http(s) 链接（后者只用于 <img src>，绝不参与落盘）
function safeCoverImage(v) {
    const s = String(v == null ? '' : v).trim();
    if (!s) return '';
    if (/^https?:\/\//i.test(s)) {
        try { const u = new URL(s); if (u.protocol !== 'http:' && u.protocol !== 'https:') return ''; } catch (e) { return ''; }
        return s.length > 500 ? '' : s;
    }
    return safeImgName(s);
}
app.use((req, res, next) => {
    try {
        let p = String(req.originalUrl || req.url || '').split('?')[0].split('#')[0];
        for (let i = 0; i < 3; i++) {
            let d; try { d = decodeURIComponent(p); } catch (e) { break; }
            if (d === p) break;
            p = d;
        }
        if (p.indexOf('\0') !== -1 || p.indexOf('\\') !== -1 || /(^|[\/])\.\.([\/]|$)/.test(p)) {
            console.warn('[SEC] 拦截可疑路径: ' + String(req.originalUrl || '').substring(0, 200));
            return res.status(400).json({ success: false, msg: 'bad request' });
        }
    } catch (e) { return res.status(400).json({ success: false, msg: 'bad request' }); }
    next();
});

// ===== 数据读写 =====
function readData(name) {
    const fp = path.join(DATA_DIR, name + '.json');
    try { return JSON.parse(fs.readFileSync(fp, 'utf-8')); } catch(e) { return []; }
}
function writeData(name, data) {
    /* ★ 2026-11-08：users 的所有盘面写入口统一过滤（含绕过 _writeUsersDeferred 的调用） */
    if (name === 'users' && Array.isArray(data)) data = _ccRejectBadUsersRows(data, 'writeData');
    const fp = path.join(DATA_DIR, name + '.json');
    fs.writeFileSync(fp, JSON.stringify(data, null, 2), 'utf-8');
    if (name === 'users') _usersCache = null;
}

// ===== users.json 读缓存 + 写防抖 + 在线广播防抖 =====
// 原因：多人同时断开时 close -> _setOffline 触发 readData/writeData/_broadcastOnline，
// N 个连接断开 = N 次全量同步读写盘 + N 次全量广播(O(N^2) send)，事件循环被堵死。
// 修复：读 300ms 缓存 / 写 400ms 防抖合并 / 广播 120ms 防抖合并。
let _usersCache = null;
let _usersCacheAt = 0;
const _USERS_TTL = 300;
function _readUsersCached() {
    // ★ 2026-09-13：内存里有未落盘的改动时，它就是权威——绝不回读旧盘。
    //   旧实现会回读旧盘，把刚收到的 WS 状态丢掉 → 下游在线广播播的是旧状态，
    //   客户端要等下一次 sync（最多几秒）才纠正 → 用户感知的“切标签延迟/不匹配”。
    if (_usersWritePending) return _usersWritePending;
    const now = Date.now();
    if (!_usersCache || now - _usersCacheAt > _USERS_TTL) {
        _usersCache = readData('users');
        _usersCacheAt = now;
    }
    return _usersCache;
}
let _usersWriteTimer = null;
let _usersWritePending = null;
// ★ 2026-11-02 CC 层兜底：任何写 users.json 的入口，落盘前都做一次
//   「旧编程猫 uid → ccUid 归一 + 同人合并」。以前某个入口漏归一（status/收藏/通知等），
//   就会在 users.json 里长出「同一个人两条记录」的幽灵行 → 在线列表/私聊全部重复。
/* ★★★ 2026-11-08 拒绝空/非法 uid 写入 users.json（用户明确要求）。
   实测流程：清理完又冒出一条 id="" 的行 → 说明运行时仍有链路带着空身份在写。
   合法形态（线上 18 个真实用户统计）：1~20 位纯数字（编程猫 uid / 9 号段 ccUid），
   兼容 cc_<uuid>。其余（空串/null/undefined/"null"/非数字）一律丢弃并打印来源。 */
function _ccValidUserId(v) {
    const s = String(v == null ? '' : v).trim();
    if (!s) return false;
    if (/^[0-9]{1,20}$/.test(s)) return true;
    if (/^cc_[0-9a-fA-F-]{6,64}$/.test(s)) return true;   // 旧 pickcat-only 号段，仍算合法身份
    return false;
}
var _badUidSeen = {};   // 同一来源 5 分钟只报一次，避免刷屏
function _ccRejectBadUsersRows(arr, where) {
    if (!Array.isArray(arr)) return arr;
    const bad = arr.filter(u => u && !_ccValidUserId(u.id));
    if (bad.length) {
        const key = where + '|' + bad.map(u => JSON.stringify(u.id) + ':' + (u.nickname || '')).join(',');
        const now = Date.now();
        if (!_badUidSeen[key] || now - _badUidSeen[key] > 300000) {
            _badUidSeen[key] = now;
            console.log('[SEC][users] 拒绝写入非法身份 x' + bad.length + ' @' + where + ' 被拒=' + JSON.stringify(bad.map(u => ({ id: u.id, nick: u.nickname || '' }))).slice(0, 200));
            try { console.log('[SEC][users] 来源堆栈: ' + String(new Error().stack || '').split('\n').slice(2, 7).join(' | ')); } catch (e) {}
        }
    }
    return arr.filter(u => u && _ccValidUserId(u.id));
}
function _ccSanitizeUsersRows(arr) {
    if (!Array.isArray(arr)) return arr;
    arr = _ccRejectBadUsersRows(arr, 'sanitize');
    const byKey = new Map();
    const out = [];
    for (const u of arr) {
        if (!u) continue;
        const canon = _ccNormalizeUid(u.id);
        if (canon !== String(u.id)) { u.id = canon; }   // 旧 uid 行直接改键（幂等）
        const prev = byKey.get(canon);
        if (!prev) { byKey.set(canon, u); out.push(u); continue; }
        ['nickname', 'avatar', 'status', 'status_text', 'projectId', 'contact', 'announcement', 'signature', 'pc', 'featured', 'email', 'backgroundFromCodemao'].forEach(f => {
            if ((prev[f] === undefined || prev[f] === null || prev[f] === '') && u[f] !== undefined && u[f] !== null && u[f] !== '') prev[f] = u[f];
        });
        if (!prev.level && u.level) prev.level = u.level;
        if ((u.lastActive || 0) > (prev.lastActive || 0)) prev.lastActive = u.lastActive;
    }
    return out;
}
function _writeUsersDeferred(data) {
    data = _ccSanitizeUsersRows(data);
    _usersWritePending = data;
    // ★ 2026-09-13：立刻把读缓存指向这份最新对象——广播/HTTP 接口立即读到新状态（不必等 400ms 落盘）
    _usersCache = data; _usersCacheAt = Date.now();
    if (_usersWriteTimer) return;
    _usersWriteTimer = setTimeout(function() {
        _usersWriteTimer = null;
        if (_usersWritePending) {
            try { writeData('users', _usersWritePending); } catch(e) {}
            _usersWritePending = null;
        }
    }, 400);
}
// 全局 HTML 转义（邮件/页面渲染共用，避免 ReferenceError）
function escHtml(s) {
    return String(s == null ? '' : s)
        .replace(/&/g, '&amp;').replace(/</g, '&lt;')
        .replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}
// 写入 <script> 的字符串：转义 < > & 与 U+2028/2029，否则字符串里的 "</script>" 可提前闭合标签 → XSS
function jsStr(v) {
    return JSON.stringify(String(v == null ? '' : v))
        .replace(/</g, '\\u003c').replace(/>/g, '\\u003e').replace(/&/g, '\\u0026')
        .replace(/\u2028/g, '\\u2028').replace(/\u2029/g, '\\u2029');
}
function jsJson(v) {
    return JSON.stringify(v)
        .replace(/</g, '\\u003c').replace(/>/g, '\\u003e').replace(/&/g, '\\u0026')
        .replace(/\u2028/g, '\\u2028').replace(/\u2029/g, '\\u2029');
}

// ===== CORS 中间件 =====
// ★ 2026-09-15 修复：插件 content script 到本域的跨源请求带 credentials:'include' 时，
//   浏览器要求 ACAO 不能是通配符 * 且必须 Allow-Credentials:true（否则报 CORS 错误、请求直接失败）。
//   这里只对「来源白名单」（自家 *.64mowan.top / *.codemao.cn / chrome-extension://）回显具体 Origin，其余仍用 *。
app.use((req, res, next) => {
    var _corsOrigin = '';
    try { _corsOrigin = String(req.headers.origin || ''); } catch (e) { _corsOrigin = ''; }
    if (_corsOrigin && _reqOriginOk(req)) {
        res.header('Access-Control-Allow-Origin', _corsOrigin);
        res.header('Access-Control-Allow-Credentials', 'true');
        res.header('Vary', 'Origin');
    } else {
        res.header('Access-Control-Allow-Origin', '*');
    }
    res.header('Access-Control-Allow-Methods', 'GET, POST, PUT, DELETE, OPTIONS');
    res.header('Access-Control-Allow-Headers', 'Content-Type, Authorization');
    if (req.method === 'OPTIONS') return res.sendStatus(204);
    next();
});

// ===== HTTP API =====
// 获取在线用户列表
app.get('/api/codemao/online', (req, res) => {
    const now = Date.now();
    const users = _readUsersCached();
    const online = users.filter(u => u.online && (now - (_seenMap.get(u.id) || u.lastActive || 0)) < 120000);
    /* ★★★★★ dev304：在线列表也要去重！
       同一个人可能有多个 ccUid（实测「尖端放火」有 9140766857 和 9647484707），
       旧代码直接返回原始列表 ⇒ 用户列表里出现两个「同一个人」
       ⇒ 客户端把他当成两个用户 ⇒ 消息被算成不同人的私聊
       ⇒ 公共频道消息被塞进其中一个的私聊会话。
       现在统一走 _ccDedupeUserViews（它按别名表归一后去重）。 */
    const result = _ccDedupeUserViews(online.map(u => ({
        id: u.id,
        nickname: u.nickname || '',
        avatar: u.avatar || '',
        level: u.level || 0,
        online: true,
        lastActive: u.lastActive || 0,
        status: u.status || 'online',
        projectId: u.projectId || '',
        pc: u.pc || null,
        legacyUid: _ccLegacyOf(u.id) || null   // ★ CC 层 v2：该 ccUid 对应的编程猫 uid（菜单/主页链接用）
    })));
    res.json({ online: result, count: result.length });
});

// ===== K4 积木搜索提速遥测（2026-10-02 dev108，纯性能计数，无用户数据）=====
const _ccSearchTel = [];
app.post('/api/cc-search-telemetry', (req, res) => {
    try {
        const d = req.body || {};
        const rec = {
            t: Date.now(),
            ver: String(d.ver || '').slice(0, 32),
            fast: Number(d.fast) || 0,
            fallback: Number(d.fallback) || 0,
            ms: Number(d.ms) || 0,
            types: Number(d.types) || 0,
            stage: String(d.stage || '').slice(0, 32),
            err: String(d.err || '').slice(0, 300)
        };
        _ccSearchTel.push(rec);
        if (_ccSearchTel.length > 300) _ccSearchTel.shift();
        console.log('[CCSearchTel] ' + JSON.stringify({ ver: rec.ver, fast: rec.fast, fallback: rec.fallback, ms: rec.ms, types: rec.types, stage: rec.stage, err: rec.err }));
    } catch (e) { }
    res.json({ ok: 1 });
});
app.get('/api/cc-search-telemetry', (req, res) => {
    res.json({ count: _ccSearchTel.length, list: _ccSearchTel.slice(-60) });
});

// 获取所有注册用户
app.get('/api/codemao/users', (req, res) => {
    const users = _readUsersCached();
    const now = Date.now();
    /* ★★★★★ dev309：用户列表直接带上【三 id】（编程猫 uid / pickcat uuid / ccUid）。
       头像菜单要显示这三行。以前只能靠客户端逐个调 /api/codemao/user/:id
       去补全 ⇒ 首次打开菜单三行都是 —，而且补全逻辑还有 bug（选择器写成 div
       而实际渲染是 span ⇒ 补全后也不刷新）。
       现在列表里就带 ⇒ 菜单打开即显示正确值，不必等补全。 */
    const _um = _ccReadUidMap();
    function _pcUuidOf(ccUid) {
        try {
            const pcs = _ccIdentitiesOf(ccUid);
            if (pcs && pcs.length && pcs[0].pid) return pcs[0].pid;
        } catch (e) {}
        for (const k of Object.keys(_um || {})) {
            if (k.indexOf('pc:') === 0 && String(_um[k]) === String(ccUid)) return k.slice(3);
        }
        return null;
    }
    // 返回所有用户，标记是否在线
    const result = _ccDedupeUserViews(users.map(u => ({
        id: u.id,
        nickname: u.nickname || '用户' + u.id,
        avatar: u.avatar || '',
        level: u.level || 0,
        online: !!(u.online && (now - (_seenMap.get(u.id) || u.lastActive || 0)) < 120000),
        lastActive: u.lastActive || 0,
        status: u.status || 'online',
        pc: u.pc || null,
        legacyUid: _ccLegacyOf(u.id) || null,
        bcmId: _ccLegacyOf(u.id) || null,
        pcUuid: _pcUuidOf(u.id),
        ccUid: String(u.id)
    })));
    res.json({ users: result, count: result.length });
});

// ★ 2026-11-02 CC 层：把「编程猫 uid → ccUid」的别名表发给客户端，
//   客户端据此把历史上按编程猫 uid 存下来的私聊会话/联系人资料迁移到 ccUid 键，
//   否则升级后同一个人会在「历史私聊」里出现两条（用户反馈的「私聊全部重复」）。
/* ★★★★★ dev308【别名表必须【分字段】下发 —— 混在一起会互相覆盖】
   dev304 把三种前缀（sq: / pc: / cc:）全塞进同一个 aliases map。
   但不同客户端要的是【不同方向】的映射：
     · content.js 的 _ccCanon  ：要「任意 id → ccUid」的归一（sq/pc/cc 都要）
     · background 的 ccUid→编程猫uid 反查表：只认【编程猫 uid】！
       （它拿编程猫 uid 去查官方 API 的 honor 接口）
   混在一个 map 里 ⇒ background 构建反查表时，pc:（pickcat uuid）
   和 cc:（旧 ccUid）会【覆盖】掉正确的 sq:（编程猫 uid）⇒
   官网/pickcat 端查等级徽章时传了错的 uid ⇒ 徽章查不到（用户反馈）。

   现在【分字段】下发，语义清晰、互不干扰：
     aliases      : 任意 id → ccUid（content.js 用）
     bcmMap       : 编程猫 uid → ccUid（background 建反查表用）
     pcMap        : pickcat uuid → ccUid
     ccMap        : 旧 ccUid → ccUid
*/
app.get('/api/cc/aliases', (req, res) => {
    try {
        const map = _ccReadUidMap();
        const out = {};       // 任意 id → ccUid
        const bcmMap = {};    // 编程猫 uid → ccUid
        const pcMap = {};     // pickcat uuid → ccUid
        const ccMap = {};     // 旧 ccUid → ccUid
        Object.keys(map || {}).forEach(function (k) {
            if (!k || k.slice(-7) === '.__done') return;
            var cc = String(map[k] || '');
            if (!/^9\d{9}$/.test(cc)) return;
            if (k.indexOf('sq:') === 0) {
                var sq = k.slice(3);
                if (!sq) return;
                out[sq] = cc; bcmMap[sq] = cc;
            } else if (k.indexOf('pc:') === 0) {
                var pc = k.slice(3);
                if (!pc) return;
                out[pc] = cc; pcMap[pc] = cc;
            } else if (k.indexOf('cc:') === 0) {
                var old = k.slice(3);
                if (!old) return;
                out[old] = cc; ccMap[old] = cc;
            }
        });
        res.set('Cache-Control', 'public, max-age=300');
        res.json({
            aliases: out, count: Object.keys(out).length,
            bcmMap: bcmMap, pcMap: pcMap, ccMap: ccMap,
            bcmCount: Object.keys(bcmMap).length
        });
    } catch (e) {
        res.json({ aliases: {}, count: 0, bcmMap: {}, pcMap: {}, ccMap: {}, bcmCount: 0 });
    }
});

// 获取聊天历史（最近50条）
app.get('/api/codemao/messages', (req, res) => {
    const msgs = readData('messages');
    /* ★ dev341（合作方 PickCat 需求）：分页 + 会话过滤 + 单调 seq。
       scope=public|dm|all（缺省 all）；peerUid=私聊对方；before=游标(seq)；limit 条数；
       afterSeq=断线补齐（返回 seq>afterSeq 的消息）。 */
    const _scope = String((req.query || {}).scope || 'all');
    const _peerUid = (req.query || {}).peerUid ? String((req.query || {}).peerUid) : '';
    const _limit = Math.min(200, Math.max(1, Number((req.query || {}).limit) || 50));
    const _before = (req.query || {}).before ? Number((req.query || {}).before) || 0 : 0;
    const _afterSeq = (req.query || {}).afterSeq ? Number((req.query || {}).afterSeq) || 0 : 0;
    // 过滤已撤回和已过期的消息，只返回有效消息
    const now = Date.now();
    const validMsgs = (Array.isArray(msgs) ? msgs : []).filter(m =>
        m && !m.recalled && !m.deleted && (!m.expiresAt || m.expiresAt > now)
    );
    /* seq：服务端按存储顺序生成单调递增序号（time*1000 + 同毫秒内索引）。
       老消息无 seq 字段也按 time 兜底生成，保证游标/排序稳定。 */
    function _seqOf(m, i) {
        if (m.seq && Number.isFinite(Number(m.seq))) return Number(m.seq);
        var t = Number(m.time) || 0;
        return t * 1000 + (i % 1000);
    }
    validMsgs.forEach(function (m, i) { if (!m.seq) m._seqCalc = _seqOf(m, i); });
    function _seq(m) { return m.seq ? Number(m.seq) : (m._seqCalc || 0); }
    // ★ 2026-09-18 隐私加固：私聊只返回「与请求者相关」的；公共频道对所有人生效。
    //   旧行为：无鉴权直接返回最近 50 条（含别人的私聊）→ 任何人不带 cookie 就能读别人私信。
    let _me = '';
    try { _me = String(_reqUid(req) || ''); } catch (e) { _me = ''; }
    if (!_me) {
        const _q = (req.query && req.query.userId) ? String(req.query.userId) : '';
        if (_q && _reqSelf(req, _q)) _me = _q;
    }
    let visible = validMsgs.filter(function (m) {
        if (!m.to) return true;              // 公共频道
        if (!_me) return false;              // 身份不明：私聊一律不给
        return _ccUidEq(m.senderId, _me) || _ccUidEq(m.to, _me);
    });
    /* ★ dev341：scope / peerUid 过滤（私聊按对话对象精确过滤） */
    if (_scope === 'public') visible = visible.filter(function (m) { return !m.to; });
    else if (_scope === 'dm' || _peerUid) {
        visible = visible.filter(function (m) {
            if (!m.to) return false;
            return _peerUid ? (_ccUidEq(m.to, _peerUid) || _ccUidEq(m.senderId, _peerUid)) : true;
        });
    }
    /* ★ dev341：游标过滤 —— before(seq) 取更早；afterSeq 取更新（断线补齐） */
    if (_before) visible = visible.filter(function (m) { return _seq(m) < _before; });
    if (_afterSeq) visible = visible.filter(function (m) { return _seq(m) > _afterSeq; });
    // ★ CC 层 v2：请求者若是旧客户端（query.userId = 编程猫 uid，非 9 号段）→
    //   历史消息按它的视角翻译 senderId（否则旧客户端 isMine 判定失败 → 历史双份/他人视角）
    /* ★★★★★ dev299：不再改写 to。
       旧逻辑 `if (o.to && o.to === _me) o.to = _qUid;` 把「发给我的私聊」的 to
       从 ccUid 改成【客户端自报的编程猫 uid】。而这个 _qUid 是客户端传的
       query.userId —— 客户端传错/传成别人的 uid 时，所有「发给我的私聊」
       的 to 就指向了错的人 ⇒ 客户端按 to 归会话时全乱
       ⇒ 表现为「公共频道的消息全跑到私聊里」。

       现在：to 永远是服务端权威的 ccUid（客户端认双 ID，能正确判定归属），
       只改写 senderId（那只是显示视角）。 */
    /* ★ dev341：按 seq 升序取最后 limit 条（分页）；记录 hasMore/游标 */
    var _sorted = visible.slice().sort(function (a, b) { return _seq(a) - _seq(b); });
    var _hasMore = _sorted.length > _limit;
    var _page = _hasMore ? _sorted.slice(_sorted.length - _limit) : _sorted;
    let _out = _page;
    const _qUid = (req.query && req.query.userId) ? String(req.query.userId) : '';
    /* ★ dev338：不再把 senderId 翻译成客户端自报的旧 uid —— 那会破坏「senderId 是稳定 ccUid」的契约。
       旧客户端靠消息里的 fromMe / senderProvider 判定归属（dev302+ 已带），不再依赖 senderId 形态。 */
    /* ★★★★★ dev302【历史消息也带服务端权威的归属标记】
       和 WS 广播一致：toMe / fromMe 由服务端按【请求者的真实身份】判定，
       客户端不用再靠别名表猜「这是不是发给我的」。
       toMe   = 收件人是请求者
       fromMe = 发送人是请求者
       公共频道消息两者都是 false —— 客户端据此确定走公共渲染路径。

       ★ dev338（合作方反馈「历史消息缺少稳定的本人标识」）强化：
         ① 身份兜底：无 cookie 时用 query.userId 经归一后作为 _me（请求者本人）；
         ② 用 _ccUidEq 比对（senderId 可能是编程猫 uid / ccUid 两种形态）；
         ③ senderId 统一输出权威 ccUid，另存 senderIdRaw 保留原值兼容旧客户端；
         ④ 每条消息直带 senderProvider / senderPcUuid / senderPcLinked，
            前端头像点击无需再逐条请求 /api/cc/resolve。 */
    var _me2 = _me;
    if (!_me2 && _qUid) {
        try { _me2 = _ccResolveIdentity(_qUid).ccUid || ''; } catch (e) {}
    }
    /* 缓存每个出现过的发送者的 pc 信息，避免逐条查磁盘 */
    var _pcCache = {};
    function _pcOf(cc) {
        var k = String(cc || '');
        if (!(k in _pcCache)) _pcCache[k] = _ccPcInfoOf(k);
        return _pcCache[k];
    }
    _out = _out.map(function (m) {
        const o = Object.assign({}, m);
        var _fRaw = String(o.senderId || '');
        var _fCanon = '';
        try { _fCanon = _ccResolveIdentity(_fRaw).ccUid || _fRaw; } catch (e) { _fCanon = _fRaw; }
        o.senderIdRaw = _fRaw;                 /* 原值兼容旧客户端 */
        o.senderId = _fCanon;                  /* 权威 ccUid —— 稳定的本人标识 */
        o.seq = _seq(m);                       /* ★ dev341：单调递增序号（游标/排序/断线补齐） */
        if (!o.senderProvider) {
            try {
                var _su = (readData('users') || []).find(function (x) { return x && _ccUidEq(x.id, _fCanon); });
                o.senderProvider = (_su && _su.pc && _su.pc.uuid) ? 'pickcat' : 'shequ';
            } catch (e) { o.senderProvider = 'shequ'; }
        }
        var _pc = _pcOf(_fCanon);
        o.senderPcUuid = _pc.pcUuid;
        o.senderPcLinked = _pc.linked;
        var _t = o.to ? String(o.to) : '';
        o.toMe = !!(_me2 && _t && _ccUidEq(_t, _me2));
        o.fromMe = !!(_me2 && _ccUidEq(_fRaw, _me2));
        return o;
    });
    /* ★ dev341：分页元数据 —— nextCursor=本页最小 seq（用于拉更早），hasMore 表示还有更早 */
    var _nextCursor = _out.length ? _seq(_out[0]) : 0;
    res.json({
        messages: _out,
        hasMore: !!_hasMore,
        nextCursor: _nextCursor,
        scope: _scope,
        limit: _limit,
        total: visible.length
    });
});

/* ===== ★ dev341：私聊阅读游标 + 会话列表（合作方 PickCat 需求） ===== */
// POST /api/cc/dm/:peerUid/read —— 标记与某人的私聊全部已读（服务端权威，多端同步）
app.post('/api/cc/dm/:peerUid/read', function (req, res) {
    var me = _reqUid(req);
    var peer = String(req.params.peerUid || '');
    /* 兼容：无会话时允许 body.userId（经 _reqSelf 严格校验，合作方扩展跨源场景） */
    if (!me) {
        var claimed = String((req.body || {}).userId || '');
        if (claimed && _reqSelf(req, claimed)) me = claimed;
    }
    if (!me || !peer) return res.status(400).json({ success: false, msg: '缺少身份' });
    me = _ccResolveIdentity(me).ccUid || me;
    peer = _ccResolveIdentity(peer).ccUid || peer;
    try {
        var list = readData('messages');
        var now = Date.now(), changed = 0, lastId = '';
        (list || []).forEach(function (m) {
            if (!m || !m.to) return;
            if (!_ccUidEq(m.to, me) || !_ccUidEq(m.senderId, peer)) return;
            if (!m.read) { m.read = true; m.readAt = now; changed++; }
            lastId = m.id || lastId;
        });
        if (changed) writeData('messages', list);
        res.json({ success: true, marked: changed, lastReadMessageId: lastId, readAt: now });
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});

// GET /api/cc/dm-sessions —— 私聊会话列表（服务端按 ccUid 归一，含未读数/已读位置）
app.get('/api/cc/dm-sessions', function (req, res) {
    var me = _reqUid(req);
    var claimed = String((req.query || {}).userId || '');
    if (!me && claimed && _reqSelf(req, claimed)) me = claimed;
    if (!me) return res.status(401).json({ success: false, msg: '未登录' });
    me = _ccResolveIdentity(me).ccUid || me;
    try {
        var list = readData('messages') || [];
        var sess = {};
        list.forEach(function (m) {
            if (!m || !m.to) return;
            var peer = _ccUidEq(m.to, me) ? m.senderId : (_ccUidEq(m.senderId, me) ? m.to : '');
            if (!peer || _ccUidEq(peer, me)) return;
            peer = _ccResolveIdentity(peer).ccUid || peer;
            var s = sess[peer] || (sess[peer] = { peerUid: peer, unreadCount: 0, lastTime: 0, lastMessageId: '', lastReadMessageId: '', readAt: 0, count: 0 });
            s.count++;
            var t = Number(m.time) || 0;
            if (t > s.lastTime) { s.lastTime = t; s.lastMessageId = m.id || ''; }
            if (m.readAt && m.readAt > s.readAt) { s.readAt = m.readAt; s.lastReadMessageId = m.id || ''; }
            if (!m.read && _ccUidEq(m.to, me) && _ccUidEq(m.senderId, peer)) s.unreadCount++;
        });
        var out = Object.keys(sess).map(function (k) { return sess[k]; })
            .sort(function (a, b) { return b.lastTime - a.lastTime; });
        res.json({ success: true, sessions: out });
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});

// 用户注册/更新
app.post('/api/codemao/user', (req, res) => {
    const { nickname, avatar, level } = req.body || {};
    // ★ 2026-11-02 CC 层修复：旧客户端仍上报编程猫 uid → 必须归一成 ccUid，
    //   否则 users.json 会重新长出「同一个人两条记录」的幽灵行（在线列表/私聊全部重复）。
    const id = _ccNormalizeUid((req.body || {}).id || '');
    if (!id) return res.status(400).json({ error: 'need id' });
    // 拒绝明显的测试垃圾数据，避免污染用户表
    if (id === 'test' || nickname === 'test' || String(id).length < 4) {
        return res.status(400).json({ error: 'invalid id' });
    }
    // ★ 2026-09-13：改用内存缓存 + 防抖落盘。旧实现直接 readData+writeData：会拿一份“旧盘快照”
    //   覆盖刚收到的 WS 状态、并把读缓存置空 → 紧接着的在线广播播到旧状态（“延迟 1~2 秒”的主根因）。
    let users = _readUsersCached();
    if (!Array.isArray(users)) users = [];
    let existing = users.find(u => String(u.id) === String(id));
    /* ★ 2026-11-06 防串号（用户投诉「在线列表出现两个我，一个不是我的 ID」）：
       扩展在编程猫页面用 cookie 换当前用户，同一台机器切过账号时，
       可能把【上一个账号】的昵称/头像配上【当前账号】的 id 一起上报。
       判据：上报里带 fromUid（这次资料的来源社区 uid）时，
       若与该号已记录的 sqProfileFor / legacyUid 不一致 ⇒ 只更新在线状态，不写昵称头像。 */
    if (existing) {
        /* ★★ 2026-11-06【在线列表出现「两个我」，其中一个 ID 不是我的】
           编程猫头像 URL 文件名是 base64，解码后形如
             web_1001_<uid>_<uid>_<时间戳>_<hash>
           即【头像里嵌着它的主人 uid】。同一台机器切换过编程猫账号时，
           扩展可能拿上一个账号的昵称/头像，配上当前账号的 id 上报 ⇒ 串号。
           这里用头像里的 uid 做主判据（比 fromUid 可靠：客户端不传也能识别）。 */
        const _repSq = String((req.body || {}).fromUid || (req.body || {}).sqUid || '').trim();
        const _ownSq = _ccLegacyOf(id);
        let _avatarSq = '';
        try {
            const _m = String(avatar || '').match(/\/community\/([A-Za-z0-9_-]{20,})/);
            if (_m) {
                const _dec = Buffer.from(_m[1], 'base64').toString('utf8');
                const _mm = _dec.match(/^web_\d+_(\d+)_(\d+)_/);
                if (_mm) _avatarSq = _mm[1];
            }
        } catch (e) {}
        const _badByAvatar = !!(_avatarSq && _ownSq && _avatarSq !== _ownSq);
        const _badByUid = !!(_repSq && _ownSq && _repSq !== _ownSq);
        if (_badByAvatar || _badByUid) {
            existing.online = true;
            existing.lastActive = Date.now();
            _writeUsersDeferred(users);
            try { _broadcastOnline(); } catch(e) {}
            console.warn('[CC] 拒绝串号上报 id=' + id +
                ' ownSq=' + _ownSq + ' avatarSq=' + _avatarSq + ' repSq=' + _repSq);
            return res.json({ success: true, rejected: 'uid-mismatch',
                msg: '资料归属与账号不一致，已忽略昵称头像' });
        }
    }
    if (existing) {
        /* ★ 2026-11-04：不再「客户端报什么写什么」——pickcat 页上报的是 pickcat 头像，
           旧写法会把社区头像位（u.avatar）污染掉 → 双身份只剩一个头像。 */
        _ccApplyReportedProfile(existing, nickname, avatar, typeof level === 'number' ? level : undefined, !!(req.body && req.body.fromPickcat));
    } else {
        users.push({ id, nickname: nickname || '', avatar: avatar || '', level: level || 0, online: false, lastActive: 0 });
        _ccApplyReportedProfile(users[users.length - 1], nickname, avatar, typeof level === 'number' ? level : undefined, !!(req.body && req.body.fromPickcat));
    }
    _writeUsersDeferred(users);
    try { _broadcastOnline(); } catch(e) {}
    res.json({ success: true });
});

// 获取用户信息
// 用户主页数据缓存（外部 API 慢，缓存 60s 提升加载速度）
const _userCache = {}; // uid -> { at, data }

app.get('/api/codemao/user/:id', async (req, res) => {
    const _rawId = req.params.id;
    /* ★ 2026-11-02 用户要求：「个人主页的路由是 CCuid，如果是 bcmId 或者 pickcatUuid 就直接重定向」
       API 这里给出规范地址，前端照它 replaceState。查不到映射时回落到原值（不 404）。 */
    const _rsv = _ccResolveIdentity(_rawId);
    const uid = _rsv.ccUid || _rawId;
    // ★ CC 层 v3：前端传 ccUid（9 号段）→ 解析真实编程猫 uid 供官方 API 调用。
    //   shequ/双绑定 → 真实 uid；pickcat-only → 保持 ccUid（官方 API 判无效返回空 → 自动回落 users.json 的 pickcat 资料）。
    const _lookupUid = _ccIsNewUid(uid) ? (_ccLegacyOf(uid) || uid) : uid;
    const _isPickcatOnly = _ccIsNewUid(uid) && !_ccLegacyOf(uid);
    // 缓存命中（60s 内）
    const _ck = _userCache[uid];
    if (_ck && (Date.now() - _ck.at) < 60000) {
        // email 绑定状态实时读 users.json（覆盖缓存体），其余字段走 60s 缓存——
        // 否则绑定/解绑后 60s 内仍返回旧邮箱，导致侧栏面板"迟迟不更新"。
        const _fLoc = ((_readUsersCached() || []).find(x => _ccUidEq(x.id, uid))) || {};
        const _cached = _ck.data;
        // ★ 2026-09-13：status_text 也走实时本地值（否则刚改完 60s 内刷新还是旧文本）
        _cached.status_text = _fLoc.status_text || _cached.status_text || '';
        var _cself = _reqGate(req, uid);
        _cached.email = _cself ? ((_fLoc && _fLoc.email) || null) : null;
        _cached.emailVerified = _cself ? !!(_fLoc && _fLoc.emailVerified) : false;
        // CodeChat 用户 = 本地 users.json 有记录（用过插件/官网即算），与是否绑定邮箱无关
        _cached.is_codechat_user = !!(_fLoc && _fLoc.id);
        /* ★ 2026-11-02：缓存体里的「重定向来源 / 规范地址 / 资料视图」必须按**本次请求的原始 id**
           重算，否则用 bcmId 访问命中缓存时前端拿不到 canonicalUrl（重定向就失效了）。 */
        _cached.ccUid = String(uid);
        _cached.canonicalId = String(uid);
        _cached.canonicalUrl = '/user/' + encodeURIComponent(uid);
        _cached.redirectedFrom = _rsv.changed ? String(_rawId) : null;
        _cached.profileView = _ccProfileView(uid, _fLoc, {});
        _cached.profileSource = (_fLoc && _fLoc.profileSource) || 'codemao';
        _cached.manualNickname = (_fLoc && _fLoc.manualNickname) || '';
        _cached.manualAvatar = (_fLoc && _fLoc.manualAvatar) || '';
        _cached.signature = (_fLoc && _fLoc.signature) || _cached.signature || '';
        _cached.featured = (function () {
            var f = (_fLoc && _fLoc.featured) || {};
            var o = { kind: f.kind || '', ids: Array.isArray(f.ids) ? f.ids : [] };
            if (Array.isArray(f.groups)) o.groups = f.groups;
            return o;
        })();
        return res.json(_cached);
    }
    const users = _readUsersCached() || [];
    const local = users.find(x => _ccUidEq(x.id, uid)) || {};   // ★ CC 层 v3：新旧 uid 都认

    // ===== 1. 用户详情（官方API，无需cookie）—— 与 honor 并行 =====
    var userInfo = null;
    var userStats = {};
    var honorPromise = fetch('https://api.codemao.cn/creation-tools/v1/user/center/honor?user_id=' + encodeURIComponent(_lookupUid), {
        headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Referer': 'https://shequ.codemao.cn/' }
    }).then(function(r2x){ return r2x.ok ? r2x.json() : Promise.reject(new Error('honor ' + r2x.status)); }).catch(function(){ return null; });
    try {
        const controller = new AbortController();
        const tid = setTimeout(() => controller.abort(), 10000);
        const r = await fetch('https://api.codemao.cn/api/user/info/detail/' + encodeURIComponent(_lookupUid), {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)' },
            signal: controller.signal
        });
        clearTimeout(tid);
        if (r.ok) {
            const data = await r.json();
            const d = data.data || data;
            if (d && d.userInfo) {
                userInfo = d.userInfo.user || {};
                userStats = {
                    praiseTimes: d.userInfo.praiseTimes || 0,
                    viewTimes: d.userInfo.viewTimes || 0,
                    collectionTimes: d.userInfo.collectionTimes || 0,
                    forkedTimes: d.userInfo.forkedTimes || 0
                };
            }
        }
    } catch(e) {
        console.log('[USER] 官方用户详情API失败:', e.message);
    }

    // ===== 2. 粉丝数 + 关注数 + 真实等级（荣誉中心API，与 detail 并行已发起）=====
    var fansTotal = 0;
    var followingTotal = 0;
    var honorLevel = null; // 真实等级（author_level），优先于 detail 的 level
    var honorExtra = {}; // 荣誉中心额外字段（关注状态/工作室等）
    try {
        const d2 = await honorPromise;
        if (d2) {
            fansTotal = (d2.fans_total != null) ? Number(d2.fans_total) : (d2.fansCount || 0);
            followingTotal = (d2.attention_total != null) ? Number(d2.attention_total) : (d2.attentionCount || 0);
            if (d2.author_level != null) honorLevel = Number(d2.author_level);
            // 关注状态/工作室等信息（透传给前端）
            honorExtra = {
                attention_status: !!d2.attention_status,
                subject_id: d2.subject_id != null ? Number(d2.subject_id) : 0,
                work_shop_name: d2.work_shop_name || '',
                work_shop_level: d2.work_shop_level != null ? Number(d2.work_shop_level) : 0,
                like_score: d2.like_score || 0,
                collect_score: d2.collect_score || 0,
                fork_score: d2.fork_score || 0,
                block_total: d2.block_total || 0,
                re_created_total: d2.re_created_total || 0,
                collected_total: d2.collected_total || 0,
                collect_times: d2.collect_times || 0,
                liked_total: d2.liked_total || 0,
                view_times: d2.view_times || 0
            };
        }
    } catch(e) {
        console.log('[USER] 荣誉中心API失败:', e.message);
        // 回退：尝试旧的 fans/followers 端点（无 cookie 时失败，仅作兜底）
        try {
            const r2b = await fetch('https://api.codemao.cn/creation-tools/v1/user/fans?user_id=' + encodeURIComponent(_lookupUid) + '&offset=0&limit=1', {
                headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)' }
            });
            if (r2b.ok) { const d2b = await r2b.json(); fansTotal = (d2b.data && d2b.data.total != null) ? d2b.data.total : (d2b.total || 0); }
        } catch(e2) {}
    }

    // ===== 2.5 工作室详情（/web/shops/<workshop_id>，无 cookie 可访问，n_users 为真实人数）=====
    var studioInfo = null;
    if (honorExtra.subject_id > 0) {
        try {
            const r4 = await fetch('https://api.codemao.cn/web/shops/' + encodeURIComponent(honorExtra.subject_id), {
                headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Referer': 'https://shequ.codemao.cn/' }
            });
            if (r4.ok) {
                const d4 = await r4.json();
                const sd = d4.data || d4;
                if (sd && sd.id) {
                    studioInfo = {
                        id: Number(sd.shop_id || sd.id),
                        name: sd.name || '',
                        logo: sd.logo_url || '',
                        n_users: sd.n_users || 0,
                        total_score: sd.total_score || 0,
                        n_works: sd.n_works || 0,
                        n_views: sd.n_views || 0,
                        n_likes: sd.n_likes || 0,
                        level: sd.level != null ? Number(sd.level) : 0,
                        description: sd.description || ''
                    };
                }
            }
        } catch(e) { console.log('[USER] 工作室详情失败:', e.message); }
    }

    // ===== 3. 用户信息等级补充（荣誉中心 author_level 已有，此处无需重复）=====
    // 合并返回
    const body = {
        id: uid,
        nickname: (userInfo && userInfo.nickname) || local.nickname || ('用户' + uid),
        avatar: (userInfo && userInfo.avatar) || local.avatar || '',
        level: (honorLevel != null) ? honorLevel : ((userInfo && userInfo.level) || local.level || 0),
        bio: (userInfo && userInfo.description) || local.bio || '',
        // "我正在做什么" —— ★ 2026-09-13：优先用本站在 users.json 里存的值（用户就是在官网这个输入框改的）；
        //   官方 doing 仅作兜底。旧写法是官方优先 → 官方侧一旦是旧值/乱码（例如 "???????"），
        //   用户在官网改完刷新就被官方值盖回去（"改了不生效/刷新就没了"）。
        status_text: local.status_text || (userInfo && userInfo.doing) || '',
        // ★ 2026-09-20：个人主页「联系我」（QQ/微信/邮箱）与置顶公告（≤200 字，存 users.json）
        contact: {
            qq: (local && local.contact && local.contact.qq) || '',
            wechat: (local && local.contact && local.contact.wechat) || '',
            email: (local && local.contact && local.contact.email) || ''
        },
        announcement: (local && local.announcement) || '',
        announcement_at: (local && local.announcement_at) || 0,
        /* ★ wr14（2026-10-06）个人资料回传，供主页展示（闭环：编辑→保存→主页可见）
         * 性别/生日/签名都存在 users.json（本地），编程猫不提供这三项。 */
        gender: (local && local.gender) || '',
        birthday: (local && local.birthday) || '',
        signature: (local && local.signature) || '',
        /* ★ wr16：资料来源标记。主页据此决定显示编程猫签名还是 CodeChat 手写签名
           （用户要求：手动填写时**替换**编程猫那行，不要多出一行）。
           取值 'codemao'（默认）/ 'manual' */
        signatureSource: (local && local.signatureSource) || 'codemao',
        /* 编程猫原始签名（选 A 时主页显示它）*/
        codemaoSignature: (local && local.codemaoSignature) || '',
        /* ★ wr18：作者精选（主页最右侧一栏）；★ 2026-10-06 支持多选 → 一并返回 groups */
        featured: (function () {
            var f = (local && local.featured) || {};
            var out = { kind: f.kind || '', ids: Array.isArray(f.ids) ? f.ids : [] };
            if (Array.isArray(f.groups)) out.groups = f.groups;
            return out;
        })(),
        showBackground: (local && typeof local.showBackground === 'boolean')
            ? local.showBackground
            : (function(){ try { return fs.existsSync(path.join(USER_BG_DIR, 'bg_' + String(uid).replace(/[^0-9]/g, '') + '.jpg')); } catch(e){ return false; } })(),
        // 统计数据（来自官方API）
        fans_count: fansTotal,
        following_count: followingTotal,
        likes_count: userStats.praiseTimes || 0,
        view_count: userStats.viewTimes || 0,
        collection_count: userStats.collectionTimes || 0,
        works_count: 0, // 由作品列表API获取
        forked_count: userStats.forkedTimes || 0,
        // 关注状态/工作室/CodeChat用户标记（透传）
        attention_status: honorExtra.attention_status || false,
        studio: studioInfo || (honorExtra.work_shop_name ? { name: honorExtra.work_shop_name, n_users: 0, total_score: 0, id: 0 } : null),
        // CodeChat 用户标记：本地 users.json 有记录即算（用过插件/官网），绑定邮箱是可选功能，不是判定条件
        is_codechat_user: !!(local && local.id),
        // ★ CC 层 v3：cc 身份视图（官网多身份登录/主页身份标识用）
        ccUid: uid,
        isPickcatOnly: _isPickcatOnly,
        // ★ 2026-11-02：主页规范路由（前端发现 /user/<非ccUid> 时直接 replace 到这里）
        canonicalUrl: '/user/' + encodeURIComponent(uid),
        canonicalId: String(uid),
        redirectedFrom: _rsv.changed ? String(_rawId) : null,
        /* ★ 2026-11-02 统一资料视图：主页只按 ccUid 取一份，两边 ID 一起给；
           资料来源（编程猫 / PICKCAT / 自己写）由用户在编辑页选择，与环境无关。 */
        profileView: _ccProfileView(uid, local, {}),
        /* ★ 2026-11-03：身份存在性 —— 「如果只有 pickcat/shequ 那么就显示对应头像，单个。
           如果双身份，那么在哪里都是显示大头像+小头像！」前端据此决定画 1 个还是 2 个头像。 */
        identityCount: (function () {
            var _n = 0;
            if (_ccLegacyOf(uid) || (local && local.legacyUid) || (!_ccIsNewUid(uid) && uid)) _n++;
            try { if (_ccIdentitiesOf(uid).length) _n++; } catch (e) {}
            return _n;
        })(),
        hasShequ: !!(function () { return _ccLegacyOf(uid) || (local && local.legacyUid) || (!_ccIsNewUid(uid) && uid); })(),
        hasPickcat: (function () { try { return _ccIdentitiesOf(uid).length > 0; } catch (e) { return false; } })(),
        /* ★ 2026-11-03：功能权限（pickcat-only 只有发帖 + 大家都来评可用） */
        caps: _ccCapsOf(uid, null),
        ccProviders: (function () {
            // shequ 侧：优先反查映射，其次 users.json 里持久化的 legacyUid
            var _sq = _ccLegacyOf(uid) || (local && local.legacyUid) || (_ccIsNewUid(uid) ? null : uid);
            var out = { shequ: _sq ? { uid: String(_sq), nickname: (local && local.nickname) || '', avatar: (local && local.avatar) || '', level: (local && local.level) || 0 } : null, pickcat: null };
            try {
                var _pcs = _ccIdentitiesOf(uid);
                if (_pcs.length) out.pickcat = { uuid: _pcs[0].pid, nickname: ((local && local.pc) || {}).nickname || ( _pcs[0].profile || {}).username || '', avatar: ((local && local.pc) || {}).avatar || (_pcs[0].profile || {}).avatar || '', level: ((local && local.pc) || {}).level || (_pcs[0].profile || {}).level || 0, profile: _pcs[0].profile || null };
            } catch (e) {}
            return out;
        })(),
        // 邮箱绑定状态（来自本地 users.json，官方API不返回）
        email: _reqGate(req, uid) ? ((local && local.email) || null) : null,
        emailVerified: _reqGate(req, uid) ? !!(local && local.emailVerified) : false,
        honor_extra: honorExtra,
        /* ★ wr16：背景图 URL **永远返回**（文件存在就给），
         *   开关只由独立的 showBackground 控制主页显不显示。
         *   ★ wr14 我在这里判断 showBackground===false 就返回空 ⇒ 资料页预览也没了
         *   （用户实拍「关闭背景图，编辑页就不显示背景图」）—— 那是错的。*/
        /* ★ 2026-11-04 修复（用户实拍「点从 PICKCAT 获取背景完全没反应」）：
           旧规则是「只要上传过 bg_<uid>.jpg 就永远优先」→ pickcatBackground 存进去了
           但永远显示不出来，看起来就像假的。
           正解：新增 backgroundSource 显式三选一（upload / codemao / pickcat），
           默认 upload（保持老用户现有观感不变），选了哪个就取哪个。 */
        banner_url: (function () {
            try {
                var _bfp = path.join(USER_BG_DIR, 'bg_' + String(uid).replace(/[^0-9]/g, '') + '.jpg');
                var _hasUpload = fs.existsSync(_bfp);
                var _uploadUrl = _hasUpload ? ('/user_bg/bg_' + String(uid).replace(/[^0-9]/g, '') + '.jpg?t=' + fs.statSync(_bfp).mtimeMs) : '';
                var _pcBg = (local && local.pickcatBackground) || '';
                // pickcat 背景跨站会被 CORP 拦成破图 → 出口层统一走本站代理
                var _pcBgProxy = _pcBg ? _ccPickcatAssetProxy(_pcBg) : '';
                /* ★ 2026-11-05：关联被关闭 ⇒ 背景不能用 pickcat 侧的图（默认开启不受影响） */
                var _linkBg = _ccLinkEnabled(uid);
                var _src = (local && local.backgroundSource) || (_uploadUrl ? 'upload' : (_pcBg && _linkBg ? 'pickcat' : 'codemao'));
                if (_src === 'pickcat' && !_linkBg) _src = _uploadUrl ? 'upload' : 'codemao';
                if (_src === 'pickcat' && _pcBgProxy) return _pcBgProxy;
                if (_src === 'codemao') return (local && local.backgroundFromCodemao) || _uploadUrl || '';
                return _uploadUrl || _pcBgProxy || (local && local.backgroundFromCodemao) || '';
            } catch (e) { return ''; }
        })(),
        backgroundSource: (local && local.backgroundSource) || 'upload',
        /* ★ 2026-11-02：资料来源三选一 + 手填资料 + 两侧 ID（主页一次拿到全部） */
        profileSource: (local && local.profileSource) || 'codemao',
        manualNickname: (local && local.manualNickname) || '',
        manualAvatar: (local && local.manualAvatar) || '',
        pickcatBackground: (local && local.pickcatBackground) || '',
        /* ★ 2026-11-05【个人主页编辑操作重复 / 切不回去】
           以前前端用 banner_url 反推「有没有上传过图」，而 banner_url 是
           服务端按**当前 backgroundSource** 算出来的 ⇒ 一旦切到「编程猫」，
           banner_url 变成编程猫的图，「自己上传」按钮立刻变灰 ⇒ 死锁。
           现在把三个来源的「有没有素材」拆成独立标志，互不影响。 */
        hasUploadBackground: (function () {
            try {
                var _bfp = path.join(USER_BG_DIR, 'bg_' + String(uid).replace(/[^0-9]/g, '') + '.jpg');
                return fs.existsSync(_bfp);
            } catch (e) { return false; }
        })(),
        hasCodemaoBackground: !!(local && local.backgroundFromCodemao),
        hasPickcatBackground: !!(local && local.pickcatBackground),
        backgroundFromCodemao: (local && local.backgroundFromCodemao) || ''
    };
    _userCache[uid] = { at: Date.now(), data: body };
    return res.json(body);
});

// POST /api/codemao/user/:id/status —— 保存"我正在做什么"
app.post('/api/codemao/user/:id/status', (req, res) => {
    const uid = req.params.id;
    const { status_text } = req.body || {};
    // ★ 2026-09-14 安全：只能改自己的状态（cookie 身份匹配）
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作' });
    var users = _readUsersCached();
    if (!Array.isArray(users)) users = [];
    var idx = users.findIndex(x => x.id === uid);
    if (idx >= 0) {
        users[idx].status_text = (status_text || '').slice(0, 100);
        _writeUsersDeferred(users);
        // ★ 2026-09-13：作废该用户主页缓存，否则刷新后 60s 内仍显示旧状态
        try { delete _userCache[uid]; } catch(e) {}
        return res.json({ success: true, status_text: users[idx].status_text });
    }
    // 不存在则创建
    users.push({ id: uid, status_text: (status_text || '').slice(0, 100) });
    _writeUsersDeferred(users);
    try { delete _userCache[uid]; } catch(e) {}
    res.json({ success: true, status_text: status_text });
});

// GET /api/codemao/user/:id/collections —— 代理用户收藏列表
// ★ 2026-09-20：保存个人主页的「联系我」+「置顶公告」（仅本人，公告 ≤200 字）
app.post('/api/codemao/user/:id/profile-card', (req, res) => {
    const uid = req.params.id;
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作' });
    const b = req.body || {};
    const c = b.contact || {};
    function _clean(v, max) {
        return String(v == null ? '' : v).replace(/[\u0000-\u001f\u007f]/g, '').trim().slice(0, max);
    }
    const contact = {
        qq: _clean(c.qq, 20).replace(/[^0-9]/g, ''),
        wechat: _clean(c.wechat, 40),
        email: _clean(c.email, 80)
    };
    if (contact.email && !/^[^\s@]+@[^\s@]+\.[^\s@]{2,}$/.test(contact.email)) {
        return res.status(400).json({ success: false, msg: '邮箱格式不对' });
    }
    const announcement = _clean(b.announcement, 200);
    var users = _readUsersCached();
    if (!Array.isArray(users)) users = [];
    var idx = users.findIndex(x => _ccUidEq(x.id, uid));   // ★ CC 层 v2
    if (idx < 0) {
        /* ★ 2026-11-08：无效身份不再建行（以前会 push {id:''} → 产生「真空身份」脏号） */
        if (!_ccValidUserId(uid)) return res.status(400).json({ success: false, msg: '无效的用户身份' });
        users.push({ id: String(uid) });
    }
    /* ★ wr17（2026-10-06 用户实拍「每次保存资料，公告和联系我都没有了」）
     * 根因：上面是**无条件**执行 `contact = {...}` / `= announcement`，
     *   而新资料页保存时 body 带的空对象/空串 ⇒ **直接把已有值覆盖没了**。
     * 正解：**传了才写**（`!== undefined` 才赋值），不传就完全保留原值。
     *   前端也已不再传这两个字段，双保险。 */
    if (b.contact !== undefined && b.contact !== null) users[idx].contact = contact;
    if (b.announcement !== undefined) {
        users[idx].announcement = announcement;
        if (announcement) users[idx].announcement_at = Date.now();
    }
    /* ★ 2026-10-06 个人资料扩展：性别 / 生日 / 个性签名 / 背景图开关 / 从编程猫导入
     * 背景图本体走 upload-bg 接口（存 base64 到 users[idx].backgroundData），
     * 这里只负责「开关 + 是否展示」这两个轻量字段。 */
    const GENDERS = ['', 'male', 'female', 'other'];
    if (b.gender !== undefined) {
        const g = String(b.gender || '').trim();
        users[idx].gender = GENDERS.indexOf(g) >= 0 ? g : '';
    }
    if (b.birthday !== undefined) {
        const bd = _clean(b.birthday, 10);
        // 允许空（隐藏）或 YYYY-MM-DD
        users[idx].birthday = (bd === '' || /^\d{4}-\d{2}-\d{2}$/.test(bd)) ? bd : (users[idx].birthday || '');
    }
    if (b.signature !== undefined) users[idx].signature = _clean(b.signature, 60);
    /* ★ wr16：资料来源标记 —— 主页签名行按它取「编程猫的」还是「我自己写的」
       （用户要求手动填写时替换掉编程猫那行，不是额外多一行） */
    if (b.signatureSource !== undefined) {
        const ss = String(b.signatureSource || '').trim();
        users[idx].signatureSource = (ss === 'manual' || ss === 'codemao') ? ss : 'codemao';
    }
    /* ★ 2026-11-02 用户要求：「用户自己在编辑页选择从编程猫获取 / pickcat 获取 / 自己写」
       —— 三选一，按 ccUid 存（与入口域名无关），主页照它取资料。 */
    if (b.profileSource !== undefined) {
        const ps = String(b.profileSource || '').trim();
        users[idx].profileSource = (ps === 'pickcat' || ps === 'manual') ? ps : 'codemao';
    }
    if (b.manualNickname !== undefined) {
        const mn = _clean(b.manualNickname, 40);
        users[idx].manualNickname = mn;
    }
    if (b.manualAvatar !== undefined) {
        const ma = _clean(b.manualAvatar, 500);
        // 只接受 http(s) 或本站/代理相对路径，拒绝 data:/javascript:
        users[idx].manualAvatar = (/^(https?:\/\/|\/api\/cc\/avatar-proxy)/i.test(ma) || !ma) ? ma : '';
    }
    /* ★ 2026-11-02：主页背景「直接公用」—— 一个 ccUid 一份，不分编程猫/pickcat。
       老字段 backgroundFromCodemao 保留兼容；新增 pickcatBackground 供「从 PICKCAT 获取」用。 */
    if (b.pickcatBackground !== undefined) users[idx].pickcatBackground = _clean(b.pickcatBackground, 500);
    /* ★ 2026-11-04 修复（用户实拍「背景图获取完全没反应」）：
       背景来源显式三选一 —— upload（自己上传）/ codemao（编程猫）/ pickcat（PICKCAT）。
       以前是「上传文件永远优先」，选了 pickcat 也显示不出来，看着就像假的。 */
    if (b.backgroundSource !== undefined) {
        const bs = String(b.backgroundSource || '').trim();
        users[idx].backgroundSource = (bs === 'codemao' || bs === 'pickcat' || bs === 'upload') ? bs : 'upload';
        if (users[idx].backgroundSource !== 'upload') users[idx].showBackground = true;
        try { delete _userCache[String(uid)]; delete _userCache[_ccNormalizeUid(String(uid))]; } catch (e) {}
    }
    if (b.codemaoSignature !== undefined) users[idx].codemaoSignature = _clean(b.codemaoSignature, 60);
    /* ★ wr18：作者精选 —— 主页最右侧一栏，编辑页可勾选
     *   ★ 2026-10-06 用户要求「可以多选」：改成 groups:[{kind,ids}...]（最多 4 类，每类最多 12 条）
     *   同时把第一类镜像到 kind/ids，老读者不改也能用。 */
    if (b.featured !== undefined) {
        var _F = b.featured || {};
        var _KIND = ['work', 'recruit', 'osb', 'forum'];
        var _clIds = function (arr) {
            return (Array.isArray(arr) ? arr : []).map(function (x) { return String(x).slice(0, 60); })
                .filter(Boolean).slice(0, 12);
        };
        var _groups = [];
        if (Array.isArray(_F.groups)) {
            var _seenK = {};
            _F.groups.forEach(function (g) {
                if (!g) return;
                var k = String(g.kind || '');
                if (_KIND.indexOf(k) < 0 || _seenK[k]) return;
                var ids = _clIds(g.ids);
                if (!ids.length) return;
                _seenK[k] = 1;
                if (_groups.length < 4) _groups.push({ kind: k, ids: ids });
            });
        } else if (_KIND.indexOf(String(_F.kind)) >= 0) {
            var _ids0 = _clIds(_F.ids);
            if (_ids0.length) _groups.push({ kind: String(_F.kind), ids: _ids0 });
        }
        users[idx].featured = {
            kind: _groups.length ? _groups[0].kind : '',
            ids: _groups.length ? _groups[0].ids : [],
            groups: _groups
        };
    }
    if (b.showBackground !== undefined) users[idx].showBackground = !!b.showBackground;
    if (b.bgFromCodemao !== undefined) {
        // 从编程猫同步背景图 URL（一次性抓取存下来，之后不再依赖官方）
        users[idx].backgroundFromCodemao = _clean(b.bgFromCodemao, 400);
        if (users[idx].backgroundFromCodemao) users[idx].showBackground = true;
    }
    if (b.profileFromCodemao !== undefined) {
        // ★ 从编程猫导入资料：性别/生日/签名（服务端只做字段映射与清洗）
        const pf = b.profileFromCodemao || {};
        if (pf.gender !== undefined) {
            const g = String(pf.gender || '').trim();
            if (GENDERS.indexOf(g) >= 0) users[idx].gender = g;
        }
        if (pf.birthday !== undefined) {
            const bd = _clean(pf.birthday, 10);
            if (bd === '' || /^\d{4}-\d{2}-\d{2}$/.test(bd)) users[idx].birthday = bd;
        }
        if (pf.signature !== undefined) users[idx].signature = _clean(pf.signature, 60);
        users[idx].profileImportedAt = Date.now();
    }
    _writeUsersDeferred(users);
    try { delete _userCache[uid]; } catch (e) {}
    res.json({ success: true, contact: contact, announcement: announcement });
});

app.get('/api/codemao/user/:id/collections', async (req, res) => {
    const uid = req.params.id;
    const offset = parseInt(req.query.offset || '0', 10) || 0;
    const limit = Math.min(parseInt(req.query.limit || '20', 10) || 20, 50);
    try {
        /* ★ 2026-11-05：同 work-list —— 编程猫社区 API 只认真实 uid，传 ccUid 会 422「用户不存在」 */
        const _bcmColl = _ccBcmForApi(uid);
        if (!_bcmColl) return res.json({ success: true, data: { items: [], total: 0 } });
        const r = await fetch('https://api.codemao.cn/creation-tools/v1/user/center/collect/list?user_id=' + encodeURIComponent(_bcmColl) + '&offset=' + offset + '&limit=' + limit, {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)' },
            signal: AbortSignal.timeout(10000)
        });
        const data = await r.json();
        res.json(data);
    } catch(e) {
        res.status(500).json({ error: e.message });
    }
});

// GET /api/codemao/user/:id/fans —— 代理粉丝列表（官方API，无cookie可访问，需Referer）
app.get('/api/codemao/user/:id/fans', async (req, res) => {
    const uid = req.params.id;
    const offset = parseInt(req.query.offset || '0', 10) || 0;
    const limit = Math.min(parseInt(req.query.limit || '20', 10) || 20, 50);
    try {
        const _bcm_fans = _ccBcmForApi(uid);
        if (!_bcm_fans) return res.json({ success: true, data: { items: [], total: 0 } });
        const r = await fetch('https://api.codemao.cn/creation-tools/v1/user/fans?user_id=' + encodeURIComponent(_bcm_fans) + '&offset=' + offset + '&limit=' + limit, {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Referer': 'https://shequ.codemao.cn/' },
            signal: AbortSignal.timeout(10000)
        });
        const data = await r.json();
        res.json(data);
    } catch(e) {
        res.status(500).json({ error: e.message });
    }
});

// GET /api/codemao/user/:id/followers —— 代理关注列表（官方API，无cookie可访问，需Referer）
app.get('/api/codemao/user/:id/followers', async (req, res) => {
    const uid = req.params.id;
    const offset = parseInt(req.query.offset || '0', 10) || 0;
    const limit = Math.min(parseInt(req.query.limit || '20', 10) || 20, 50);
    try {
        const _bcm_followers = _ccBcmForApi(uid);
        if (!_bcm_followers) return res.json({ success: true, data: { items: [], total: 0 } });
        const r = await fetch('https://api.codemao.cn/creation-tools/v1/user/followers?user_id=' + encodeURIComponent(_bcm_followers) + '&offset=' + offset + '&limit=' + limit, {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Referer': 'https://shequ.codemao.cn/' },
            signal: AbortSignal.timeout(10000)
        });
        const data = await r.json();
        res.json(data);
    } catch(e) {
        res.status(500).json({ error: e.message });
    }
});

// GET /api/codemao/user/:id/works —— 代理用户作品列表（官方API）
app.get('/api/codemao/user/:id/works', async (req, res) => {
    const _rid = req.params.id;
    const _rsv = _ccResolveIdentity(_rid);
    const uid = _rsv.ccUid || _rid;
    const offset = parseInt(req.query.offset || '0', 10) || 0;
    const limit = Math.min(parseInt(req.query.limit || '20', 10) || 20, 50);
    /* ★ 2026-11-02 用户要求（原话）：「反正 Pickcat 和编程猫作品是同步的，
       如果登录 pickcat 就用 pickcat，编程猫同理！懂？」
       ⇒ 有编程猫身份就照旧走官方；pickcat-only 就走 pickcat 的 works 接口，
         两边字段统一成编程猫的形状，前端一行都不用改。 */
    const _bcm = _ccLegacyOf(uid) || (_ccIsNewUid(uid) ? null : uid);
    if (!_bcm) return _ccPickcatWorks(uid, offset, limit, res);
    try {
        const r = await fetch('https://api.codemao.cn/creation-tools/v1/user/center/work-list?user_id=' + encodeURIComponent(_bcm) + '&offset=' + offset + '&limit=' + limit, {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)' },
            signal: AbortSignal.timeout(10000)
        });
        const data = await r.json();
        res.json(data);
    } catch(e) {
        res.status(500).json({ error: e.message });
    }
});
/* ★ 2026-11-02：pickcat 作品列表 → 编程猫 work-list 形状（items/total），前端零改动。
   pickcat 的 works 接口不接受分页参数（传了就 400），所以服务端切页。 */
async function _ccPickcatWorks(ccUid, offset, limit, res) {
    try {
        const pcs = _ccIdentitiesOf(ccUid);
        if (!pcs.length) return res.json({ items: [], total: 0, ccSource: 'none' });
        const uuid = pcs[0].pid;
        const r = await fetch('https://pickcat.dao3.fun/api/v1/users/' + encodeURIComponent(uuid) + '/works', {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Accept': 'application/json' },
            signal: AbortSignal.timeout(10000)
        });
        if (!r.ok) return res.json({ items: [], total: 0, ccSource: 'pickcat', ccError: 'HTTP ' + r.status });
        const d = await r.json();
        const all = Array.isArray(d.items) ? d.items : [];
        const page = all.slice(offset, offset + limit).map(function (w) {
            return {
                id: String(w.sourceWorkId || w.id || ''),
                work_name: w.workName || w.name || '未命名作品',
                preview: w.preview || w.screenshotCoverUrl || '',
                player_url: w.preview || w.screenshotCoverUrl || '',
                created_at: w.createdAt || w.publishedAt || 0,
                updated_at: w.updatedAt || w.publishedAt || 0,
                view_times: w.viewCount || 0,
                like_times: w.likeCount || 0,
                fork_times: w.forkCount || 0,
                type: w.type || 'KITTEN4',
                // ★ CC 层：标记来源，前端可显示「来自 PICKCAT」
                ccSource: 'pickcat',
                ccPickcatId: w.id || ''
            };
        });
        res.json({ items: page, total: all.length, offset: offset, limit: limit, ccSource: 'pickcat' });
    } catch (e) {
        res.json({ items: [], total: 0, ccSource: 'pickcat', ccError: e.message });
    }
}
/* ★ 2026-11-02：pickcat 帖子（话题）列表 —— 主页「动态」页用。
   pickcat 无分页参数（传了就 400），服务端切页；字段对齐 CodeChat 的 forum post 形状。 */
app.get('/api/cc/pickcat/topics', async (req, res) => {
    try {
        const _rid = String(req.query.ccUid || req.query.id || '');
        const _rsv = _ccResolveIdentity(_rid);
        const ccUid = _rsv.ccUid || _rid;
        const offset = parseInt(req.query.offset || '0', 10) || 0;
        const limit = Math.min(parseInt(req.query.limit || '20', 10) || 20, 50);
        const pcs = _ccIdentitiesOf(ccUid);
        if (!pcs.length) return res.json({ success: false, posts: [], total: 0, msg: '该账号没有 PICKCAT 身份' });
        const uuid = pcs[0].pid;
        const r = await fetch('https://pickcat.dao3.fun/api/v1/users/' + encodeURIComponent(uuid) + '/topics', {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Accept': 'application/json' },
            signal: AbortSignal.timeout(10000)
        });
        if (!r.ok) return res.json({ success: false, posts: [], total: 0, msg: 'PICKCAT HTTP ' + r.status });
        const d = await r.json();
        const all = Array.isArray(d.items) ? d.items : [];
        const _av = function (a) {
            const url = (a && a.avatar && a.avatar.url) || '';
            return url ? ('https://pickcat.dao3.fun' + url) : '';
        };
        const posts = all.slice(offset, offset + limit).map(function (t) {
            return {
                id: 'pc_' + (t.id || ''),
                title: t.title || '',
                excerpt: t.excerpt || '',
                content: t.excerpt || '',
                cover: t.headerFileUrl ? ('https://pickcat.dao3.fun' + t.headerFileUrl) : '',
                authorId: ccUid,                       // ★ 一律 ccUid：主页/列表按同一主键
                authorName: (t.author && t.author.username) || '',
                authorAvatar: _av(t.author),
                createdAt: t.createdAt || 0,
                updatedAt: t.updatedAt || t.createdAt || 0,
                likeCount: t.likeCount || 0,
                commentCount: t.commentCount || 0,
                views: t.viewCount || 0,
                ccSource: 'pickcat',
                ccPickcatId: t.id || '',
                ccKind: t.kind || ''
            };
        });
        res.json({ success: true, posts: posts, total: all.length, offset: offset, limit: limit, ccSource: 'pickcat' });
    } catch (e) {
        res.json({ success: false, posts: [], total: 0, msg: e.message });
    }
});
/* ★ 2026-11-02：pickcat 单帖详情 */
app.get('/api/cc/pickcat/topic/:id', async (req, res) => {
    try {
        const id = String(req.params.id || '').replace(/^pc_/, '');
        const r = await fetch('https://pickcat.dao3.fun/api/v1/topics/' + encodeURIComponent(id), {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Accept': 'application/json' },
            signal: AbortSignal.timeout(10000)
        });
        if (!r.ok) return res.json({ success: false, msg: 'PICKCAT HTTP ' + r.status });
        res.json({ success: true, topic: await r.json(), ccSource: 'pickcat' });
    } catch (e) { res.json({ success: false, msg: e.message }); }
});
/* ★ 2026-11-02：PICKCAT 资料（编辑页「从 PICKCAT 获取」用）——
   返回与编程猫资料同构的 { signature, gender, birthday, doing, background_url }。
   pickcat 侧只有 bio / region / avatar；没有性别生日 ⇒ 对应字段留空，前端不会覆盖用户已有值。 */
app.get('/api/cc/pickcat/profile', async (req, res) => {
    try {
        const _rid = String(req.query.ccUid || req.query.id || '');
        const _rsv = _ccResolveIdentity(_rid);
        const ccUid = _rsv.ccUid || _rid;
        const pcs = _ccIdentitiesOf(ccUid);
        if (!pcs.length) return res.json({ success: false, msg: '该账号没有 PICKCAT 身份' });
        const uuid = pcs[0].pid;
        const r = await fetch('https://pickcat.dao3.fun/api/v1/users/' + encodeURIComponent(uuid), {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Accept': 'application/json' },
            signal: AbortSignal.timeout(10000)
        });
        if (!r.ok) return res.json({ success: false, msg: 'PICKCAT HTTP ' + r.status });
        const d = await r.json();
        const _avUrl = (d.avatar && d.avatar.url) ? ('https://pickcat.dao3.fun' + d.avatar.url) : '';
        /* ★ 2026-11-03：pickcat 的个性签名在 bio 字段；背景图是 backgroundFileId
           （不是 backgroundUrl —— 之前只认后者 ⇒ 背景图永远空）。
           同时把签名**落到 users.json 的 u.pc.bio**，这样「从 PICKCAT 获取」刷新后仍然有值。 */
        const _bio = String(d.bio || '').slice(0, 60);
        const _bg = d.backgroundFileId ? ('https://pickcat.dao3.fun/api/v1/files/' + d.backgroundFileId) : (d.backgroundUrl ? ('https://pickcat.dao3.fun' + d.backgroundUrl) : '');
        try {
            const _loc = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, ccUid); });
            if (_loc) {
                if (_loc.pc) {
                    if (_bio) _loc.pc.bio = _bio;
                    if (_bg) _loc.pc.background = _bg;
                }
                _writeUsersDeferred(_readUsersCached());
            }
        } catch (e) {}
        res.json({
            success: true,
            profile: {
                username: d.username || '',
                avatar: _avUrl,
                signature: _bio,
                doing: '',
                gender: '',            // pickcat 不提供
                birthday: '',          // pickcat 不提供
                region: d.region || '',
                background_url: _bg,
                level: _ccPcLevel(d.level),
                source: 'pickcat'
            },
            raw: d
        });
    } catch (e) { res.json({ success: false, msg: e.message }); }
});
/* ★ 2026-11-03：功能能力查询（前端按它隐藏/禁用入口）
   —— 「如果 pickcat only，除了发帖和大家都来评，其他都不能用」 */
app.get('/api/cc/caps', function (req, res) {
    try {
        const _rid = String(req.query.ccUid || req.query.id || '');
        const _rsv = _ccResolveIdentity(_rid);
        const ccUid = _rsv.ccUid || _rid;
        if (!ccUid) return res.json({ success: false, msg: '未登录' });
        const providers = { shequ: null, pickcat: null };
        if (_ccLegacyOf(ccUid)) providers.shequ = { uid: _ccLegacyOf(ccUid) };
        try { const p = _ccIdentitiesOf(ccUid); if (p.length) providers.pickcat = { uuid: p[0].pid }; } catch (e) {}
        res.json({
            success: true, ccUid: ccUid, caps: _ccCapsOf(ccUid, providers),
            // ★ 2026-11-05：给前端区分「为什么不可用」——从未绑定 vs 编程猫已登出
            bound: (function () { let b = false; try { b = _ccIdentitiesOf(ccUid).length > 0; } catch (e) {} return { shequ: !!_ccLegacyOf(ccUid), pickcat: b }; })(),
            sqLoginState: _ccSqPresence(String(ccUid)),
            pcLoginState: _ccPcPresence(String(ccUid)),
            linkEnabled: _ccLinkEnabled(String(ccUid))
        });
    } catch (e) {
        res.json({ success: false, msg: e.message });
    }
});

/* ★ 2026-11-03：主页「规范路由」解析 —— bcmId / pickcatUuid / 旧 uid 一律给出唯一 ccUid。
   前端 loadUserPage 进来先打这个，变了就 history.replaceState 到 /user/<ccUid>。 */
app.get('/api/cc/resolve/:id', function (req, res) {
    const r = _ccResolveIdentity(req.params.id);
    if (!r.ccUid) return res.json({ success: false, ccUid: '', input: r.input, pcUuid: null, linked: false });
    /* ★ dev338：pcUuid 用权威 _ccPcInfoOf 兜底（cc_identities → users.pc.uuid → uid_map），
       任何 CodeChat 身份都明确返回 pcUuid（未绑则 null）与 linked。 */
    const pcInfo = _ccPcInfoOf(r.ccUid);
    res.json({
        success: true,
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，不再依赖推送的过期缓存） */
        ccUid: r.ccUid,
        bcmId: r.bcmId,
        pcUuid: pcInfo.pcUuid,
        linked: pcInfo.linked,
        changed: r.changed,
        canonicalUrl: '/user/' + encodeURIComponent(r.ccUid)
    });
});

// GET /api/codemao-proxy —— 通用代理（query参数 ?url=目标URL，避免前端 CORS）
app.get('/api/codemao-proxy', async (req, res) => {
    var targetUrl = req.query.url;
    if (!targetUrl || !targetUrl.startsWith('https://api.codemao.cn/')) {
        return res.status(400).json({ error: '缺少或无效的url参数' });
    }
    console.log('[PROXY] ' + targetUrl.substring(0, 80));
    try {
        const r = await fetch(targetUrl, {
            headers: { 'User-Agent': 'Mozilla/5.0 (CodeChat/2.0)', 'Accept': 'application/json' },
            signal: AbortSignal.timeout(10000)
        });
        const data = await r.text();
        try { res.json(JSON.parse(data)); }
        catch(e) { res.status(502).send(data); }
    } catch(e) {
        console.error('[PROXY] 失败:', e.message);
        res.status(502).json({ error: '代理请求失败: ' + e.message });
    }
});

// ===== 邮箱绑定与验证 =====

// 邮件验证 HTML 模板（独立函数，verify 接口调用）
function renderVerifyEmailHtml(params) {
    var name = (params.name || '用户').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    var email = (params.email || '').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    var avatar = params.avatar || '';
    var success = !!params.success;
    var errMsg = (params.error || '').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    var siteUrl = params.siteUrl || 'https://codechat.codemao.64mowan.top';

    if (success) {
        return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
            '<title>邮箱验证成功 - CodeChat</title>' +
            '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;' +
            'background:#f0f2f5;color:#1a1a2e;display:flex;align-items:center;justify-content:center;min-height:100vh;padding:20px}' +
            '.card{background:#fff;border-radius:16px;max-width:480px;width:100%;padding:48px 40px;text-align:center;box-shadow:0 8px 40px rgba(0,0,0,.08)}' +
            '.avatar{width:72px;height:72px;border-radius:50%;object-fit:cover;margin-bottom:20px;border:3px solid #e8f5e9}' +
            '.check-icon{width:64px;height:64px;border-radius:50%;background:linear-gradient(135deg,#34d399,#10b981);display:flex;align-items:center;justify-content:center;margin:0 auto 20px}' +
            '.check-icon svg{width:32px;height:32px;fill:#fff}' +
            'h1{font-size:1.5rem;font-weight:700;color:#1a1a2e;margin-bottom:8px}' +
            '.sub{font-size:.95rem;color:#555;margin-bottom:24px;line-height:1.6}' +
            '.email-badge{display:inline-flex;align-items:center;gap:6px;background:#f0f9ff;border:1px solid #bae6fd;border-radius:8px;padding:8px 16px;color:#0369a1;font-size:.88rem;font-weight:600;margin-bottom:28px}' +
            '.email-badge svg{width:16px;height:16px;flex-shrink:0}' +
            '.hint{font-size:.82rem;color:#888;line-height:1.7;margin-top:20px;padding-top:20px;border-top:1px solid #eee}' +
            '.btn{display:inline-block;padding:11px 28px;border-radius:10px;font-size:.9rem;font-weight:600;text-decoration:none;transition:all .2s;margin-top:8px}' +
            '.btn-primary{background:#fff;color:#1a1a2e;border:2px solid #e2e8f0}.btn-primary:hover{border-color:#10b981;color:#10b981;transform:translateY(-1px)}' +
            '</style></head><body>' +
            '<div class="card">' +
            '<div class="check-icon"><svg viewBox="0 0 24 24"><path d="M9 16.17L4.83 12l-1.42 1.41L9 19 21 7l-1.41-1.41z"/></svg></div>' +
            '<h1>邮箱验证成功</h1>' +
            '<div class="sub">你好，<b>' + name + '</b><br>你的邮箱已成功绑定到 CodeChat</div>' +
            (email ? '<div class="email-badge"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M4 4h16c1.1 0 2 .9 2 2v12c0 1.1-.9 2-2 2H4c-1.1 0-2-.9-2-2V6c0-1.1.9-2 2-2z"/><polyline points="22,6 12,13 2,6"/></svg>' + email + '</div>' : '') +
            '<a href="' + siteUrl + '" class="btn btn-primary">进入 CodeChat</a>' +
            '<div class="hint">此页面可安全关闭。你的邮箱将用于接收协作者加入通知等重要提醒。</div>' +
            '</div></body></html>';
    } else {
        return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
            '<title>邮箱验证失败 - CodeChat</title>' +
            '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;' +
            'background:#f0f2f5;color:#1a1a2e;display:flex;align-items:center;justify-content:center;min-height:100vh;padding:20px}' +
            '.card{background:#fff;border-radius:16px;max-width:480px;width:100%;padding:48px 40px;text-align:center;box-shadow:0 8px 40px rgba(0,0,0,.08)}' +
            '.err-icon{width:64px;height:64px;border-radius:50%;background:linear-gradient(135deg,#ef4444,#f97316);display:flex;align-items:center;justify-content:center;margin:0 auto 20px}' +
            '.err-icon svg{width:32px;height:32px;fill:#fff}' +
            'h1{font-size:1.4rem;color:#1a1a2e;margin-bottom:12px}' +
            '.sub{font-size:.92rem;color:#666;line-height:1.7;margin-bottom:24px}' +
            '.btn{display:inline-block;padding:10px 26px;border-radius:10px;font-size:.88rem;font-weight:600;text-decoration:none;background:#fff;color:#1a1a2e;border:2px solid #e2e8f0}' +
            '.btn:hover{border-color:#ef4444;color:#ef4444}' +
            '</style></head><body>' +
            '<div class="card">' +
            '<div class="err-icon"><svg viewBox="0 0 24 24"><path d="M19 6.41L17.59 5 12 10.59 6.41 5 5 6.41 10.59 12 5 17.59 6.41 19 12 13.41 17.59 19 19 17.59 13.41 12z"/></svg></div>' +
            '<h1>验证链接无效</h1>' +
            '<div class="sub">' + (errMsg || '此验证链接已过期、已被使用，或不存在。') + '<br><br>请在 CodeChat 设置中重新发送验证邮件。</div>' +
            '<a href="' + siteUrl + '" class="btn">返回 CodeChat</a>' +
            '</div></body></html>';
    }
}

// 发送验证邮件的 HTML 内容（参考用户提供的截图风格：头像+昵称+问候+按钮）
function renderVerificationEmailHtml(params) {
    var name = (params.name || '用户').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    var verifyUrl = (params.verifyUrl || '').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    var avatar = params.avatar || '';
    var tokenExpiry = params.tokenExpiry || '15分钟';

    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}' +
        '.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.header{display:flex;align-items:center;gap:16px;padding:28px 32px 20px}' +
        '.avatar{width:56px;height:56px;border-radius:50%;object-fit:cover;flex-shrink:0;border:2px solid #e8f0fe}' +
        '.user-info h1{font-size:1.25rem;font-weight:700;color:#1a1a2e;margin-bottom:2px}' +
        '.user-info a{font-size:.85rem;color:#2563eb;text-decoration:none}' +
        '.user-info a:hover{text-decoration:underline}' +
        '.body{padding:0 32px 28px}' +
        '.greeting{font-size:1.08rem;font-weight:600;color:#1a1a2e;margin-bottom:14px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:20px}' +
        '.btn-wrap{text-align:center;margin:28px 0}' +
        '.btn{display:inline-block;padding:12px 32px;border-radius:8px;font-size:.92rem;font-weight:700;text-decoration:none;color:#1a1a2e;' +
        'background:#fff;border:2px solid #e2e8f0;transition:all .2s}' +
        '.btn:hover{border-color:#2dd4bf;color:#2dd4bf;transform:translateY(-1px)}' +
        '.footer{text-align:center;padding:18px 32px;border-top:1px solid #f0f0f0;font-size:.78rem;color:#aaa;line-height:1.7}' +
        '.expire-hint{display:flex;align-items:center;gap:8px;background:#f8fafc;border-left:4px solid #94a3b8;padding:12px 16px;border-radius:0 8px 8px 0;margin-top:18px;font-size:.82rem;color:#64748b}' +
        '.expire-hint svg{flex-shrink:0;width:16px;height:16px}' +
        '</style></head><body><div class="wrap"><div class="card">' +
        '<div class="header">' +
        (avatar ? '<img src="' + avatar + '" class="avatar" alt="avatar">' : '<div class="avatar" style="background:linear-gradient(135deg,#667eea,#764ba2);display:flex;align-items:center;justify-content:center;color:#fff;font-size:1.3rem;font-weight:700">' + name.charAt(0) + '</div>') +
        '<div class="user-info"><h1>' + name + '</h1><a href="mailto:' + (params.email || '') + '">' + (params.email || '') + '</a></div>' +
        '</div>' +
        '<div class="body">' +
        '<div class="greeting">你好，' + name + '</div>' +
        '<div class="text">你正在绑定此邮箱到 <b style="color:#2563eb">CodeChat</b>。绑定后可以接收协作者加入邀请、重要通知等邮件提醒。</div>' +
        '<div class="btn-wrap"><a href="' + verifyUrl + '" class="btn">验证邮箱</a></div>' +
        '<div class="expire-hint">' +
        '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><circle cx="12" cy="12" r="10"/><polyline points="12 6 12 12 16 14"/></svg>' +
        '此验证链接将在 <b>' + tokenExpiry + '</b> 后过期。如果按钮无法点击，请复制以下链接到浏览器打开：<br>' +
        '<span style="word-break:break-all;color:#0369a1;font-size:.8rem;margin-top:4px;display:inline-block">' + verifyUrl + '</span>' +
        '</div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a><br>如果你没有进行此操作，请忽略此邮件。</div>' +
        '</div></div></body></html>';
}

// ===== 通用：向已验证邮箱的用户发通知邮件 =====
// htmlBuilder(recipient, siteUrl) → 最终 html 字符串；recipient={name,email,avatar}
function sendEmailToUser(userId, subject, htmlBuilder, category) {
    var mailCfg = loadMailConfig();
    if (!mailCfg) return Promise.reject(new Error('邮件服务未配置'));
    // 按分类检查对应账号的 transport 是否可用（避免误判）
    var accountName = getCategoryAccount(category);
    var transport = getMailTransportForAccount(accountName);
    if (!transport) return Promise.reject(new Error('邮件服务未配置 (' + accountName + ')'));
    var users = readData('users');
    var u = users.find(function(x) { return _ccUidEq(x.id, userId); });
    if (!u || !u.email || !u.emailVerified) return Promise.reject(new Error('该用户未绑定或未验证邮箱'));
    // 检查邮件通知偏好（验证邮件、解绑确认、隐私政策合规通知不受偏好控制）
    if (category && category !== 'privacy' && u.emailPrefs && u.emailPrefs[category] === false) {
        return Promise.reject(new Error('用户关闭了此类邮件通知 [cat=' + category + ']'));
    }
    var recipient = { name: u.nickname || ('用户' + userId), email: u.email, avatar: u.avatar || '' };
    var html = (typeof htmlBuilder === 'function') ? htmlBuilder(recipient, mailCfg.siteUrl || '') : htmlBuilder;
    var mailOptions = {
        // from 不在此设置，交由 sendMailWithRetry 按账号自动补全
        to: u.email,
        subject: subject,
        html: html
    };
    // 使用带重试的发送（失败自动入队，不阻塞调用方）
    return sendMailWithRetry(mailOptions, category || 'notify');
}

// 邀请/加入协作通知邮件（白底，与验证邮件同风格）
function renderInviteEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var inviterName = esc(p.inviterName || '一位协作者');
    var projectTitle = esc(p.projectTitle || '作品');
    var projectLink = esc(p.projectLink || '');
    var siteUrl = esc(p.siteUrl || '');
    var isJoin = p.type === 'join';
    var mainText = isJoin
        ? ('<b style="color:#2563eb">' + inviterName + '</b> 通过招募帖加入了你的协作项目《' + projectTitle + '》。')
        : ('<b style="color:#2563eb">' + inviterName + '</b> 邀请你加入协作项目《' + projectTitle + '》。');
    var btnText = isJoin ? '查看协作者' : '查看并加入';
    var btnHref = projectLink || siteUrl;
    var avatar = p.inviterAvatar || '';
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}' +
        '.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.header{display:flex;align-items:center;gap:16px;padding:28px 32px 20px}' +
        '.avatar{width:56px;height:56px;border-radius:50%;object-fit:cover;flex-shrink:0;border:2px solid #e8f0fe}' +
        '.greeting{font-size:1.08rem;font-weight:600;color:#1a1a2e;margin-bottom:14px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:20px}' +
        '.btn-wrap{text-align:center;margin:28px 0}' +
        '.btn{display:inline-block;padding:12px 32px;border-radius:8px;font-size:.92rem;font-weight:700;text-decoration:none;color:#1a1a2e;' +
        'background:#fff;border:2px solid #e2e8f0;transition:all .2s}' +
        '.btn:hover{border-color:#2563eb;color:#2563eb;transform:translateY(-1px)}' +
        '.footer{text-align:center;padding:18px 32px;border-top:1px solid #f0f0f0;font-size:.78rem;color:#aaa;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card">' +
        '<div class="header">' +
        (avatar ? '<img src="' + avatar + '" class="avatar" alt="avatar">' : '<div class="avatar" style="background:linear-gradient(135deg,#667eea,#764ba2);display:flex;align-items:center;justify-content:center;color:#fff;font-size:1.3rem;font-weight:700">' + inviterName.charAt(0) + '</div>') +
        '<div class="user-info"><h1 style="font-size:1.1rem;font-weight:700;color:#1a1a2e;margin-bottom:2px;">' + inviterName + '</h1>' +
        '<div style="font-size:.82rem;color:#888;">CodeChat 协作者</div></div>' +
        '</div>' +
        '<div style="padding:0 32px 28px;">' +
        '<div class="greeting">你好，' + name + '</div>' +
        '<div class="text">' + mainText + '<br>点击下方按钮前往查看详情。</div>' +
        '<div class="btn-wrap"><a href="' + btnHref + '" class="btn">' + btnText + '</a></div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a><br>如果你不希望收到此类通知，可在官网设置中解绑邮箱。</div>' +
        '</div></div></body></html>';
}

// 安全提醒邮件（白底，警示风格）
function renderSecurityEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var title = esc(p.title || '安全提醒');
    var detail = esc(p.detail || '');
    var time = esc(p.time || '');
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}' +
        '.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:linear-gradient(135deg,#ef4444,#f97316)}' +
        '.body{padding:28px 32px}' +
        '.icon{width:48px;height:48px;border-radius:50%;background:#fef2f2;display:flex;align-items:center;justify-content:center;margin-bottom:16px}' +
        '.title{font-size:1.2rem;font-weight:700;color:#1a1a2e;margin-bottom:12px}' +
        '.detail{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:16px}' +
        '.meta{font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;padding-top:14px;margin-top:8px}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="icon"><svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="#ef4444" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M10.29 3.86L1.82 18a2 2 0 0 0 1.71 3h16.94a2 2 0 0 0 1.71-3L13.71 3.86a2 2 0 0 0-3.42 0z"/><line x1="12" y1="9" x2="12" y2="13"/><line x1="12" y1="17" x2="12.01" y2="17"/></svg></div>' +
        '<div class="title">' + title + '</div>' +
        '<div class="detail">你好，' + name + '：<br>' + detail + '</div>' +
        (time ? '<div class="meta">发生时间：' + time + '</div>' : '') +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a></div>' +
        '</div></div></body></html>';
}

// 协作者离开/被移出通知邮件（通知作者）
function renderCollabLeaveEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var projectTitle = esc(p.projectTitle || '作品');
    var projectLink = esc(p.projectLink || '');
    var siteUrl = esc(p.siteUrl || '');
    var leavers = Array.isArray(p.leavers) ? p.leavers : [];
    var leaverHtml = leavers.map(function(l) {
        var av = l.avatar || '';
        var nm = esc(l.nickname || '一位协作者');
        return '<div style="display:flex;align-items:center;gap:10px;padding:10px 0;border-bottom:1px solid #f2f2f2;">' +
            (av ? '<img src="' + av + '" style="width:34px;height:34px;border-radius:50%;object-fit:cover">' :
                  '<div style="width:34px;height:34px;border-radius:50%;background:linear-gradient(135deg,#667eea,#764ba2);display:flex;align-items:center;justify-content:center;color:#fff;font-size:.9rem;font-weight:700">' + (nm.charAt(0) || '?') + '</div>') +
            '<div style="font-size:.92rem;color:#333;font-weight:600">' + nm + '</div>' +
            '</div>';
    }).join('');
    var btnHref = projectLink || siteUrl;
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:linear-gradient(135deg,#f59e0b,#f97316)}' +
        '.body{padding:28px 32px}' +
        '.title{font-size:1.18rem;font-weight:700;color:#1a1a2e;margin-bottom:12px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:16px}' +
        '.leaver-list{background:#fafafa;border-radius:8px;padding:6px 16px;margin-bottom:18px}' +
        '.btn-wrap{text-align:center;margin:20px 0}' +
        '.btn{display:inline-block;padding:11px 28px;border-radius:8px;font-size:.9rem;font-weight:600;text-decoration:none;background:#fff;color:#1a1a2e;border:1px solid #d1d5db}' +
        '.btn:hover{border-color:#f59e0b;color:#f59e0b}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="title">你的协作《' + projectTitle + '》有成员变动</div>' +
        '<div class="text">你好，<b>' + name + '</b>：<br>以下协作者已离开《' + projectTitle + '》协作（可能是主动退出或被你移除），当前协作者名单已更新。</div>' +
        '<div class="leaver-list">' + (leaverHtml || '<div style="padding:10px 0;color:#999;font-size:.88rem">（无）</div>') + '</div>' +
        '<div class="btn-wrap"><a href="' + btnHref + '" class="btn">查看协作者</a></div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a></div>' +
        '</div></div></body></html>';
}

// 分享链接三类事件邮件（有人进入 / 仅剩 1 个名额 / 即将过期），均通知作者
function renderShareJoinEventEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var projectTitle = esc(p.projectTitle || p.workName || '作品');
    var projectLink = esc(p.projectLink || '');
    var siteUrl = esc(p.siteUrl || '');
    var usedCount = p.usedCount || 0;
    var maxCount = p.maxCount || 0;
    var remaining = (typeof p.remaining === 'number') ? p.remaining : Math.max(0, maxCount - usedCount);
    var joinerName = esc(p.joinerName || '');
    var joinerAvatar = esc(p.joinerAvatar || '');
    var btnHref = projectLink || siteUrl;
    var title, text, barColor;
    if (p.type === 'joined') {
        title = joinerName ? (joinerName + ' 加入了你的《' + projectTitle + '》') : ('有人加入了你的《' + projectTitle + '》');
        var _who = joinerName
            ? ('<span style="font-weight:700;color:#1a1a2e">' + joinerName + '</span> ')
            : '又有一位小伙伴 ';
        var _av = joinerAvatar
            ? ('<img src="' + joinerAvatar + '" alt="" width="44" height="44" style="width:44px;height:44px;border-radius:50%;object-fit:cover;background:#e2e8f0;vertical-align:middle;margin-right:10px;">')
            : '';
        text = '你好，<b>' + name + '</b>：<br>' +
            '<div style="background:#f8fafc;border:1px solid #e2e8f0;border-radius:10px;padding:12px 14px;margin:12px 0;text-align:left;line-height:1.7;">' + _av + _who + '加入了你《' + projectTitle + '》的协作。</div>' +
            '当前进度：<b>' + usedCount + ' / ' + maxCount + '</b> 人，还剩 <b>' + remaining + '</b> 个名额。';
        barColor = 'linear-gradient(135deg,#22c55e,#16a34a)';
    } else if (p.type === 'almostFull') {
        title = '《' + projectTitle + '》分享链接仅剩 1 个名额';
        text = '你好，<b>' + name + '</b>：<br>你的公开分享链接《' + projectTitle + '》快要满员了，当前 ' + usedCount + ' / ' + maxCount + ' 人，仅剩 1 个名额，把握最后机会！';
        barColor = 'linear-gradient(135deg,#f59e0b,#f97316)';
    } else {
        var expStr = '';
        if (p.expiresAt) {
            var d = new Date(p.expiresAt);
            var pad2 = function(n){ return String(n).padStart(2,'0'); };
            expStr = d.getFullYear() + '-' + pad2(d.getMonth()+1) + '-' + pad2(d.getDate()) + ' ' + pad2(d.getHours()) + ':' + pad2(d.getMinutes());
        }
        title = '《' + projectTitle + '》分享链接即将过期';
        text = '你好，<b>' + name + '</b>：<br>你的公开分享链接《' + projectTitle + '》将于 <b>' + (expStr || '不久') + '</b> 过期（当前 ' + usedCount + ' / ' + maxCount + ' 人）。如需继续招募，请在 CodeChat 重新生成分享链接。';
        barColor = 'linear-gradient(135deg,#ef4444,#f97316)';
    }
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:' + barColor + '}' +
        '.body{padding:28px 32px}' +
        '.title{font-size:1.12rem;font-weight:700;color:#1a1a2e;margin-bottom:14px;line-height:1.6}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:18px}' +
        '.meta{display:inline-block;background:#f1f5f9;border-radius:6px;padding:4px 12px;font-size:.82rem;color:#475569;margin-bottom:6px}' +
        '.btn-wrap{text-align:center;margin:20px 0}' +
        '.btn{display:inline-block;padding:11px 28px;border-radius:8px;font-size:.9rem;font-weight:600;text-decoration:none;background:#fff;color:#1a1a2e;border:1px solid #d1d5db}' +
        '.btn:hover{border-color:#2563eb;color:#2563eb}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="title">' + title + '</div>' +
        '<div class="text">' + text + '</div>' +
        '<div class="btn-wrap"><a href="' + btnHref + '" class="btn">查看招募帖</a></div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a></div>' +
        '</div></div></body></html>';
}

// 周五 18:00 周报（聚合本周招募帖评论 + 点赞 + 尽力而为的编程猫作品赞）
function renderWeeklyDigestEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var weekRange = esc(p.weekRange || '');
    var totalLikes = p.totalLikes || 0;
    var totalComments = p.totalComments || 0;
    var codemaoLikes = p.codemaoLikes || 0;
    var codemaoNote = esc(p.codemaoNote || '');
    var siteUrl = esc(p.siteUrl || '');
    var list = Array.isArray(p.comments) ? p.comments : [];
    var commentsHtml = '';
    list.slice(0, 10).forEach(function(c) {
        var cLink = esc(c.postLink || siteUrl);
        var cText = esc(c.text || '');
        var cName = esc(c.nickname || '匿名');
        var cDate = esc(c.date || '');
        var cWork = esc(c.workName || '作品');
        commentsHtml += '<div style="padding:14px 0;border-bottom:1px solid #f2f2f2;">' +
            '<div style="font-size:.78rem;color:#aaa;margin-bottom:4px">' + cDate + ' · 《' + cWork + '》</div>' +
            '<div style="font-size:.9rem;color:#333;line-height:1.7"><b style="color:#2563eb">' + cName + '</b> 评论了你：' + cText + '</div>' +
            '<div style="margin-top:6px"><a href="' + cLink + '" style="font-size:.82rem;color:#2563eb;text-decoration:none;">【点击查看】</a></div>' +
            '</div>';
    });
    if (list.length > 10) {
        commentsHtml += '<div style="font-size:.8rem;color:#aaa;padding-top:10px">…还有 ' + (list.length - 10) + ' 条评论</div>';
    }
    var codemaoLine = codemaoLikes > 0
        ? ('其中编程猫作品赞 <b style="color:#2563eb">' + codemaoLikes + '</b> 个')
        : (codemaoNote ? ('<span style="color:#999;font-size:.82rem">（编程猫作品赞：' + codemaoNote + '）</span>') : '');
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:linear-gradient(135deg,#378ADD,#185FA5)}' +
        '.body{padding:28px 32px}' +
        '.title{font-size:1.18rem;font-weight:700;color:#1a1a2e;margin-bottom:14px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:16px}' +
        '.stat{display:flex;gap:12px;margin-bottom:18px}' +
        '.stat .box{flex:1;background:#f8fafc;border-radius:10px;padding:16px;text-align:center}' +
        '.stat .num{font-size:1.6rem;font-weight:700;color:#2563eb}' +
        '.stat .lbl{font-size:.78rem;color:#888;margin-top:4px}' +
        '.sec-title{font-size:.92rem;font-weight:700;color:#1a1a2e;margin:18px 0 6px}' +
        '.cmnote{font-size:.82rem;color:#888;margin-bottom:12px}' +
        '.empty{font-size:.86rem;color:#999;padding:14px 0}' +
        '.btn-wrap{text-align:center;margin:22px 0 6px}' +
        '.btn{display:inline-block;padding:11px 28px;border-radius:8px;font-size:.9rem;font-weight:600;text-decoration:none;background:#fff;color:#1a1a2e;border:1px solid #d1d5db}' +
        '.btn:hover{border-color:#2563eb;color:#2563eb}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="title">你的本周互动周报</div>' +
        '<div class="text">你好，<b>' + name + '</b>：<br>这一周（' + weekRange + '），您总共获得了 <b style="color:#2563eb">' + totalLikes + '</b> 个赞，<b style="color:#2563eb">' + totalComments + '</b> 条评论。' + (codemaoLine ? '<br>' + codemaoLine : '') + '</div>' +
        (totalComments > 0 ? '<div class="sec-title">评论详情</div>' + (commentsHtml || '<div class="empty">（暂无）</div>') : '') +
        '<div class="btn-wrap"><a href="' + siteUrl + '" class="btn">进入 CodeChat</a></div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a><br>你可在官网设置中关闭周报通知。</div>' +
        '</div></div></body></html>';
}

// 隐私政策变更通知邮件（合规，必须发，绕过用户偏好）
function renderPrivacyUpdateEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var version = esc(p.version || '');
    var title = esc(p.title || '隐私政策更新');
    var summary = esc(p.summary || '');
    var siteUrl = esc(p.siteUrl || '');
    var url = esc(p.url || (siteUrl + '/privacy'));
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:linear-gradient(135deg,#378ADD,#185FA5)}' +
        '.body{padding:28px 32px}' +
        '.tag{display:inline-block;background:#e8f0fe;color:#185FA5;border-radius:6px;padding:4px 12px;font-size:.8rem;font-weight:600;margin-bottom:14px}' +
        '.title{font-size:1.2rem;font-weight:700;color:#1a1a2e;margin-bottom:14px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:16px}' +
        '.summary{background:#f8fafc;border-left:4px solid #378ADD;border-radius:0 8px 8px 0;padding:14px 16px;font-size:.88rem;color:#444;line-height:1.8;margin-bottom:18px}' +
        '.btn-wrap{text-align:center;margin:20px 0}' +
        '.btn{display:inline-block;padding:12px 32px;border-radius:8px;font-size:.92rem;font-weight:700;text-decoration:none;background:#378ADD;color:#fff}' +
        '.btn:hover{background:#185FA5}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="tag">合规通知 · v' + version + '</div>' +
        '<div class="title">' + title + '</div>' +
        '<div class="text">你好，<b>' + name + '</b>：<br>我们更新了隐私政策，以更清晰地说明我们如何收集、使用和保护你的信息。请抽空查阅，继续使用即代表你同意更新后的政策。</div>' +
        (summary ? '<div class="summary">' + summary + '</div>' : '') +
        '<div class="btn-wrap"><a href="' + url + '" class="btn">查看隐私政策</a></div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a></div>' +
        '</div></div></body></html>';
}

// 申请通知邮件（通知作者：有人申请加入你的协作）
function renderApplyNoticeEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var applicantName = esc(p.applicantName || '一位用户');
    var projectTitle = esc(p.projectTitle || '作品');
    var postLink = esc(p.postLink || '');
    var siteUrl = esc(p.siteUrl || '');
    // 邮件内直接审批链接（带签名 token）
    var base = (siteUrl || 'https://codechat.codemao.64mowan.top');
    var approveUrl = '', rejectUrl = '';
    if (p.postId && p.appId) {
        approveUrl = base + '/api/kitten4/recruitment/email-action/' + encodeURIComponent(p.postId) + '/' + encodeURIComponent(p.appId) + '/approve?token=' + encodeURIComponent(makeReviewToken(p.postId, p.appId, 'approve'));
        rejectUrl = base + '/api/kitten4/recruitment/email-action/' + encodeURIComponent(p.postId) + '/' + encodeURIComponent(p.appId) + '/reject?token=' + encodeURIComponent(makeReviewToken(p.postId, p.appId, 'reject'));
    }
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:linear-gradient(135deg,#378ADD,#185FA5)}' +
        '.body{padding:28px 32px}.applicant{display:flex;align-items:center;gap:12px;margin-bottom:18px}' +
        '.avatar{width:48px;height:48px;border-radius:50%;object-fit:cover;border:2px solid #e8f0fe}' +
        '.avatar-placeholder{width:48px;height:48px;border-radius:50%;background:#e8f0fe;display:flex;align-items:center;justify-content:center;color:#378ADD;font-size:1.2rem;font-weight:700}' +
        '.applicant-info .name{font-size:1rem;font-weight:600;color:#1a1a2e}' +
        '.applicant-info .action{font-size:.82rem;color:#378ADD;margin-top:2px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:20px}' +
        '.btn-wrap{text-align:center;margin:20px 0}' +
        '.btn{display:inline-block;padding:11px 28px;border-radius:8px;font-size:.9rem;font-weight:600;text-decoration:none;background:#fff;color:#1a1a2e;border:1px solid #d1d5db}' +
        '.btn:hover{border-color:#378ADD;color:#378ADD}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="applicant">' +
        (p.applicantAvatar ? '<img src="' + esc(p.applicantAvatar) + '" class="avatar" alt="avatar">' : '<div class="avatar-placeholder">' + (applicantName.charAt(0) || '?') + '</div>') +
        '<div class="applicant-info"><div class="name">' + applicantName + '</div><div class="action">申请加入你的协作</div></div>' +
        '</div>' +
        '<div class="text">你好，<b>' + name + '</b>：<br><b style="color:#378ADD">' + applicantName + '</b> 申请加入你的协作项目《' + projectTitle + '》。你可以直接在邮件里处理，或前往招募帖查看。</div>' +
        (approveUrl || rejectUrl ? '<div class="btn-wrap">' +
            (approveUrl ? '<a href="' + approveUrl + '" class="btn btn-green" style="margin-right:8px;background:#22c55e;border-color:#16a34a;color:#fff;">同意加入</a>' : '') +
            (rejectUrl ? '<a href="' + rejectUrl + '" class="btn" style="background:#fff;color:#666;border:1px solid #d1d5db;">拒绝</a>' : '') +
            '</div>' : '') +
        (postLink ? '<div style="text-align:center;margin-top:6px;"><a href="' + (base + '/recruit/msgcenter?wn=' + encodeURIComponent(p.appId || '')) + '" style="font-size:.8rem;color:#378ADD;text-decoration:none;">或前往消息中心查看 ›</a></div>' : '') +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="https://codechat.codemao.64mowan.top/security/#ch-emailjoin" style="color:#5eead4;text-decoration:underline;">为什么我会收到这封邮件？查看《权限与原理说明》 &rarr;</a><br>你也可以在官网设置中管理通知偏好。</div>' +
        '</div></div></body></html>';
}

// 审批结果邮件（通知申请方：通过/被拒）
function renderApprovalResultEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var projectTitle = esc(p.projectTitle || '作品');
    var authorName = esc(p.authorName || '作者');
    var approved = p.approved === true;
    var inviteUrl = esc(p.inviteUrl || '');
    var siteUrl = esc(p.siteUrl || '');
    var barColor = approved ? 'linear-gradient(135deg,#22c55e,#16a34a)' : 'linear-gradient(135deg,#ef4444,#dc2626)';
    var iconSvg = approved
        ? '<svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="#22c55e" stroke-width="2"><path d="M22 11.08V12a10 10 0 1 1-5.93-9.14"/><polyline points="22 4 12 14.01 9 11.01"/></svg>'
        : '<svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="#ef4444" stroke-width="2"><circle cx="12" cy="12" r="10"/><line x1="15" y1="9" x2="9" y2="15"/><line x1="9" y1="9" x2="15" y2="15"/></svg>';
    var titleText = approved ? '加入申请已通过' : '加入申请未通过';
    var mainText = approved
        ? ('你好，<b>' + name + '</b>：<br><b style="color:#22c55e">' + authorName + '</b> 已同意你加入协作项目《' + projectTitle + '》。点击下方按钮即可进入协作。')
        : ('你好，<b>' + name + '</b>：<br>很遗憾，<b style="color:#ef4444">' + authorName + '</b> 暂未同意你加入协作项目《' + projectTitle + '》。这可能是因为协作者名额已满或其他原因。');
    var btnHtml = approved && inviteUrl
        ? ('<div class="btn-wrap"><a href="' + inviteUrl + '" class="btn btn-green">进入协作</a></div>')
        : '';
    var hintHtml = approved
        ? ('<div class="hint">如果链接无法打开，请复制以下地址到浏览器：<br><span style="word-break:break-all;color:#0369a1;font-size:.8rem">' + inviteUrl + '</span></div>')
        : ('<div class="hint">你可以尝试联系作者了解更多详情，或在官网查看其他招募帖。</div>');

    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:' + barColor + '}' +
        '.body{padding:28px 32px}.icon{width:48px;height:48px;display:flex;align-items:center;justify-content:center;margin-bottom:16px}' +
        '.title{font-size:1.2rem;font-weight:700;color:#1a1a2e;margin-bottom:12px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:16px}' +
        '.btn-wrap{text-align:center;margin:20px 0}' +
        '.btn{display:inline-block;padding:11px 28px;border-radius:8px;font-size:.9rem;font-weight:600;text-decoration:none;background:#fff;color:#1a1a2e;border:1px solid #d1d5db}' +
        '.btn-green{color:#16a34a;border-color:#86efac}.btn-green:hover{background:#f0fdf4}' +
        '.hint{font-size:.82rem;color:#888;background:#f8fafc;padding:12px 16px;border-radius:8px;margin-top:16px;line-height:1.6}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body"><div class="icon">' + iconSvg + '</div>' +
        '<div class="title">' + titleText + '</div>' +
        '<div class="text">' + mainText + '</div>' +
        btnHtml + hintHtml +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送。</div>' +
        '</div></div></body></html>';
}

// 首页投稿/首页精选审批结果邮件（通知投稿人：通过/未通过）
/* ★ wr33k：加固定 CSS（彩色顶条 + 圆形图标 + 居中按钮 + 提示块 + 页脚），
 *   原来只有文字段落，QQ 邮箱里渲染出来很丑。首页精选审批邮件也已改走这个模板。
 *   可选字段：kindName（栏目名，显示在正文里）、btnText（按钮文案，默认「回到 CodeChat」）。 */
function renderHomeSubResultEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(p.name || '用户');
    var workTitle = esc(p.workName || '作品');
    var adminName = esc(p.adminName || '管理员');
    var reason = esc(p.reason || '');
    var kindName = p.kindName ? esc(p.kindName) : '';
    var siteUrl = esc(p.siteUrl || '');
    var approved = p.approved === true;
    var barColor = approved ? 'linear-gradient(135deg,#22c55e,#16a34a)' : 'linear-gradient(135deg,#ef4444,#dc2626)';
    var iconSvg = approved
        ? '<svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="#22c55e" stroke-width="2"><path d="M22 11.08V12a10 10 0 1 1-5.93-9.14"/><polyline points="22 4 12 14.01 9 11.01"/></svg>'
        : '<svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="#ef4444" stroke-width="2"><circle cx="12" cy="12" r="10"/><line x1="15" y1="9" x2="9" y2="15"/><line x1="9" y1="9" x2="15" y2="15"/></svg>';
    var titleText = approved
        ? (kindName ? kindName + '申请已通过' : '首页投稿已通过')
        : (kindName ? kindName + '申请未通过' : '首页投稿未通过');
    var kwTip = kindName ? '提交的【' + kindName + '】申请' : '的投稿申请';
    var mainText = approved
        ? ('你好，<b>' + name + '</b>：<br>你对《<b style="color:#16a34a">' + workTitle + '</b>》' + kwTip + '已通过审核。<br>管理员 <b>' + adminName + '</b> 已为你安排展示，刷新首页就能看到啦。')
        : ('你好，<b>' + name + '</b>：<br>很遗憾，你对《<b style="color:#dc2626">' + workTitle + '</b>》' + kwTip + '未通过审核。<br>管理员 <b>' + adminName + '</b> 给出了以下原因，你可以修改后再试一次。');
    var reasonHtml = reason
        ? ('<div class="reason"><span class="reason-lb">管理员留言</span>' + reason + '</div>')
        : '';
    var btnHtml = siteUrl
        ? ('<div class="btn-wrap"><a href="' + siteUrl + '/" class="btn btn-green">' + esc(p.btnText || '回到 CodeChat') + '</a></div>')
        : '';
    var hintHtml = approved
        ? ('<div class="hint">如果按钮无法打开，请复制以下地址到浏览器：<br><span class="mono">' + siteUrl + '/</span></div>')
        : ('<div class="hint">你可以在官网对应板块重新发布，或换个关键词再申请一次。</div>');

    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}' +
        'body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,"PingFang SC","Microsoft YaHei",sans-serif;' +
        'background-color:#f5f7fa;color:#1a1a2e;padding:20px 0;-webkit-font-smoothing:antialiased}' +
        '.wrap{max-width:560px;margin:0 auto}' +
        '.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:' + barColor + '}' +
        '.body{padding:28px 32px}' +
        '.icon{width:48px;height:48px;border-radius:50%;background:' + (approved ? '#f0fdf4' : '#fef2f2') + ';' +
        'display:flex;align-items:center;justify-content:center;margin-bottom:16px}' +
        '.title{font-size:1.2rem;font-weight:700;color:#1a1a2e;margin-bottom:12px;line-height:1.5}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:16px}' +
        '.text b{font-weight:600}' +
        '.reason{background:#f8fafc;border-left:3px solid ' + (approved ? '#22c55e' : '#ef4444') + ';' +
        'border-radius:8px;padding:14px 18px;margin-top:4px;font-size:.88rem;line-height:1.75;color:#334155}' +
        '.reason-lb{display:block;font-weight:600;color:#475569;margin-bottom:4px;font-size:.8rem;letter-spacing:.02em}' +
        '.btn-wrap{text-align:center;margin:24px 0 4px}' +
        '.btn{display:inline-block;padding:11px 30px;border-radius:8px;font-size:.9rem;font-weight:600;text-decoration:none;background:#fff;color:#1a1a2e;border:1px solid #d1d5db}' +
        '.btn-green{color:#16a34a;border-color:#86efac;background:#f0fdf4}' +
        '.hint{font-size:.82rem;color:#888;background:#f8fafc;padding:12px 16px;border-radius:8px;margin-top:16px;line-height:1.6}' +
        '.mono{word-break:break-all;color:#0369a1;font-size:.8rem}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '@media only screen and (max-width:600px){.body{padding:24px 20px}.footer{padding:14px 20px}}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body"><div class="icon">' + iconSvg + '</div>' +
        '<div class="title">' + titleText + '</div>' +
        '<div class="text">' + mainText + '</div>' +
        reasonHtml + btnHtml + hintHtml +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送。</div>' +
        '</div></div></body></html>';
}

// POST /api/codemao/email/bind-request —— 用户提交邮箱，发验证邮件
app.post('/api/codemao/email/bind-request', (req, res) => {
    const { userId, email } = req.body || {};
    if (!userId) return res.status(400).json({ success: false, msg: '缺少用户 ID' });
    if (!email) return res.status(400).json({ success: false, msg: '请输入邮箱地址' });
    // 越权防护：绑定邮箱只能本人操作（cookie codechat_uid 必须等于 userId）
    // ★ 2026-09-14：改成严格 gate（旧 _reqAllowed 只认来源白名单，构造请求即可冒充任何 uid）
    if (!_reqSelf(req, userId)) return res.status(403).json({ success: false, msg: '无权操作：请从本站或已登录环境操作' });
    // 限流：防止被当成“任意邮箱轰炸器”（每 uid 10 分钟 5 封，同一邮箱每小时 3 封）
    if (!rateLimit('bind_uid_' + userId, 5, 10 * 60 * 1000) || !rateLimit('bind_mail_' + String(email).toLowerCase().trim(), 3, 60 * 60 * 1000)) {
        return res.status(429).json({ success: false, msg: '发送太频繁，请稍后再试' });
    }

    // 基本格式校验
    var emailTrimmed = String(email).toLowerCase().trim();
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(emailTrimmed)) {
        return res.status(400).json({ success: false, msg: '邮箱格式不正确' });
    }

    // 检查邮件功能是否可用
    const transport = getMailTransport();
    const mailCfg = loadMailConfig();
    if (!transport || !mailCfg) {
        return res.status(503).json({ success: false, msg: '邮件服务暂未配置，请联系管理员' });
    }

    // 查询用户信息（用于邮件模板中的昵称/头像）
    var users = readData('users');
    var user = users.find(function(u) { return _ccUidEq(u.id, userId); }) || {};

    // 生成验证 token
    var token = genEmailToken(userId, emailTrimmed);
    var verifyUrl = (mailCfg.siteUrl || 'https://codechat.codemao.64mowan.top') +
        '/api/codemao/email/verify?token=' + token;

    // 发送邮件（from 由 sendMailWithRetry 按 verify→safety 账号自动补全）
    var mailOptions = {
        to: emailTrimmed,
        subject: '【CodeChat】请验证你的邮箱',
        html: renderVerificationEmailHtml({
            name: user.nickname || ('用户' + userId),
            email: emailTrimmed,
            avatar: user.avatar || '',
            verifyUrl: verifyUrl,
            tokenExpiry: '15分钟'
        })
    };

    sendMailWithRetry(mailOptions, 'verify').then(function() {
        res.json({
            success: true,
            msg: '验证邮件已发送，请查收',
            // 开发时可回传便于调试；生产环境建议去掉
            _debugToken: process.env.NODE_ENV === 'development' ? token : undefined
        });
    }).catch(function(err) {
        res.status(500).json({ success: false, msg: '邮件发送失败: ' + err.message + '（已加入重试队列）' });
    });
});

// GET /api/codemao/email/verify?token=xxx —— 验证邮箱（浏览器直接访问，返回 HTML 页面）
app.get('/api/codemao/email/verify', (req, res) => {
    var token = (req.query.token || '').toString().trim();
    if (!token || token.length !== EMAIL_TOKEN_LEN) {
        return res.status(400).type('html').send(renderVerifyEmailHtml({
            success: false, error: '缺少或格式错误的验证令牌。'
        }));
    }

    var record = EMAIL_VERIFY_TOKENS.get(token);
    if (!record) {
        return res.status(410).type('html').send(renderVerifyEmailHtml({
            success: false, error: '验证令牌不存在（可能已使用或从未生成）。'
        }));
    }

    if (Date.now() > record.expiresAt) {
        EMAIL_VERIFY_TOKENS.delete(token);
        return res.status(410).type('html').send(renderVerifyEmailHtml({
            success: false, error: '验证链接已过期（有效期 24 小时）。请重新发送验证邮件。'
        }));
    }

    // 单次使用——立即删除 token（防重放）
    EMAIL_VERIFY_TOKENS.delete(token);

    // 写入用户的 email 字段
    // ★ 2026-09-13：必须走内存权威副本（readData+writeData 会拿旧盘快照覆盖未落盘的并发改动）
    var users = _readUsersCached();
    if (!Array.isArray(users)) users = [];
    var idx = users.findIndex(function(u) { return u.id === record.userId; });
    if (idx === -1) {
        // 用户不存在则创建（边界情况：先绑邮箱再注册）
        users.push({ id: record.userId, nickname: '', avatar: '', level: 0, online: false, lastActive: 0 });
        idx = users.length - 1;
    }
    users[idx].email = record.email;
    users[idx].emailVerified = true;
    users[idx].emailVerifiedAt = Date.now();
    _writeUsersDeferred(users);
    delete _userCache[record.userId]; // 清缓存，让下次 fetchUser 拿到最新邮箱状态

    console.log('[EMAIL] ✅ 邮箱验证成功 userId=' + record.userId + ' email=' + record.email);

    // 返回漂亮的 HTML 成功页面
    res.type('html').send(renderVerifyEmailHtml({
        success: true,
        name: users[idx].nickname || ('用户' + record.userId),
        email: record.email,
        avatar: users[idx].avatar || '',
        siteUrl: req.headers['x-forwarded-proto'] === 'http' ?
            'http://' + req.get('host') : 'https://codechat.codemao.64mowan.top'
    }));
});

// ===== 2026-09-16 签发/续签签名会话（唯一可信的身份来源）=====
// ① 已持有有效票据 → 直接滑动续签（不需要再传编程猫 cookie）
// ② 否则用请求方自己的编程猫 cookie 向官方确认「你到底是谁」，只在本请求内存里中转，绝不落盘
app.post('/api/codemao/auth/session', async (req, res) => {
    try {
        const cur = _readAuthToken(req);
        const sess = _verifySession(cur);
        const cookie = (req.body && req.body.cookie) ? String(req.body.cookie) : '';
        /* ★★★ 2026-11-29【严重·换账号串号】
           旧逻辑：只要票据有效就无条件续签，【完全不看请求里的 cookie 是谁】。
           后果：用户从账号 A 切到 B 后，浏览器里 A 的 codechat_token 还在，
                 任何一次 force:false 的续签都会把 A 的票据刷得更新，
                 于是「登录了 B，发消息/进官网却仍是 A 的身份」。
           修法：凡是带了 cookie 的请求，就必须核对「cookie 指向的人 == 票据里的人」。
                 不一致 → 作废旧票据，要求走完整核验（客户端会清本地身份重登）。 */
        if (sess && cookie) {
            try {
                const _realId = await _ccVerifyCodemaoCookie(cookie);
                const _sessCc = String(_ccNormalizeUid(String(sess.uid)));
                const _realCc = (_realId && _realId.id) ? String(_ccGetOrCreate('sq:' + String(_realId.id))) : '';
                /* ★ 核验失败（cookie 已过期 / 编程猫侧登出）时【不能直接踢人】：
                   实测有旧版扩展用户（build=cc271e）编程猫 cookie 早已过期，
                   但 codechat_token 仍有效、聊天功能正常。若这里返回 401，
                   会把一批正常老用户踢下线 —— 这是误伤。
                   正确处理：
                     · 核验成功 + 身份一致   → 正常续签
                     · 核验成功 + 身份不一致 → 409 拒绝（真·换账号，必须重登）
                     · 核验失败（cookie 无效）→ 不刷新、但也不拒；
                                               旧票据按原有效期自然过期，
                                               用户下次真正登录时会走完整核验。 */
                if (!_realCc) {
                    console.log('[AUTH] 续签请求带 cookie 但核验失败（cookie 已失效）→ 保持旧票据不刷新 票据cc=' + _sessCc);
                    const _normOld = _ccNormalizeUid(String(sess.uid));
                    _setSessionCookies(res, _normOld);
                    return res.json({ success: true, uid: String(sess.uid), ccUid: _normOld, token: cur, refreshed: false, cookieStale: true });
                }
                if (_sessCc !== _realCc) {
                    console.log('[AUTH][SEC] 票据与当前登录态不符 → 拒绝续签 票据cc=' + _sessCc + ' 实际cc=' + _realCc + ' 实际uid=' + String(_realId.id));
                    try {
                        res.append('Set-Cookie', 'codechat_token=; Path=/; Secure; SameSite=None; Max-Age=0; HttpOnly');
                        res.append('Set-Cookie', 'codechat_uid=; Path=/; Secure; SameSite=None; Max-Age=0');
                        res.append('Set-Cookie', 'codechat_token=; Path=/; Domain=.64mowan.top; Secure; SameSite=None; Max-Age=0; HttpOnly');
                        res.append('Set-Cookie', 'codechat_uid=; Path=/; Domain=.64mowan.top; Secure; SameSite=None; Max-Age=0');
                    } catch (e) {}
                    return res.status(409).json({
                        success: false, code: 'identity_changed', needRebind: true,
                        msg: '检测到当前登录的编程猫账号已变更，请重新登录 CodeChat。'
                    });
                }
            } catch (eSec) { console.log('[AUTH][SEC] 一致性校验异常: ' + eSec.message); }
        }
        if (sess && !(req.body && req.body.force)) {
            // ★ CC 层 v2：滑动续签时旧 uid 票据 → 升级签发 ccUid 票据（客户端无缝过渡）
            const _su = _ccNormalizeUid(String(sess.uid));
            _setSessionCookies(res, _su);
            return res.json({ success: true, uid: String(sess.uid), ccUid: _su, token: _signSession(_su), refreshed: true });
        }
        const _src = (req.body && req.body.fromPage) ? 'page' : 'bg';
        console.log('[AUTH] 尝试签发 src=' + _src + ' cookieLen=' + cookie.length + ' bodyUid=' + String((req.body && req.body.uid) || '-'));
        if (!cookie || cookie.length > 8000) return res.status(400).json({ success: false, msg: '缺少编程猫登录凭证' });
        const _ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x').split(',')[0].trim();
        if (!rateLimit('auth-' + _ip, 30, 600000)) return res.status(429).json({ success: false, msg: '请求过于频繁，请稍后再试' });
        // ★ 2026-09-17：诊断 + 双方案重试（A 带 Referer/Origin；B 只带 Cookie+UA）
        const _ckNames = String(cookie).split(';').map(function(x){ return String(x).split('=')[0].trim(); }).filter(Boolean);
        console.log('[AUTH] cookieNames(' + _ckNames.length + '): ' + _ckNames.slice(0, 40).join(','));
        const _ua = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/152.0.0.0 Safari/537.36';
        async function _tryOfficial(extra) {
            const _h = Object.assign({ 'Cookie': cookie, 'User-Agent': _ua, 'Accept': 'application/json, text/plain, */*' }, extra || {});
            const rr = await fetch('https://api.codemao.cn/web/users/details', { headers: _h });
            let tt = ''; try { tt = await rr.text(); } catch (e) { tt = ''; }
            return { status: rr.status, body: tt };
        }
        let d = null;
        const vA = await _tryOfficial({ 'Referer': 'https://shequ.codemao.cn/', 'Origin': 'https://shequ.codemao.cn' });
        console.log('[AUTH] 官方校验A status=' + vA.status + ' len=' + vA.body.length + ' body=' + vA.body.slice(0, 180).replace(/\s+/g, ' '));
        try { d = JSON.parse(vA.body); } catch (e) { d = null; }
        if (!d || !d.id) {
            const vB = await _tryOfficial({});
            console.log('[AUTH] 官方校验B status=' + vB.status + ' len=' + vB.body.length + ' body=' + vB.body.slice(0, 180).replace(/\s+/g, ' '));
            if (vB.status === 200) { try { d = JSON.parse(vB.body); } catch (e) { d = null; } }
        }
        if (!d || !d.id) return res.status(401).json({ success: false, msg: '编程猫登录态无效' });
        const uid = String(d.id);
        // ★ 2026-11-01 CC 层 v2：shequ 登录 → 签发独立 ccUid（9 号段），旧 uid 数据自动迁移
        const ccUid = _ccGetOrCreate('sq:' + uid);
        const mapKey = 'sq:' + uid;
        const alreadyMapped = !!_ccReadUidMap()[mapKey + '.__done'];
        _ccLegacyUpgradeIfNeeded(uid, ccUid);   // 幂等：旧 shequ uid 数据迁移到新号（首次触发）
        _ccReadUidMap()[mapKey + '.__done'] = true; _ccWriteUidMap(_ccReadUidMap());
        // 兼容：WS/DM 全站认 ccUid；auth/session 的旧客户端期望 uid=编程猫 id —— 保留原字段 + 附加 ccUid
        const token = _setSessionCookies(res, ccUid);
        console.log('[AUTH] 签发会话 uid=' + uid + ' ccUid=' + ccUid + ' ip=' + _ip + ' src=' + _src);
        res.json({
            success: true, uid: uid, ccUid: ccUid, token: token,
            nickname: d.nickname || '', avatar: d.avatar_url || d.avatar || '', level: d.author_level || 0
        });
    } catch (e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

// ===== 2026-09-17 扩展探针：把「领票据」每一步的状态打到服务端日志（只记日志，不做任何鉴权）=====
app.get('/api/codemao/auth/probe', (req, res) => {
    try {
        const _ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x').split(',')[0].trim();
        console.log('[AUTH][probe] ip=' + _ip + ' stage=' + String(req.query.stage || '-') +
            ' build=' + String(req.query.b || '-') + ' uid=' + String(req.query.u || '-') +
            ' e=' + String(req.query.e || '-').slice(0, 160));
    } catch (e) {}
    res.json({ ok: true });
});

// ===== 2026-09-16 自检入口：我在服务端眼里是谁？=====
// 浏览器直接开 https://64mowan.top/api/codemao/auth/whoami 就能看到：
//   via=token    => 带的是合法签名票据（正常）
//   via=legacy   => 只带了明文 uid（过渡期才可能）
//   via=none     => 什么都没带（扩展没更新 / 没领到票据）
app.get('/api/codemao/auth/whoami', (req, res) => {
    try {
        try {
            const _wip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x').split(',')[0].trim();
            console.log('[AUTH][whoami] ip=' + _wip + ' ua=' + String(req.headers['user-agent'] || '').slice(0, 60));
        } catch (e) {}
        const t = _readAuthToken(req);
        const sess = _verifySession(t);
        const legacyOn = _allowLegacyAuth();
        if (sess) return res.json({ success: true, via: 'token', uid: sess.uid, expiresInMs: sess.exp - Date.now(), legacyAllowed: legacyOn });
        const lu = _legacyUid(req);
        if (t) return res.json({ success: false, via: 'token-invalid', uid: lu || '', hasTokenCookie: true, hasUidCookie: !!lu, legacyAllowed: legacyOn });
        return res.json({ success: false, via: lu ? 'legacy' : 'none', uid: lu || '', hasTokenCookie: false, hasUidCookie: !!lu, legacyAllowed: legacyOn });
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});

// ===== 2026-11-01 CC 身份层：pickcat cookie 断言 + cc 账号 get-or-create =====
// 背景：OAuth 被 pickcat 官方否决（2026-11-01 用户确认），改用 cookie 值断言——
//   插件用 chrome.cookies 读 pickcat_session 值（HttpOnly，网页 JS 读不到但扩展 API 可读）
//   → POST 给本服务器 → 服务器带该值向 pickcat 官方验证 → get-or-create cc 账号 → 签发本站会话。
// ★ ccUid 规则（v2，2026-11-01 用户要求：独立数字 ID，不用编程猫 uid）：
//   所有 ccUid = 9 开头的独立数字号段（9000000000+，不与编程猫 uid 撞）。
//   映射关系存 cc_uid_map.json：{ shequUid → ccUid, pickcatUuid → ccUid }，自动 get-or-create。
//   ★ 兼容：codechat_token 仍可签旧 uid（存量会话自然过渡）；WS/DM/官网全部用新 ccUid。
//   迁移：首次访问时若发现旧 ccUid（shequ uid 或 cc_xxx）→ 自动升级为新号并迁移数据（幂等）。
const CC_IDENTITY_FILE = path.join(DATA_DIR, 'cc_identities.json');
const CC_UID_MAP_FILE = path.join(DATA_DIR, 'cc_uid_map.json');
let _ccIdentityCache = null;
let _ccUidMapCache = null;
function _ccReadIdentities() {
    if (_ccIdentityCache) return _ccIdentityCache;
    try { _ccIdentityCache = JSON.parse(fs.readFileSync(CC_IDENTITY_FILE, 'utf-8')); } catch (e) { _ccIdentityCache = []; }
    if (!Array.isArray(_ccIdentityCache)) _ccIdentityCache = [];
    /* ★ dev370【自愈】以 uidMap 为权威修正 identities 的 ccUid。
       历史 bug：合并时只改了 uidMap 指针，identities 里仍指向旧 ccUid
       ⇒ 同一身份在两处指向不同号 ⇒ 出现重复账号。
       现在每次读取时对齐（只改指向，不删身份记录）。 */
    try {
        const _um = _ccReadUidMap();
        let _dirty = false;
        _ccIdentityCache.forEach(x => {
            if (!x || !x.pid) return;
            const _k = (x.provider === 'pickcat' ? 'pc:' : 'sq:') + x.pid;
            const _auth = _um[_k];
            if (_auth && String(_auth) !== String(x.ccUid)) { x.ccUid = String(_auth); _dirty = true; }
        });
        if (_dirty) { try { fs.writeFileSync(CC_IDENTITY_FILE, JSON.stringify(_ccIdentityCache, null, 2), 'utf-8'); } catch (e) {} }
    } catch (e) {}
    return _ccIdentityCache;
}
function _ccWriteIdentities(list) {
    _ccIdentityCache = list;
    try { fs.writeFileSync(CC_IDENTITY_FILE, JSON.stringify(list, null, 2), 'utf-8'); } catch (e) {}
}
function _ccReadUidMap() {
    if (_ccUidMapCache) return _ccUidMapCache;
    try { _ccUidMapCache = JSON.parse(fs.readFileSync(CC_UID_MAP_FILE, 'utf-8')); } catch (e) { _ccUidMapCache = {}; }
    if (!_ccUidMapCache || typeof _ccUidMapCache !== 'object') _ccUidMapCache = {};
    return _ccUidMapCache;
}
function _ccWriteUidMap(m) {
    _ccUidMapCache = m;
    try { fs.writeFileSync(CC_UID_MAP_FILE, JSON.stringify(m, null, 2), 'utf-8'); } catch (e) {}
}
/* ★ 2026-11-05：「是否关联 pickcat 与编程猫」开关。
   ★ 默认【开启】—— 用户明确「我就是要自动双身份关联」，
     所以这里不改现有行为：只有被显式关掉（存 false）的人才隐藏第二身份。
   只有 pickcat 身份的人不受影响（没有"另一半"可言）。 */
const CC_LINK_FILE = path.join(DATA_DIR, 'cc_link.json');
let _ccLinkCache = null;
function _ccReadLinkMap() {
    if (_ccLinkCache) return _ccLinkCache;
    try { _ccLinkCache = JSON.parse(fs.readFileSync(CC_LINK_FILE, 'utf-8')); } catch (e) { _ccLinkCache = {}; }
    if (!_ccLinkCache || typeof _ccLinkCache !== 'object') _ccLinkCache = {};
    return _ccLinkCache;
}
function _ccWriteLinkMap(m) {
    _ccLinkCache = m;
    try { fs.writeFileSync(CC_LINK_FILE, JSON.stringify(m, null, 2), 'utf-8'); } catch (e) {}
}
function _ccLinkEnabled(ccUid) {
    try {
        if (!_ccLegacyOf(ccUid)) return true;            // pickcat-only：恒可用
        const v = _ccReadLinkMap()[String(ccUid)];
        return v !== false;                              // ★ 默认开启，只有显式 false 才关
    } catch (e) { return true; }
}
function _ccSetLinkEnabled(ccUid, on) {
    try {
        const m = _ccReadLinkMap();
        if (on) delete m[String(ccUid)];                 // 回到默认（开启）
        else m[String(ccUid)] = false;                   // 显式关闭
        _ccWriteLinkMap(m);
        return true;
    } catch (e) { return false; }
}

// 判断是否已是新号段 ccUid（9 开头 10 位数字）
function _ccIsNewUid(u) { return /^9\d{9}$/.test(String(u)); }
// ★ 视角翻译辅助：ccUid → 该账号的"旧世界 uid"（编程猫 uid，若存在映射）。旧客户端只认这个。
function _ccLegacyOf(ccUid) {
    const map = _ccReadUidMap();
    for (const k of Object.keys(map)) {
        if (k.indexOf('sq:') === 0 && String(map[k]) === String(ccUid)) return k.slice(3);
    }
    return null;
}
// ★ 写入归一化：旧客户端报来的 shequ uid / cc_xxx → 统一成当前 ccUid（若映射存在）
function _ccNormalizeUid(u) {
    u = String(u || '');
    if (!u) return u;
    if (_ccIsNewUid(u)) return u;
    if (/^cc_/.test(u)) { const m = _ccReadUidMap()['pc:' + u.slice(3)]; return m ? String(m) : u; }
    if (/^\d+$/.test(u)) { const m = _ccReadUidMap()['sq:' + u]; return m ? String(m) : u; }
    return u;
}
// get-or-create：按 provider key（'sq:<uid>' 或 'pc:<uuid>'）拿新号段 ccUid
function _ccGetOrCreate(providerKey) {
    const map = _ccReadUidMap();
    if (map[providerKey] && _ccIsNewUid(map[providerKey])) return String(map[providerKey]);
    // 生成新号：9000000000 + 随机后 6 位，查重
    let nu;
    const used = new Set(Object.values(map).map(String));
    let tries = 0;
    do { nu = '9' + String(Math.floor(100000000 + Math.random() * 899999999)); tries++; }
    while (used.has(nu) && tries < 50);
    map[providerKey] = nu;
    _ccWriteUidMap(map);
    console.log('[CC][uidmap] ' + providerKey + ' → ' + nu);
    return nu;
}
// 旧 ccUid → 新 ccUid 升级（幂等；迁移 users.json 与业务数据）
const _ccLegacyUpgradeDone = new Set();
// ★ 2026-11-04 补齐（全量审计发现 114 处旧 uid 残留，散布 30 个文件）：
//   这些文件当初就没进迁移范围 → 评论/举报/分享/投稿的作者筛选与身份判定全部失效。
const _CC_MERGE_FILES = ['messages', 'forum_posts', 'forum_topics', 'forum_comments', 'reviews', 'work_reviews', 'work_cache', 'k4_owners', 'notifications', 'punishments', 'myb_share', 'plugin_ratings', 'home_submissions', 'home_pick_requests', 'home_picks', 'downloads', 'moderation_mailbox', 'reports', 'share_joins', 'wr_ratings', 'favorites'];
// 数组型 uid 字段（元素本身是 uid 字符串）
// ★ 2026-11-04 修复（用户实拍「协作者怎么都重复了」）：招募帖的名单型字段以前漏迁，
//   同一个人同时以「编程猫 uid」和「ccUid」存在 → 合并显示时重复。补全白名单。
const _CC_MERGE_ARRAY_FIELDS = ['likedUsers', 'favUsers', 'recruitedUsers', 'removedUsers', 'everJoinedUsers', 'allowedUserIds', 'silencedUids', 'adminIds', 'ids', 'userIds'];
// ★ 2026-11-04：字段白名单同样补齐（审计发现 submitterId / targetId 从没被迁移）
const _CC_MERGE_FIELDS = ['senderId', 'to', 'fromId', 'toId', 'userId', 'authorId', 'applicantId', 'uid', 'author', 'byId', 'claimerId', 'ownerUid', 'toUserId', 'reportedId', 'punishedUid', 'submitterId', 'targetId', 'operatorId', 'invitedId', 'joinedId', 'likerId', 'ownerId', 'workAuthorId', 'cmUid', 'user_id', 'punishedUserId'];
// ★ CC 层 v2：归一化 uid 比较——新旧 uid（ccUid ↔ 编程猫 uid）都算同一人。
//   用于 authorId 查询/比对：数据迁移前后、客户端新旧版本都能正确匹配（防"我的帖子消失"）。
function _ccUidEq(a, b) {
    a = String(a || ''); b = String(b || '');
    if (!a || !b) return false;
    if (a === b) return true;
    return _ccNormalizeUid(a) === _ccNormalizeUid(b);
}
// ★ CC 层 v2：归一化 uid 匹配列表过滤（p 的某字段 == 目标 uid，新旧都认）
function _ccMatchUid(fieldVal, target) { return _ccUidEq(fieldVal, target); }
// 迁：k4_recruit（CodeChat 招募帖，authorId=插件用户）
// 不迁：kitten4_collab 的 authorId、k4_recruit_collab 的 collaborators[].id —— 那是「K4 平台协作者」
//   （编程猫 uid，从 K4 面板 DOM 抓取），与 CodeChat 用户体系无关，迁了会破坏 K4 作者校验。
const _CC_MERGE_DIRS = ['k4_recruit'];
function _ccSafeFile(u) { return safeFile(String(u)); }
function _ccRewalkMergeIds(val, fromUid, toUid) {
    if (Array.isArray(val)) return val.map(v => _ccRewalkMergeIds(v, fromUid, toUid));
    if (val && typeof val === 'object') {
        const out = {};
        for (const k of Object.keys(val)) {
            const v = val[k];
            // ★ CC 层 v2：数组型 uid 字段（likedUsers/favUsers）→ 元素级替换（必须先于标量判断，
            //   否则单元素数组的 String(v) 会误等于 fromUid，把整个数组替换成字符串造成数据损坏）
            if (_CC_MERGE_ARRAY_FIELDS.includes(k) && Array.isArray(v)) {
                // ★ 2026-11-04：替换后按「同人」去重（fromUid 和 toUid 可能同时存在 → 变成两个 toUid）
                const _mapped = v.map(x => String(x) === String(fromUid) ? toUid : x);
                const _seen = new Set();
                out[k] = _mapped.filter(function (x) {
                    const key = String(x);
                    if (_seen.has(key)) return false;
                    _seen.add(key);
                    return true;
                });
                continue;
            }
            if (!Array.isArray(v) && String(v) === String(fromUid) && _CC_MERGE_FIELDS.includes(k)) { out[k] = toUid; continue; }
            out[k] = _ccRewalkMergeIds(v, fromUid, toUid);
        }
        return out;
    }
    return val;
}
function _ccLegacyUpgradeIfNeeded(oldUid, newUid) {
    const oldS = String(oldUid), newS = String(newUid);
    if (oldS === newS || _ccIsNewUid(oldS) || _ccLegacyUpgradeDone.has(oldS + '→' + newS)) return newS;
    _ccLegacyUpgradeDone.add(oldS + '→' + newS);
    try { // cc_identities 归属改写
        const list = _ccReadIdentities();
        list.forEach(x => { if (String(x.ccUid) === oldS) x.ccUid = newS; });
        _ccWriteIdentities(list);
    } catch (e) {}
    try { // users.json：条目 id 改写（资料保留）
        const users = _readUsersCached();
        const u = users.find(x => String(x.id) === oldS);
        if (u) {
            const tgt = users.find(x => String(x.id) === newS);
            if (tgt) { tgt.pc = u.pc || tgt.pc; if (!tgt.nickname && u.nickname) tgt.nickname = u.nickname; if (!tgt.avatar && u.avatar) tgt.avatar = u.avatar; users.splice(users.indexOf(u), 1); }
            else u.id = newS;
            _writeUsersDeferred(users);
        }
    } catch (e) {}
    _CC_MERGE_FILES.forEach(name => {
        try {
            const fp = path.join(DATA_DIR, name + '.json');
            if (!fs.existsSync(fp)) return;
            const raw = JSON.parse(fs.readFileSync(fp, 'utf-8'));
            const next = _ccRewalkMergeIds(raw, oldS, newS);
            if (JSON.stringify(next) !== JSON.stringify(raw)) {
                fs.writeFileSync(fp, JSON.stringify(next, null, 2), 'utf-8');
                console.log('[CC][upgrade] re-key ' + name + ' ' + oldS + '→' + newS);
            }
        } catch (e) {}
    });
    // ★ CC 层 v2 补全①：目录型数据（k4_recruit 数组 / k4_recruit_collab 协作者 / kitten4_collab 日志）
    _CC_MERGE_DIRS.forEach(sub => {
        try {
            const dir = path.join(DATA_DIR, sub);
            if (!fs.existsSync(dir)) return;
            fs.readdirSync(dir).filter(f => /\.json$/.test(f)).forEach(f => {
                try {
                    const fp = path.join(dir, f);
                    const raw = JSON.parse(fs.readFileSync(fp, 'utf-8'));
                    const next = _ccRewalkMergeIds(raw, oldS, newS);
                    if (JSON.stringify(next) !== JSON.stringify(raw)) {
                        fs.writeFileSync(fp, JSON.stringify(next, null, 2), 'utf-8');
                        console.log('[CC][upgrade] re-key ' + sub + '/' + f + ' ' + oldS + '→' + newS);
                    }
                } catch (e) {}
            });
        } catch (e) {}
    });
    // ★ CC 层 v2 补全②：文件名=uid 的数据（myb 云积木）→ 合并迁移到 ccUid 文件
    try {
        const mybDir = path.join(DATA_DIR, 'myb');
        const oldF = path.join(mybDir, _ccSafeFile(oldS) + '.json');
        if (fs.existsSync(oldF)) {
            const newF = path.join(mybDir, _ccSafeFile(newS) + '.json');
            let oldDoc = null, newDoc = null;
            try { oldDoc = JSON.parse(fs.readFileSync(oldF, 'utf-8')); } catch (e) {}
            try { newDoc = JSON.parse(fs.readFileSync(newF, 'utf-8')); } catch (e) {}
            if (oldDoc && Array.isArray(oldDoc.blocks)) {
                if (!newDoc || !Array.isArray(newDoc.blocks)) newDoc = { uid: newS, blocks: [], updatedAt: 0 };
                const ids = new Set(newDoc.blocks.filter(b => b && b.id).map(b => String(b.id)));
                oldDoc.blocks.forEach(b => { if (b && b.id && !ids.has(String(b.id))) newDoc.blocks.push(b); });
                newDoc.uid = newS;
                fs.writeFileSync(newF, JSON.stringify(newDoc, null, 2), 'utf-8');
                fs.renameSync(oldF, oldF + '.migrated');
                console.log('[CC][upgrade] myb merged ' + oldS + '→' + newS + ' blocks=' + newDoc.blocks.length);
            }
        }
    } catch (e) { console.log('[CC][upgrade] myb 失败: ' + e.message); }
    try { const ws = clients.get(oldS); if (ws) { clients.delete(oldS); try { ws.close(4002, 'cc upgraded'); } catch (e) {} } } catch (e) {}
    console.log('[CC][upgrade] ' + oldS + ' → ' + newS + ' 完成');
    return newS;
}
// pickcat uuid → 绑定记录
function _ccFindPickcat(pid) {
    return _ccReadIdentities().find(x => x && x.provider === 'pickcat' && String(x.pid) === String(pid)) || null;
}
/* ★ dev361：写入/更新 pickcat 绑定密钥（防冒充）。只在服务端生成，客户端仅保存副本。 */
function _ccSetPickcatSecret(pid, ccUid, secret) {
    try {
        if (!pid || !secret) return;
        const list = _ccReadIdentities();
        const i = list.findIndex(x => x && x.provider === 'pickcat' && String(x.pid) === String(pid));
        if (i < 0) return;
        list[i].bindSecret = String(secret);
        list[i].secretAt = Date.now();
        if (ccUid) list[i].ccUid = String(ccUid);
        _ccWriteIdentities(list);
    } catch (e) { console.warn('[CC][bind] 写入密钥失败: ' + e.message); }
}
/* ★ 2026-11-02：pickcat 的 level 是对象（{current:1}）不是数字 —— 必须抽出来，
   否则会污染 users.json 的 level，主页画不出等级徽章、排序也会乱。 */
/* ★★ 2026-11-08 气泡「等级错误/勋章没有」根治：
   pickcat 真实等级与勋章只能问 pickcat 公开 API（users/<uuid> 的 level.current、
   users/<uuid>/badges）；插件上报的是编程猫等级，之前污染了 u.pc.level（Lv2 的来历）。
   WS 消息处理器不是 async → 消息组装只同步读缓存，miss 时后台预热，下一条即可携带。 */
var _ccPcProfCache = {};   // uuid -> { at, level, badge:{name,url} }
function _ccPcProfileGet(uuid) {
    const key = String(uuid || '');
    if (!key) return null;
    const c0 = _ccPcProfCache[key];
    if (c0 && Date.now() - c0.at < 10 * 60000) return c0;
    if (!c0 || Date.now() - c0.at >= 10 * 60000) _ccPcProfileFetch(key);   // 后台预热（fire-and-forget）
    return c0 || null;   // 首次：先返回旧值/null
}
async function _ccPcProfileFetch(key) {
    const _ua = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 CodeChat/1.0';
    const out = { at: Date.now(), level: null, badge: null };
    try {
        const r1 = await fetch('https://pickcat.dao3.fun/api/v1/users/' + encodeURIComponent(key), { headers: { 'User-Agent': _ua, 'Accept': 'application/json' } });
        if (r1.ok) {
            const d1 = await r1.json();
            const lv = d1 && d1.level && Number(d1.level.current);
            if (Number.isFinite(lv)) out.level = lv;
        }
    } catch (e) {}
    try {
        const r2 = await fetch('https://pickcat.dao3.fun/api/v1/users/' + encodeURIComponent(key) + '/badges', { headers: { 'User-Agent': _ua, 'Accept': 'application/json' } });
        if (r2.ok) {
            const d2 = await r2.json();
            const items = (d2 && d2.items) || [];
            let newest = null;
            items.forEach(function (it) { if (it && it.badge && (!newest || String(it.grantedAt) > String(newest.grantedAt))) newest = it; });
            if (newest) {
                const img = newest.badge.image && newest.badge.image.url ? String(newest.badge.image.url) : '';
                out.badge = { name: String(newest.badge.name || '').slice(0, 20), url: img.indexOf('/api/v1/') === 0 ? img : '' };
            }
        }
    } catch (e) {}
    _ccPcProfCache[key] = out;
}
function _ccPcLevel(v) {
    if (v == null) return 0;
    if (typeof v === 'object') {
        const n = Number(v.current != null ? v.current : (v.level != null ? v.level : 0));
        return Number.isFinite(n) ? n : 0;
    }
    const n2 = Number(v);
    return Number.isFinite(n2) ? n2 : 0;
}
// 某 ccUid 名下的全部身份（shequ 身份不在此文件——ccUid 即 shequ uid）
function _ccIdentitiesOf(ccUid) {
    return _ccReadIdentities().filter(x => x && String(x.ccUid) === String(ccUid));
}
/* ★ dev338：权威取某个 ccUid 的 PickCat uuid + 关联状态。
   优先 cc_identities.json，缺失时回退 users.json 里的 u.pc.uuid / uid_map 的 pc: 映射，
   保证「任何 CodeChat 身份」都能明确返回 pcUuid（没绑就 null）和 linked（是否绑定）。 */
function _ccPcInfoOf(ccUid) {
    var info = { pcUuid: null, linked: false };
    if (!ccUid) return info;
    try {
        var pcs = _ccIdentitiesOf(ccUid);
        if (pcs.length && pcs[0].pid) { info.pcUuid = String(pcs[0].pid); info.linked = true; return info; }
    } catch (e) {}
    try {
        var u = (readData('users') || []).find(function (x) { return x && _ccUidEq(x.id, ccUid); });
        if (u && u.pc && u.pc.uuid) { info.pcUuid = String(u.pc.uuid); info.linked = true; return info; }
    } catch (e) {}
    try {
        var um = _ccReadUidMap();
        for (var k in um) {
            if (k.indexOf('pc:') === 0 && _ccUidEq(um[k], ccUid)) { info.pcUuid = k.slice(3); info.linked = true; return info; }
        }
    } catch (e) {}
    return info;
}
/* ★ 2026-11-02 用户要求（原话）：
   「CCuid 是编程猫 id + pickcat uid 的结合！！个人主页的路由是 CCuid，
     如果是 bcmid 或者 pickcatuid 就直接重定向！
     取消 pickcat 和编程猫主页是不一样的，按照 CCuid 搞成一样的，主页展示编程猫 id + pickcat id」
   ⇒ 任何入口（ccUid / 编程猫 uid / pickcat uuid / 旧 cc_xxx）都先解析成**唯一 ccUid**。 */
function _ccResolveIdentity(raw) {
    const s = String(raw == null ? '' : raw).trim();
    const out = { input: s, ccUid: '', bcmId: null, pcUuid: null, changed: false };
    if (!s) return out;
    const map = _ccReadUidMap();
    let cc = '';
    if (_ccIsNewUid(s)) {
        cc = s;
    } else if (/^cc_/.test(s)) {
        cc = String(map['pc:' + s.slice(3)] || '');
    } else if (/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i.test(s)) {
        // pickcat uuid
        cc = String(map['pc:' + s] || map['pc:' + s.toLowerCase()] || '');
    } else if (/^\d+$/.test(s)) {
        // 编程猫 uid
        cc = String(map['sq:' + s] || '');
    }
    if (!cc) {
        // 映射里没有 → 若本身是 9 号段的旧号段就以它为准，否则原样返回（调用方自行处理）
        cc = _ccIsNewUid(s) ? s : '';
    }
    if (!cc) return out;
    out.ccUid = String(cc);
    out.bcmId = _ccLegacyOf(cc) || null;
    const pcs = _ccIdentitiesOf(cc);
    if (pcs.length) out.pcUuid = pcs[0].pid || null;
    if (!out.bcmId && pcs.length && !_ccIsNewUid(s) && /^\d+$/.test(s)) out.bcmId = s;   // 映射异常时兜底
    out.changed = String(s) !== String(out.ccUid);
    return out;
}
/* ★ 2026-11-02：统一资料视图 —— 主页/接口一律按 ccUid 取，两边 ID 一起给。
   profileSource: 'codemao' | 'pickcat' | 'manual'（用户在编辑页三选一，默认 codemao）
   ★ 2026-11-04 重写（用户实拍「双身份却只有一个头像」）：
     社区头像与 pickcat 头像必须各自独立取值，绝不能因为主头像字段被污染而撞成同一张图。
     sqAvatar = 权威社区头像（u.sqAvatar 优先，其次未被 pickcat 污染的 u.avatar）
     pcAvatar = 权威 pickcat 头像（u.pc.avatar）
     big  = 资料来源选中的那张；small = 另一张（没有另一张 → 单头像，兼容只有单一身份的人） */
function _ccProfileView(ccUid, local, opts) {
    const u = local || {};
    /* ★ 2026-11-05：关联被关闭时 shequ 只显示编程猫信息（默认开启 ⇒ 行为不变）。
       资料来源即使曾被设成 pickcat 也退回 codemao，第二头像/等级一并隐藏。 */
    const _linkOn = _ccLinkEnabled(ccUid);
    const src = (!_linkOn && u.profileSource === 'pickcat')
        ? 'codemao'
        : ((u.profileSource === 'pickcat' || u.profileSource === 'manual') ? u.profileSource : 'codemao');
    const pc = _linkOn ? (u.pc || null) : null;
    const _isPcUrl = s => /^https:\/\/pickcat\.dao3\.fun/i.test(String(s || ''));
    const sqAvatar = u.sqAvatar || (_isPcUrl(u.avatar) ? '' : (u.avatar || ''));
    const sqNick = u.sqNickname || (_isPcUrl(u.avatar) ? '' : (u.nickname || ''));
    const pcAvatar = (pc && pc.avatar) || '';
    const pcNick = (pc && pc.nickname) || '';
    let nick = sqNick, av = sqAvatar;
    if (src === 'pickcat') { if (pcNick) nick = pcNick; if (pcAvatar) av = pcAvatar; }
    if (src === 'manual') { if (u.manualNickname) nick = u.manualNickname; if (u.manualAvatar) av = u.manualAvatar; }
    if (!av) av = src === 'pickcat' ? (pcAvatar || sqAvatar) : (sqAvatar || pcAvatar);
    // 小头像 = 与当前大头像不同的「另一半身份」；同一张或没有 → 空（前端只画一个）
    let small = '';
    if (src === 'pickcat') small = (sqAvatar && sqAvatar !== av) ? sqAvatar : '';
    else small = (pcAvatar && pcAvatar !== av) ? pcAvatar : '';
    return {
        ccUid: String(ccUid),
        bcmId: _ccLegacyOf(ccUid) || null,
        pcUuid: (function () { try { const p = _ccIdentitiesOf(ccUid); return p.length ? (p[0].pid || null) : null; } catch (e) { return null; } })(),
        profileSource: src,
        displayNickname: nick,
        displayAvatar: av,
        avatars: { big: av, small: small },
        levels: { bcm: Number(u.level) || 0, pc: _ccPcLevel(pc && pc.level) }
    };
}
/* ★ 2026-11-04 污染源头封堵（用户实拍「双身份却只有一个头像」反复出现）：
   u.avatar 的语义是【编程猫社区头像】。但 pickcat 页的插件上报的是 pickcat 头像，
   旧代码「客户端报什么就写什么」→ 社区头像位被 pickcat 图长期占用，
   于是 profileView 的 big 与 small 撞成同一张图，小头像被前端判「相同」丢弃。
   统一入口：任何「客户端上报资料」都必须走这里。
     · 来源是 pickcat（或 URL 就是 pickcat 域）→ 只写 u.pc.*，绝不碰 u.avatar/u.level
     · 来源是社区 → 写 u.avatar + u.sqAvatar（权威社区头像），昵称同理
     · pickcat-only 用户（没有 sq 映射）→ pickcat 图就是他的主图（正确，保持原行为） */
function _ccApplyReportedProfile(u, nickname, avatar, level, fromPickcat) {
    const _isPc = s => /^https:\/\/pickcat\.dao3\.fun/i.test(String(s || ''));
    const _hasSq = !!_ccLegacyOf(u.id);
    const pcSource = !!fromPickcat || _isPc(avatar);
    if (pcSource) {
        if (!_hasSq) {
            if (nickname && (!u.nickname || String(u.nickname).indexOf('用户') === 0)) u.nickname = nickname;
            if (avatar && !u.avatar) u.avatar = avatar;
            if (!u.level && Number.isFinite(level)) u.level = level;
        }
        if (!u.pc) u.pc = {};
        if (nickname) u.pc.nickname = nickname;
        if (avatar) u.pc.avatar = avatar;
        /* ★★ 2026-11-08 堵污染源：pickcat 页的 user_online 也会上报 level，
           那个是【编程猫】等级（Lv2）→ 写进 pc.level 就是气泡等级错误的根因。
           pickcat 真实等级只认权威链路（_ccSyncUserEntry 断言 / _ccPcProfileGet）。 */
        u.pc.at = Date.now();
        // 顺手清掉历史污染：有社区身份的人，主头像位不该是 pickcat 图
        if (_hasSq && _isPc(u.avatar) && u.sqAvatar) u.avatar = u.sqAvatar;
        return;
    }
    if (nickname) u.nickname = nickname;
    if (avatar) {
        u.avatar = avatar;
        u.sqAvatar = avatar;                       // 权威社区头像，独立保存不受来源切换影响
        if (nickname) u.sqNickname = nickname;
    }
    if (Number.isFinite(level)) u.level = level;
    /* ★ 2026-11-06 防串号：记下这份社区资料属于哪个编程猫 uid。
       同一台机器切换账号后，扩展可能拿 A 的资料配上 B 的 id 上报
       ⇒ 别人的号显示成你的昵称头像（用户看到的「有两个我」）。
       有 legacyUid 时才记（新号段没有社区身份，无从校验）。 */
    const _sqUidOfThis = _ccLegacyOf(u.id);
    if (_sqUidOfThis) u.sqProfileFor = _sqUidOfThis;
}

// 把 pickcat 资料同步进 users.json（与 shequ 用户同构 → 在线列表/私聊零改动）。
// pc 字段= pickcat 侧资料（列表双头像用），附加字段，2.6.7 忽略之。
function _ccSyncUserEntry(ccUid, pcProfile) {
    try {
        const users = _readUsersCached();
        let u = users.find(x => String(x.id) === String(ccUid));
        if (!u) { u = { id: String(ccUid), nickname: '', avatar: '', level: 0 }; users.push(u); }
        // ★ 2026-11-02 修复：这里只负责「pickcat-only 新号的第一份资料」。
        //   以前无条件覆盖 nickname/avatar/level → 双绑定用户每次打开 pickcat 页，
        //   她的编程猫社区头像、昵称、社区等级都会被 pickcat 资料冲掉
        //   （官网资料页头像变成 pickcat、等级徽章从 Lv2 掉到 Lv1、大/小头像画成同一张图）。
        //   pickcat 侧资料永远只写进 u.pc，主资料只在为空时兜底。
        const nick = String(pcProfile.username || '').slice(0, 40);
        const avatar = String(pcProfile.avatar || '');
        /* ★ 2026-11-04 修复（用户实拍「双身份却只有一个头像 / 大小头像同图」）：
           旧守卫是 `if (avatar && !u.avatar)` —— 首次 pickcat 登录时主头像还是空，
           pickcat 头像就趁虚占住了「社区头像」这个位置，之后再也拿不到社区图，
           于是 profileView 的 big 与 small 变成同一张图，小头像被前端判「相同」丢弃。
           正解：有 shequ 身份的人，主头像/昵称绝不允许被 pickcat 资料占用；
                 社区图另有权威字段 u.sqAvatar（由插件/官方接口写入）。 */
        const _hasSq = !!_ccLegacyOf(ccUid);
        if (!_hasSq) {
            if (nick && (!u.nickname || String(u.nickname).indexOf('用户') === 0)) u.nickname = nick;
            if (avatar && !u.avatar) u.avatar = avatar;
            if (!u.level && _ccPcLevel(pcProfile.level)) u.level = _ccPcLevel(pcProfile.level);
        } else if (u.avatar && String(u.avatar).indexOf('pickcat.dao3.fun') === 0) {
            u.avatar = '';   // 清掉历史污染，等插件/官方接口回填社区头像
        }
        const _pcLv = _ccPcLevel(pcProfile.level);
        u.pc = { uuid: String(pcProfile.uuid || ''), nickname: nick, avatar: avatar, level: _pcLv, at: Date.now() };
        /* ★ 2026-11-02：pickcat 的个性签名（bio）单独存 —— 「从 PICKCAT 获取」要用它。
           以前只存在 identities 的 profile 里，编辑页读不到 → 官网自动获取 pickcat 个性签名失败。 */
        if (pcProfile.bio) u.pc.bio = String(pcProfile.bio).slice(0, 60);
        if (pcProfile.background) u.pc.background = String(pcProfile.background).slice(0, 500);
        _writeUsersDeferred(users);
    } catch (e) { console.log('[CC] syncUserEntry 失败: ' + e.message); }
}
// ===== cc 账号合并：旧号并入新号（复用 _ccLegacyUpgradeIfNeeded，合并端点保留兼容） =====
// 双凭证安全：必须同时持有 ①目标 shequ 会话 ②该 pickcat 的有效 cookie；且客户端 confirm===true（用户在插件里点过确认）。
function _ccMergeAccounts(fromUid, toUid) {
    const fromS = String(fromUid), toS = String(toUid);
    if (fromS === toS) return { ok: true, changed: 0 };
    let changed = 0;
    try { // 1) 身份归属
        const list = _ccReadIdentities();
        list.forEach(x => { if (String(x.ccUid) === fromS) { x.ccUid = toS; changed++; } });
        _ccWriteIdentities(list);
    } catch (e) {}
    try { // 2) users.json：删 pickcat-only 条目（资料已并入目标的 u.pc）
        const users = _readUsersCached();
        const idx = users.findIndex(x => String(x.id) === fromS);
        if (idx >= 0) { users.splice(idx, 1); changed++; }
        _writeUsersDeferred(users);
    } catch (e) {}
    _CC_MERGE_FILES.forEach(name => { // 3) 业务数据逐文件 re-key
        try {
            const fp = path.join(DATA_DIR, name + '.json');
            if (!fs.existsSync(fp)) return;
            const raw = JSON.parse(fs.readFileSync(fp, 'utf-8'));
            const next = _ccRewalkMergeIds(raw, fromS, toS);
            if (JSON.stringify(next) !== JSON.stringify(raw)) {
                fs.writeFileSync(fp, JSON.stringify(next, null, 2), 'utf-8');
                if (name === 'messages') _usersCache = null;
                changed++;
                console.log('[CC][merge] re-key ' + name);
            }
        } catch (e) { console.log('[CC][merge] ' + name + ' 失败: ' + e.message); }
    });
    try { const ws = clients.get(fromS); if (ws) { clients.delete(fromS); try { ws.close(4001, 'cc merged'); } catch(e) {} } } catch(e) {} // 4) 踢掉旧连接（客户端会以新身份重连）
    console.log('[CC][merge] ' + fromS + ' → ' + toS + ' 改动文件/记录数=' + changed);
    return { ok: true, changed };
}
// pickcat 会话验证：服务器侧带 cookie 值直调官方 API（服务器对服务器，无 SameSite 概念）
// ★ 同时拉 official-account（编程猫绑定）：sourceUserId 用于关联核验——
//   pickcat 号绑定了编程猫 uid X ⇒ 该 pickcat 身份应挂到 sq:X 对应的 ccUid（同一人合并，防号段分裂）
/* ★★★★★ dev355【恢复·权威】pickcat 身份校验 —— 服务端直连 pickcat 官方接口。
   【为什么必须在服务端校验】客户端本地验证 = 客户端可以撒谎（伪造 uuid 冒充他人），
   权威必须在校验方：只有 pickcat 官方接口返回的身份才算数。

   【怎么避免踢登录】pickcat 作废 session 的条件是「同一 session 被不同 IP 使用」。
   本函数是唯一会直连 pickcat 的地方，调用方（assert/pickcat）已加：
     ① 同一 cookie 30 分钟复用验证结果（sha1 指纹，value 不含 cookie 原文）
     ② 客户端持有 pAssert（12h 令牌）期间不再调用本函数
   ⇒ 实际直连频率极低（首次绑定 + 令牌续期），不会触发风控。 */
async function _ccVerifyPickcatCookie(cookie) {
    /* ★★★★★ dev358【永久禁用 · 唯一正确做法】
       pickcat 官方对用户的明确判定：「因为违规使用，您的登录状态已经被撤销」。
       「违规使用」= 同一 session 从服务器 IP 被读取（异地使用）。
       结论：**服务端绝对不能再拿用户 cookie 去请求 pickcat**，一次都不行。
       反复验证只会让账号被反复撤销登录，用户永远恢复不了。
       验证改由【pickcat 页面内同源 fetch】（同浏览器、同 IP、同 cookie = 正常使用，
       不会被判定违规），服务端只负责签发 codechat_token 与身份绑定校验。
       本函数保留签名以兼容旧调用点，永久返回 null（不再有任何网络请求）。 */
    try {
        if (!_ccPcVerifyWarned) {
            _ccPcVerifyWarned = true;
            console.log('[CC] pickcat 服务端验证已永久禁用（避免"违规使用"撤销登录）→ 改用客户端同源断言');
        }
    } catch (e) {}
    return null;
}
let _ccPcVerifyWarned = false;
/* 旧实现（保留备查，永不调用）：服务端带 cookie 直连 pickcat /api/v1/session */
async function _ccVerifyPickcatCookieLEGACY(cookie) {
    const _ua = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/152.0.0.0 Safari/537.36';
    try {
        /* ★★★★★ dev357【第一优先：永久记录】同一个 cookie 以前验证成功过 →
           直接返回当时的结果，【一次都不接触 pickcat】。
           这样：后端依然是唯一验证方（安全不变），但每个用户一生只在"第一次登录 pickcat"
           时被服务端验证一次，之后永远 0 次接触 ⇒ 不可能再触发 pickcat 的异地风控。 */
        const _fp0 = _ccPcAssertKey(cookie);
        const _perm = _ccPcCookieMapGet(_fp0);
        if (_perm) return _perm;
        /* ★ dev356【硬熔断】所有直连 pickcat 的路径都必须经过这里。
           根因：pickcat 判定「同一 session 被不同 IP 使用」⇒ 作废用户 session ⇒ 用户被踢登录。
           服务端每直连一次就多一次作废风险 ⇒ 这里限制 60 秒最多 _CC_PC_LIVE_MAX 次，
           超了直接返回 null（调用方会缓存失败，不再重试）。 */
        if (!_ccPcLiveGuard()) {
            console.warn('[CC][guard] _ccVerifyPickcatCookie 熔断 → 跳过直连 pickcat');
            return null;
        }
        const rr = await fetch('https://pickcat.dao3.fun/api/v1/session', {
            headers: { 'Cookie': cookie, 'User-Agent': _ua, 'Accept': 'application/json' }
        });
        if (rr.status !== 200) return null;
        const d = await rr.json();
        if (!d || !d.user || !d.user.id) return null;
        let sourceUserId = null;
        try {
            const r2 = await fetch('https://pickcat.dao3.fun/api/v1/official-account', {
                headers: { 'Cookie': cookie, 'User-Agent': _ua, 'Accept': 'application/json' }
            });
            if (r2.status === 200) {
                const d2 = await r2.json();
                if (d2 && d2.sourceUserId) sourceUserId = String(d2.sourceUserId);
            }
        } catch (e) {}
        const _pcOut = {
            uuid: String(d.user.id),
            username: String(d.user.username || ''),
            avatar: d.user.avatar && d.user.avatar.url ? ('https://pickcat.dao3.fun' + d.user.avatar.url) : '',
            level: (d.user.level && Number.isFinite(d.user.level.current)) ? d.user.level.current : 0,
            sourceUserId,
            silence: d.silence || null
        };
        /* ★ dev357：验证成功 → 永久落盘（以后这个 cookie 永不再验证、永不接触 pickcat） */
        try { if (_fp0) _ccPcCookieMapPut(_fp0, _pcOut); } catch (e) {}
        return _pcOut;
    } catch (e) { return null; }
}

// ===== cc 断言令牌（pickcat 身份的"随身凭证"）=====
// 单条 WS 只能带一套 cookie（浏览器约束），但双绑定用户需要同时证明两个身份。
// 方案：assert/pickcat 成功时签发 12h 短期 HMAC 令牌（ccP:<ccUid>.<pid>.<exp>.<sig>），
// 插件把它存本地，WS 的 user_online 与每条消息都随身携带 → 服务端验签后认为该连接"持有 pickcat 身份"。
// 泄露影响面：12h 内可冒充该 pickcat 身份挂到别人的 ccUid 上（不暴露任何凭据，可随时刷新）。
const CC_PASSERT_TTL = 12 * 3600 * 1000;
function _ccSignPAssert(ccUid, pid) {
    const exp = Date.now() + CC_PASSERT_TTL;
    const payload = ccUid + '.' + pid + '.' + exp;
    const sig = crypto.createHmac('sha256', _authSecret()).update('ccP.' + payload).digest('base64url');
    return payload + '.' + sig;
}
function _ccVerifyPAssert(tok) {
    try {
        if (!tok || typeof tok !== 'string' || tok.length > 400) return null;
        const p = tok.split('.');
        if (p.length !== 4) return null;
        const ccUid = p[0], pid = p[1], exp = parseInt(p[2], 10);
        if (!ccUid || !pid || !exp || Date.now() > exp) return null;
        const want = crypto.createHmac('sha256', _authSecret()).update('ccP.' + ccUid + '.' + pid + '.' + exp).digest('base64url');
        const a = Buffer.from(p[3]), b = Buffer.from(want);
        if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) return null;
        // 绑定关系仍需成立（防解绑后旧令牌继续可用）
        const rec = _ccFindPickcat(pid);
        if (!rec || String(rec.ccUid) !== String(ccUid)) return null;
        return { ccUid: String(ccUid), pid: String(pid) };
    } catch (e) { return null; }
}

// GET /api/cc/avatar-proxy?url=<pickcat 头像路径> —— pickcat 头像代理
// 根因：pickcat 头像响应带 CORP: same-origin，浏览器禁止跨站 <img> 嵌入 → shequ/官网/K4 全破图。
// 服务器拉流转发（自身域名下发，无 CORP 限制）。仅允许 /api/v1/ 路径白名单，防 SSRF。
/* ★ 2026-11-04：把 pickcat 资源 URL（头像/背景文件）统一转成本站代理路径。
   接受完整 https://pickcat.dao3.fun/... 或裸 /api/v1/... 两种形态。 */
function _ccPickcatAssetProxy(u) {
    const s = String(u || '');
    if (!s) return '';
    if (s.indexOf('/api/cc/avatar-proxy') >= 0) return s;         // 已是代理路径
    let rel = '';
    if (s.indexOf('https://pickcat.dao3.fun') === 0) rel = s.slice('https://pickcat.dao3.fun'.length);
    else if (s.indexOf('pickcat.dao3.fun') === 0) rel = s.slice('pickcat.dao3.fun'.length);
    else if (s.indexOf('/api/v1/') === 0) rel = s;
    if (rel.indexOf('/api/v1/') !== 0) return s;                   // 非 pickcat 资源原样返回
    return '/api/cc/avatar-proxy?url=' + encodeURIComponent(rel);
}
/* ★★★ 2026-11-09 关注状态查询（本站代理，绕过阿里云 WAF 对浏览器/SW 直连的拦截）。
   访问者把自己的编程猫 cookie 交给本站（扩展侧取，HTTPS + 身份校验），
   本站带 cookie 直连 honor → 返回真实 attention_status（我是否关注了 TA）。 */
app.post('/api/cc/follow-status', async (req, res) => {
    try {
        var _tuid = String((req.body && req.body.targetUid) || '').replace(/[^0-9]/g, '').slice(0, 20);
        var _ck = String((req.body && req.body.cookie) || '').slice(0, 8000);
        if (!_tuid) return res.status(400).json({ success: false, msg: '缺 targetUid' });
        if (!rateLimit('ccfs-' + (req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x').split(',')[0].trim(), 60, 60000)) {
            return res.status(429).json({ success: false, msg: 'too fast' });
        }
        if (!_ck) return res.json({ success: true, attention: null, reason: 'no-cookie' });
        var ctl = new AbortController();
        var tid = setTimeout(function () { ctl.abort(); }, 6000);
        var r = await fetch('https://api.codemao.cn/creation-tools/v1/user/center/honor?user_id=' + _tuid, {
            headers: { 'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36', 'Referer': 'https://shequ.codemao.cn/', 'Accept': 'application/json', 'Cookie': _ck },
            signal: ctl.signal
        });
        clearTimeout(tid);
        var txt = await r.text();
        var j = null;
        try { j = JSON.parse(txt); } catch (e) { return res.json({ success: false, msg: 'waf-or-parse', attention: null }); }
        var d = (j && j.data) ? j.data : j;
        if (!d || d.error_code) return res.json({ success: false, msg: 'api-err', attention: null });
        res.json({ success: true, attention: !!d.attention_status });
    } catch (e) {
        res.json({ success: false, msg: String(e && e.message || e), attention: null });
    }
});

/* ★ 2026-11-08：失效头像负缓存 + 默认头像（避免上游 404 透传刷屏） */
var _ccAvDead = new Map();
var _ccAvDefaultSvg = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64"><rect width="64" height="64" rx="32" fill="#2a3140"/><circle cx="32" cy="25" r="10" fill="#4a5568"/><path d="M14 54c2-12 10-17 18-17s16 5 18 17z" fill="#4a5568"/></svg>');
function _ccAvDefault(res) {
    res.set('Content-Type', 'image/svg+xml');
    res.set('Cache-Control', 'public, max-age=3600');
    res.set('Cross-Origin-Resource-Policy', 'cross-origin');
    res.status(200).send(_ccAvDefaultSvg);
}
app.get('/api/cc/avatar-proxy', async (req, res) => {
    try {
        const u = String(req.query.url || '');
        if (!u.startsWith('/api/v1/') || u.includes('..') || /[\r\n\\"'<>\s]/.test(u)) {
            return res.status(400).json({ success: false, msg: 'bad url' });
        }
        if (!rateLimit('ccav-' + (req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x').split(',')[0].trim(), 120, 60000)) {
            return res.status(429).json({ success: false, msg: 'too fast' });
        }
        /* ★★★ 2026-11-08 修 404 刷屏：用户换头像后旧 URL 在上游已失效，
           历史消息里每条都引用它 → 每个 <img> 都打上游一次 → 控制台一片 404 + 破图。
           现在：失效记入负面缓存（10 分钟内不再打上游），统一返回默认头像 200。 */
        if (_ccAvDead.has(u)) return _ccAvDefault(res);
        let rr = null;
        try {
            rr = await fetch('https://pickcat.dao3.fun' + u, {
                headers: { 'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 CodeChatProxy/1.0', 'Accept': 'image/*' }
            });
        } catch (e) { return _ccAvDefault(res); }
        if (!rr.ok) {
            _ccAvDead.set(u, Date.now());
            if (_ccAvDead.size > 4000) { const cut = Date.now() - 600000; for (const [k, t] of _ccAvDead) { if (t < cut) _ccAvDead.delete(k); } }
            return _ccAvDefault(res);
        }
        const buf = Buffer.from(await rr.arrayBuffer());
        res.set('Content-Type', rr.headers.get('content-type') || 'image/webp');
        res.set('Cache-Control', 'public, max-age=86400');
        res.set('Cross-Origin-Resource-Policy', 'cross-origin');
        res.send(buf);
    } catch (e) { res.status(502).end(); }
});

// GET /api/cc/me —— 我是谁（cc 视角）：ccUid + 名下身份（showLink 固定 true：2026-11-01 用户决定默认公开）
/* ═══════════════════════════════════════════════════════════════
   ★★★ 2026-11-29【PR 质疑第 4 条：用户如何撤回授权 / 确认数据已清除】
   之前用户只能「卸载扩展」或「退出登录」，两者都不会通知服务器删除任何东西。
   现在提供两个自助接口（都只接受本人的有效 codechat_token）：

     GET  /api/cc/my/data    导出服务器上关于你的全部记录
     POST /api/cc/my/delete  删除身份映射与关联个人数据，返回逐项清单

   说明：
     · 服务器从不保存编程猫/PICKCAT 的 cookie —— 只作为局部变量在单次请求内存中转，用完即弃
     · 服务器保存的是「身份映射」：编程猫 uid ↔ CodeChat ccUid，以及昵称头像等公开资料
     · 论坛帖子、消息、作品等属于业务数据，本接口只清理身份映射与个人资料
   ═══════════════════════════════════════════════════════════════ */
app.get('/api/cc/my/data', (req, res) => {
    try {
        const ccUid = _reqUid(req);
        if (!ccUid) return res.status(401).json({ success: false, msg: '未登录' });
        const uidMap = _ccReadUidMap() || {};
        const reverse = [];
        for (const k of Object.keys(uidMap)) {
            if (k.endsWith('.__done')) continue;
            if (String(uidMap[k]) === String(ccUid)) reverse.push({ providerKey: k, ccUid: String(uidMap[k]) });
        }
        const idents = (_ccReadIdentities() || []).filter(x => String(x.ccUid) === String(ccUid));
        const out = {
            success: true,
            ccUid: String(ccUid),
            generatedAt: new Date().toISOString(),
            note: '服务器不保存你的编程猫/PICKCAT 登录凭证（cookie）。以下为身份映射与公开资料。',
            identities: idents,
            uidMappings: reverse,
            hasCookies: false
        };
        try {
            const users = JSON.parse(fs.readFileSync(path.join(DATA_DIR, 'users.json'), 'utf8'));
            const u = (Array.isArray(users) ? users : []).find(x => String(x.userId) === String(ccUid));
            out.profile = u || null;
        } catch (e) { out.profile = null; }
        res.json(out);
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});

app.post('/api/cc/my/delete', (req, res) => {
    try {
        const ccUid = _reqUid(req);
        if (!ccUid) return res.status(401).json({ success: false, msg: '未登录' });
        /* 二次确认：必须显式传 confirm: 'DELETE'，防误触 */
        if (!req.body || String(req.body.confirm) !== 'DELETE') {
            return res.status(400).json({ success: false, msg: '需要二次确认：请传 {"confirm":"DELETE"}' });
        }
        const done = [];
        const failed = [];

        /* ① 身份映射 cc_identity */
        try {
            const list = _ccReadIdentities() || [];
            const kept = list.filter(x => String(x.ccUid) !== String(ccUid));
            const n = list.length - kept.length;
            if (n) { _ccWriteIdentities(kept); done.push('已删除身份记录 ' + n + ' 条'); }
        } catch (e) { failed.push('cc_identities: ' + e.message); }

        /* ② uid 映射（编程猫 uid → ccUid） */
        try {
            const m = _ccReadUidMap() || {};
            let n = 0;
            for (const k of Object.keys(m)) {
                if (k.endsWith('.__done')) continue;
                if (String(m[k]) === String(ccUid)) { delete m[k]; n++; }
            }
            if (n) { _ccWriteUidMap(m); done.push('已删除 uid 映射 ' + n + ' 条'); }
        } catch (e) { failed.push('cc_uid_map: ' + e.message); }

        /* ③ 退登标记 */
        try {
            if (typeof _ccSqLoggedOutAccts !== 'undefined' && _ccSqLoggedOutAccts.has) {
                _ccSqLoggedOutAccts.delete(String(ccUid));
            }
        } catch (e) {}

        /* ④ 用户资料 */
        try {
            const fp = path.join(DATA_DIR, 'users.json');
            const users = JSON.parse(fs.readFileSync(fp, 'utf8'));
            if (Array.isArray(users)) {
                const kept = users.filter(x => String(x.userId) !== String(ccUid));
                const n = users.length - kept.length;
                if (n) { fs.writeFileSync(fp, JSON.stringify(kept, null, 2), 'utf8'); done.push('已删除用户资料 ' + n + ' 条'); }
            }
        } catch (e) { failed.push('users.json: ' + e.message); }

        /* ⑤ 用户内容（可选）：传 purgeContent:true 才清理，默认保留
              —— 论坛帖子/消息属于社区共享内容，一键清空会破坏他人对话上下文，
                 所以做成显式选项，并在响应里如实列出清了什么。 */
        if (req.body && req.body.purgeContent === true) {
            const contentFiles = [
                { f: 'messages.json',   key: ['from', 'senderId', 'userId'] },
                { f: 'forum_comments.json', key: ['authorId', 'uid', 'userId'] },
                { f: 'reviews.json',    key: ['authorId', 'uid', 'userId'] },
                { f: 'work_reviews.json', key: ['authorId', 'uid', 'userId'] },
                { f: 'share_joins.json', key: ['authorId', 'uid', 'userId', 'joinerId'] },
                { f: 'storage_requests.json', key: ['uid', 'userId'] }
            ];
            for (const c of contentFiles) {
                try {
                    const fp2 = path.join(DATA_DIR, c.f);
                    if (!fs.existsSync(fp2)) continue;
                    const arr = JSON.parse(fs.readFileSync(fp2, 'utf8'));
                    if (!Array.isArray(arr)) continue;
                    const kept = arr.filter(function (x) {
                        return !c.key.some(function (k) { return String((x && x[k]) || '') === String(ccUid); });
                    });
                    const n = arr.length - kept.length;
                    if (n) { fs.writeFileSync(fp2, JSON.stringify(kept, null, 2), 'utf8'); done.push('已删除 ' + c.f + ' 中 ' + n + ' 条'); }
                } catch (e) { failed.push(c.f + ': ' + e.message); }
            }
        } else {
            done.push('用户内容（帖子/消息/评论）未清理 —— 如需一并删除请传 purgeContent:true');
        }

        /* ⑥ 撤销当前会话 */
        try {
            res.append('Set-Cookie', 'codechat_token=; Path=/; Secure; SameSite=None; Max-Age=0; HttpOnly');
            res.append('Set-Cookie', 'codechat_uid=; Path=/; Secure; SameSite=None; Max-Age=0');
        } catch (e) {}

        console.log('[CC][data] 用户 ' + ccUid + ' 请求删除数据 → 完成 ' + done.length + ' 项，失败 ' + failed.length + ' 项');
        res.json({
            success: true,
            ccUid: String(ccUid),
            deleted: done,
            failed,
            note: '登录凭证（编程猫/PICKCAT cookie）从未保存在服务器，无需删除。' +
                  (req.body && req.body.purgeContent === true ? ' 已按要求清理内容。' : ' 内容未清理（可传 purgeContent:true）。')
        });
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});

app.get('/api/cc/me', (req, res) => {
    const uid = _reqUid(req);
    if (!uid) return res.status(401).json({ success: false, msg: '未登录' });
    const pcs = _ccIdentitiesOf(uid);
    // shequ 身份：查 uid 映射（新号段下，sq:<编程猫uid> → ccUid 的反向查找）
    let sqUid = null;
    if (_ccIsNewUid(String(uid))) {
        const map = _ccReadUidMap();
        for (const k of Object.keys(map)) {
            if (k.indexOf('sq:') === 0 && String(map[k]) === String(uid)) { sqUid = k.slice(3); break; }
        }
    }
    // ★ 2026-11-02：把两侧的头像/昵称一起回给插件。
    //   以前 shequ 只回 uid → 插件在 pickcat 页只能拿到 pickcat 头像，
    //   结果「大头像 / 小头像」画成同一张图（用户反馈的重复头像）。
    let _uRec = null;
    try { _uRec = _readUsersCached().find(function (x) { return _ccUidEq(x.id, uid); }) || null; } catch (e) {}
    const _sqAv = (_uRec && _uRec.avatar) || '';
    const _sqNick = (_uRec && _uRec.nickname) || '';
    const _pcProf = (pcs.length && pcs[0].profile) || null;
    const _pcAv = (_pcProf && _pcProf.avatar) || (_uRec && _uRec.pc && _uRec.pc.avatar) || '';
    const _pcNick = (_pcProf && _pcProf.username) || (_uRec && _uRec.pc && _uRec.pc.nickname) || '';
    /* ★ 2026-11-05 用户要求「退出编程猫社区后不要再显示我的双重身份」：
       providers 反映【当前可用身份】——shequ 已被插件判定登出时不再返回 shequ，
       前端（插件面板 + 官网）自然退回单身份展示。绑定关系本身不动。 */
    const _sqLive = _ccSqAvailable(String(uid));
    /* ★ 2026-11-05：pickcat 侧同样只看【当前登录态】。
       绑定关系永远在 boundProviders 里（ccUid 就是两个 id 的结合，不会因退登消失），
       但 providers / caps / 前端「已关联 PICKCAT」文案必须跟随实时状态。 */
    const _pcLive = _ccLinkEnabled(String(uid)) && _ccPcAvailable(String(uid));
    res.json({
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，不再依赖推送的过期缓存） */
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，
           不再依赖推送的过期缓存）。 */
        loginState: (function () {
            var _c = _ccCapsOf(String(uid), null);
            return _c.loginState || 'none';
        })(),
        canChat: (function () {
            var _c = _ccCapsOf(String(uid), null);
            return _c.canChat !== false;
        })(),
        ccUid: String(uid),
        shortId: String(uid),
        providers: {
            /* ★★★ 2026-11-08（用户要求：顶部 100% 显示双身份）：
               providers 是【身份信息】，不再被 presence 门控——
               否则 presence 一变化，身份卡片就变成「CodeChat 用户 / 当前无在线身份」、PICKCAT 行消失。
               presence 只影响 caps.loginState / caps.canChat（能不能发），不影响身份显示。 */
            shequ: sqUid ? { uid: String(sqUid), nickname: _sqNick, avatar: _sqAv, level: (_uRec && _uRec.level) || 0 } : null,
            pickcat: pcs.length ? {
                uuid: pcs[0].pid,
                nickname: _pcNick,
                avatar: _pcAv,
                level: _ccPcLevel((_pcProf && _pcProf.level) || (_uRec && _uRec.pc && _uRec.pc.level) || 0),
                profile: _pcProf
            } : null
        },
        boundProviders: { shequ: !!sqUid, pickcat: pcs.length > 0 },
        /* ★ 2026-11-05：开关状态回给前端（身份卡上的「是否关联」开关显示它） */
        linkEnabled: _ccLinkEnabled(String(uid)),
        linkAvailable: !!(sqUid && pcs.length),
        sqLoginState: _ccSqPresence(String(uid)),
        pcLoginState: _ccPcPresence(String(uid)),
        caps: _ccCapsOf(String(uid), null),
        showLink: true
    });});

/* ★ 2026-11-02 用户要求（重新定义双身份）：
   「在官网登录不需要再选择身份了。只有点击登录，自动使用身份。」
   ⇒ 一个端点同时处理两个凭证：有 pickcat cookie 就断言 pickcat；有编程猫 cookie 就登记编程猫身份；
     服务器把两侧合并到**同一个 ccUid**（同一人合体），返回该 ccUid 与已绑定的身份清单。 */
app.post('/api/cc/assert/auto', async (req, res) => {
    try {
        const body = req.body || {};
        /* ★★★★★ dev354【安全】服务端【绝不接收、绝不持有任何用户 cookie】
           两侧身份（编程猫 / PICKCAT）一律由客户端在对应站点内【本地直连】取得，
           只把【身份数据】(id/uid/nickname/avatar/level) 上报给服务端登记。
           理由：
             ① 隐私 —— 用户 cookie 不该出现在任何第三方服务器上（哪怕是自己的服务器）
             ② 安全 —— 服务端 IP 直连编程猫/pickcat 会触发对方风控（异地登录），
                导致用户被强制登出（dev352 已实测）
             ③ 泄露风险 —— 服务器一旦持有 cookie，日志/备份/第三方库都可能泄露
           旧客户端（直传 cookie）返回 410，提示升级。 */
        /* ★★★★★ dev355【兼容旧版】双模式：
           · 旧客户端（2.7.1 及以前）→ 传 cookie ⇒ 服务端直连官方接口验证（权威）
           · 新客户端（dev355+）→ 也传 cookie，但持有 pAssert 令牌期间【根本不发这个请求】
           两边行为一致，服务端始终是权威校验方。
           ★ 绝不能对旧客户端返回 410/拒绝 —— 那会直接打断老用户的登录（dev352 的教训）。 */
        const _pcIdentityGiven = !!(body.pcIdentity && body.pcIdentity.uuid);
        const _sqIdentityGiven = !!(body.sqIdentity && body.sqIdentity.uid);
        const _pcCookie = String(body.pickcatCookie || '');
        const _sqCookie = String(body.codemaoCookie || '');
        if (!_pcIdentityGiven && !_sqIdentityGiven && !_pcCookie && !_sqCookie) {
            return res.status(400).json({ success: false, msg: '缺少登录凭证' });
        }
        const _ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x').split(',')[0].trim();
        if (!rateLimit('ccauto-' + _ip, 60, 600000)) return res.status(429).json({ success: false, code: 'rate_limited', msg: '请求过于频繁，请稍后再试' });

        let ccUid = '';
        const providers = { shequ: null, pickcat: null };
        let identity = null, pAssert = '';
        /* ★★★ 2026-11-07 CC 账号稳定性：记录哪些身份在本次请求前**已在册**。
           ccUid 只能从已在册的身份继承；新建的只能被绑定，不得覆盖既有账号。 */
        let _pcHad = false, _sqHad = false, _pcCc = '', _sqCc = '', _pcUuidSeen = '', _sqUidSeen = '';

        // ── ① PICKCAT 侧 ──
        /* ★★★★★ dev355【权威 + 兼容旧版】
           · 旧客户端：传 cookie → 服务端直连 pickcat 官方接口验证（权威，不可伪造）
           · 同 cookie 30 分钟复用验证结果 ⇒ 直连频率极低，不触发 pickcat「异地登录」风控
           · 新客户端同样传 cookie（权威一致），只是持有 pAssert 令牌时根本不发这个请求 */
        const _pcSelf = (body.pcIdentity && body.pcIdentity.uuid) ? (body.pcIdentity || {}) : null;
        /* ★★★ 2026-11-29【安全·严重漏洞修复】
           pickcat 的 uuid 可从 URL 得到，不是秘密。旧代码对已在册的 uuid 直接采信
           → 任何人 POST {"pcIdentity":{"uuid":"别人的uuid"}} 就能顶替该账号。
           已在册的 uuid 现在必须证明「你是主人」，三选一：
             ① 与该 ccUid 匹配的有效 codechat_token
             ② 正确的 bindSecret（扩展本地保存）
             ③ 有效的 pAssert（服务端此前签发的 12h 短票据）
           三者都拿不出来 → 拒绝。 */
        if (_pcSelf) {
            try {
                const _uuidSec = String(_pcSelf.uuid);
                const _recSec = _ccFindPickcat(_uuidSec);
                if (_recSec) {
                    const _sessSec2 = _verifySession(_readAuthToken(req));
                    const _tokCcSec2 = _sessSec2 ? String(_sessSec2.uid) : '';
                    const _isOwnerSec = !!(_tokCcSec2 && String(_recSec.ccUid) === _tokCcSec2);
                    const _givenSec = String(body.bindSecret || '');
                    const _wantSec = String(_recSec.bindSecret || '');
                    const _secretOk = !!(_wantSec && _givenSec === _wantSec);
                    let _pAok = false;
                    if (!_isOwnerSec && !_secretOk && body.pAssert) {
                        try {
                            const _pA = _ccVerifyPAssert(String(body.pAssert));
                            _pAok = !!(_pA && String(_pA.pid) === _uuidSec && String(_pA.ccUid) === String(_recSec.ccUid));
                        } catch (eP) { _pAok = false; }
                    }
                    if (!_isOwnerSec && !_secretOk && !_pAok) {
                        console.log('[CC][auto][SEC] 拒绝未验证的 pcIdentity uuid=' + _uuidSec +
                                    ' 已绑定ccUid=' + _recSec.ccUid + ' tokenCc=' + (_tokCcSec2 || '-'));
                        return res.status(403).json({
                            success: false, code: 'binding_protected',
                            msg: '该 PICKCAT 身份已绑定，但本次请求无法证明你是本人。请先用编程猫账号登录，或重新完成一次 PICKCAT 验证。'
                        });
                    }
                }
            } catch (eSEC) { console.log('[CC][auto][SEC] pickcat 防护异常: ' + eSEC.message); }
        }
        if (_pcSelf || _pcCookie) {
            try {
                let pc = null;
                if (_pcSelf) {
                    pc = {
                        uuid: String(_pcSelf.uuid),
                        username: String(_pcSelf.username || ''),
                        avatar: (_pcSelf.avatar || '').indexOf('http') === 0 ? String(_pcSelf.avatar)
                                 : (_pcSelf.avatar ? ('https://pickcat.dao3.fun' + _pcSelf.avatar) : ''),
                        level: Number(_pcSelf.level) || 0,
                        sourceUserId: _pcSelf.sourceUserId ? String(_pcSelf.sourceUserId) : null,
                        silence: null
                    };
                } else {
                    const _ckk = _ccPcAssertKey(_pcCookie);
                    const _hitk = _ckk ? _ccPcAssertCache.get(_ckk) : null;
                    if (_hitk && (Date.now() - _hitk.at) < _CC_PC_ASSERT_TTL) {
                        pc = _hitk.pc;
                    } else {
                        pc = await _ccVerifyPickcatCookie(_pcCookie);
                        if (pc && _ckk) {
                            _ccPcAssertCache.set(_ckk, { pc: pc, at: Date.now() });
                            if (_ccPcAssertCache.size > 2000) {
                                const cut2 = Date.now() - _CC_PC_ASSERT_TTL;
                                for (const [k2, v2] of _ccPcAssertCache) { if (v2.at < cut2) _ccPcAssertCache.delete(k2); }
                            }
                        }
                    }
                }
                if (pc) {
                };
                if (pc) {
                    _pcUuidSeen = String(pc.uuid);
                    _pcHad = !!(_ccReadUidMap()['pc:' + pc.uuid]);
                    let _cc = _ccGetOrCreate('pc:' + pc.uuid);
                    _pcCc = String(_cc);
                    // pickcat 绑定的编程猫 uid（sourceUserId）→ 若该 shequ uid 已有 ccUid，直接合体
                    if (pc.sourceUserId) {
                        const _sqUid = _ccReadUidMap()['sq:' + pc.sourceUserId];
                        if (_sqUid && _ccIsNewUid(_sqUid) && String(_sqUid) !== String(_cc)) {
                            _ccLegacyUpgradeIfNeeded(_cc, _sqUid);
                            _ccReadUidMap()['pc:' + pc.uuid] = _sqUid; _ccWriteUidMap(_ccReadUidMap());
                            _cc = String(_sqUid);
                        }
                    }
                    /* ★ 不再直接定下 ccUid，等两侧都验完再选“已在册”的那个 */
                    const _list = _ccReadIdentities();
                    let rec = _list.find(x => x.provider === 'pickcat' && String(x.pid) === pc.uuid);
                    const _prof = { username: pc.username, avatar: pc.avatar, level: _ccPcLevel(pc.level), bio: pc.bio || '', at: Date.now() };
                    if (rec) { rec.profile = _prof; } else { _list.push({ provider: 'pickcat', pid: pc.uuid, ccUid: ccUid, showLink: true, at: Date.now(), profile: _prof }); }
                    _ccWriteIdentities(_list);
                    _ccSyncUserEntry(ccUid, { uuid: pc.uuid, username: pc.username, avatar: pc.avatar, level: _ccPcLevel(pc.level), bio: pc.bio || '' });
                    identity = { provider: 'pickcat', uuid: pc.uuid, username: pc.username, avatar: pc.avatar, level: _ccPcLevel(pc.level), bio: pc.bio || '' };
                    providers.pickcat = { uuid: pc.uuid, nickname: pc.username, avatar: pc.avatar, level: _ccPcLevel(pc.level) };
                }
            } catch (e) { console.log('[CC][auto] pickcat 断言失败: ' + e.message); }
        }

        // ── ② 编程猫侧 ──
        /* ★ dev355【兼容旧版】旧客户端传 cookie → 服务端直连编程猫验证（权威）；
           新客户端也可传 identity（浏览器本地直连的结果）。两者都支持。 */
        if (_sqIdentityGiven || _sqCookie) {
            try {
                let _sqUid = '';
                let _sqNick = '', _sqAv = '', _sqLv = 0;
                if (_sqIdentityGiven) {
                    const _sqd = body.sqIdentity || {};
                    _sqUid = String(_sqd.uid || _sqd.id || '');
                    /* ★★★ 2026-11-29【安全·严重漏洞修复】
                       sqIdentity 是客户端自报的纯数据，不含任何凭证。
                       旧代码直接采信 → 任何人 POST {"sqIdentity":{"uid":"别人的uid"}}
                       就能拿到该用户的 codechat_token（已实测：200 + 有效 Cookie + canPost）。
                       现在要求二者之一：
                         ① 已持有与该 uid 的 ccUid 匹配的有效票据（日常路径，不发 cookie）
                         ② 携带编程猫 cookie，且服务端向官方接口验证出的 id 与声明的 uid 一致
                       —— 首次登录走 ②（cookie 只在这一次请求的内存里用），之后走 ①。 */
                    if (_sqUid) {
                        const _sessSec = _verifySession(_readAuthToken(req));
                        const _tokCcSec = _sessSec ? String(_sessSec.uid) : '';
                        const _claimCcSec = String(_ccReadUidMap()['sq:' + _sqUid] || '');
                        const _okByToken = !!(_tokCcSec && _claimCcSec && _tokCcSec === _claimCcSec);
                        let _okByCookie = false;
                        if (!_okByToken && _sqCookie) {
                            try {
                                const _vSec = await _ccVerifyCodemaoCookie(_sqCookie);
                                _okByCookie = !!(_vSec && String(_vSec.id) === _sqUid);
                            } catch (eSec) { _okByCookie = false; }
                        }
                        if (!_okByToken && !_okByCookie) {
                            console.log('[CC][auto][SEC] 拒绝未验证的 sqIdentity uid=' + _sqUid +
                                        ' tokenCc=' + (_tokCcSec || '-') + ' claimCc=' + (_claimCcSec || '-') +
                                        ' hasCookie=' + (!!_sqCookie));
                            return res.status(403).json({
                                success: false, code: 'identity_unverified',
                                msg: '身份资料无法验证：请重新登录（首次登录需要一次登录态核验，之后不再需要）。'
                            });
                        }
                    }
                    _sqNick = String(_sqd.nickname || '');
                    _sqAv = String(_sqd.avatar || '');
                    _sqLv = Number(_sqd.level) || 0;
                } else {
                    const _sqd2 = await _ccVerifyCodemaoCookie(_sqCookie);
                    if (_sqd2 && _sqd2.id) {
                        _sqUid = String(_sqd2.id);
                        _sqNick = _sqd2.nickname || '';
                        _sqAv = _sqd2.avatar_url || _sqd2.avatar || '';
                        _sqLv = _sqd2.author_level || 0;
                    }
                }
                if (_sqUid) {
                    _sqUidSeen = String(_sqUid);
                    _sqHad = !!(_ccReadUidMap()['sq:' + _sqUid]);
                    _sqCc = String(_ccGetOrCreate('sq:' + _sqUid));
                    providers.shequ = { uid: _sqUid, nickname: _sqNick, avatar: _sqAv, level: _sqLv };
                }
            } catch (e) { console.log('[CC][auto] 编程猫校验失败: ' + e.message); }
        }

        /* ══ 选号：ccUid 必须稳定 ══════════════════════════
           优先编程猫（人类账号）；次选已在册的 pickcat；都是新建才用新号。
           新建的那一侧只被绑定，绝不反向覆盖既有账号。 */
        if (!ccUid) {
            if (_sqHad && _sqCc) ccUid = _sqCc;
            else if (_pcHad && _pcCc) ccUid = _pcCc;
            else ccUid = _sqCc || _pcCc || '';
        }
        if (!ccUid) return res.status(401).json({ success: false, msg: '没有检测到有效的编程猫或 PICKCAT 登录态' });
        /* 把两侧 provider 键都指向同一个 ccUid（双身份共用账号），
           但不把已在册的另一个 ccUid 写死抹掉——只重定向指针。 */
        try {
            const _m = _ccReadUidMap();
            let _dirty = false;
            if (_pcUuidSeen && _m['pc:' + _pcUuidSeen] !== ccUid) { _m['pc:' + _pcUuidSeen] = ccUid; _dirty = true; }
            if (_sqUidSeen && _m['sq:' + _sqUidSeen] !== ccUid) { _m['sq:' + _sqUidSeen] = ccUid; _dirty = true; }
            if (_dirty) _ccWriteUidMap(_m);
            /* ★ dev370：同步回写 cc_identities.json。
               旧代码只重定向 uidMap 指针，identities 里的 ccUid 仍是旧号
               ⇒ 两处数据源打架 ⇒ 同一个人出现两个账号（如两个「ZhangZC」）。
               现在以最终选定的 ccUid 为准，同步 identities。 */
            if (_pcUuidSeen || _sqUidSeen) {
                const _ids = _ccReadIdentities();
                let _idDirty = false;
                _ids.forEach(x => {
                    if (!x) return;
                    if (x.provider === 'pickcat' && _pcUuidSeen && String(x.pid) === String(_pcUuidSeen)
                        && String(x.ccUid) !== String(ccUid)) { x.ccUid = String(ccUid); _idDirty = true; }
                    if (x.provider === 'shequ' && _sqUidSeen && String(x.pid) === String(_sqUidSeen)
                        && String(x.ccUid) !== String(ccUid)) { x.ccUid = String(ccUid); _idDirty = true; }
                });
                if (_idDirty) { _ccWriteIdentities(_ids); console.log('[CC][auto] identities 已同步 ccUid=' + ccUid); }
            }
        } catch (e) {}
        if (_pcUuidSeen) { try { pAssert = _ccSignPAssert(ccUid, _pcUuidSeen); } catch (e) {} }

        _setSessionCookies(res, ccUid);
        console.log('[CC][auto] ccUid=' + ccUid + ' shequ=' + (providers.shequ ? providers.shequ.uid : '-') + ' pickcat=' + (providers.pickcat ? providers.pickcat.uuid : '-'));
        res.json({
            success: true, ccUid: ccUid, pAssert: pAssert, identity: identity,
            providers: providers,
            isPickcatOnly: !providers.shequ,
            caps: _ccCapsOf(ccUid, providers)
        });
    } catch (e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

/* ★★★★★ dev355【恢复·权威】编程猫 cookie 校验 —— 服务端直连编程猫官方接口。
   【为什么必须在服务端】客户端本地验证可被伪造（冒充他人 uid），权威必须在服务端。
   【怎么不踢登录】① 客户端持有 codechat_token 期间不再发这个请求（dev355）
                  ② 服务端同 cookie 30 分钟复用验证结果
   ⇒ 直连编程猫的频率极低，不触发「异地登录」风控。 */
async function _ccVerifyCodemaoCookie(cookie) {
    try {
        const ua = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/152.0.0.0 Safari/537.36';
        const h = { 'Cookie': cookie, 'User-Agent': ua, 'Accept': 'application/json, text/plain, */*', 'Referer': 'https://shequ.codemao.cn/' };
        let r = await fetch('https://api.codemao.cn/web/users/details', { headers: h, signal: AbortSignal.timeout(10000) });
        let t = ''; try { t = await r.text(); } catch (e) {}
        let d = null; try { d = JSON.parse(t); } catch (e) { d = null; }
        if (!d || !d.id) {
            r = await fetch('https://api.codemao.cn/api/user/info/detail', { headers: h, signal: AbortSignal.timeout(10000) });
            try { d = await r.json(); } catch (e) { d = null; }
        }
        if (!d || !d.id) return null;
        return d;
    } catch (e) { return null; }
}

/* ★ 2026-11-02：功能权限 —— 「如果 pickcat only，除了发帖和大家都来评，其他都不能用」。 */
/* ★ 2026-11-05 用户要求（「我退出了编程猫社区，还能发消息！？还显示我的双重身份！
   ？！还能在官网用 shequ only 功能？！」）：
   权限必须反映【当前登录状态】，不是「曾经绑定过」。
   服务端本身零 cookie（不持有编程猫 cookie），唯一可信来源是插件上报：
     · 插件每次 user_online 都带 sqAlive（它用 chrome.cookies 实时判断 shequ 登录态）
     · 收到 user_offline（编程猫侧登出）→ 立即置 false
   判读：false = 明确已登出；true = 在线；null = 从未上报或超过 24h（保守视为在线，
   避免老版本插件 / 久未打开页面的用户被误封）。 */
const _CC_SQ_STALE_MS = 24 * 3600 * 1000;
/* ★★★ 2026-11-08 核心修正：退登降级必须按【账号】而不是按【连接】。
   同一账号可能有多条 WS 连接（多窗口 / 官网 + K4 / 插件重连），
   连接级标记只能挡住其中一条 → 其他连接照旧上报在线 → presence 被刷活。
   现在用账号级表记录「已退登」，所有连接共用。 */
var _ccSqLoggedOutAccts = new Set();   // ccUid 集合（账号级退登标记）
function _ccAcctLoggedOut(uid) { return _ccSqLoggedOutAccts.has(String(uid || '')); }
function _ccSetAcctLoggedOut(uid, out) {
    const k = String(uid || '');
    if (!k) return;
    if (out) _ccSqLoggedOutAccts.add(k); else _ccSqLoggedOutAccts.delete(k);
    try {
        const f = path.join(DATA_DIR, 'cc_sq_logged_out.json');
        if (out) {
            const cur = fs.existsSync(f) ? (JSON.parse(fs.readFileSync(f, 'utf-8')) || {}) : {};
            cur[k] = Date.now();
            fs.writeFileSync(f, JSON.stringify(cur), 'utf-8');
        } else if (fs.existsSync(f)) {
            const cur = JSON.parse(fs.readFileSync(f, 'utf-8')) || {};
            delete cur[k];
            fs.writeFileSync(f, JSON.stringify(cur), 'utf-8');
        }
    } catch (e) {}
}
try {
    (function () {
        const f = path.join(DATA_DIR, 'cc_sq_logged_out.json');
        if (fs.existsSync(f)) {
            const cur = JSON.parse(fs.readFileSync(f, 'utf-8')) || {};
            Object.keys(cur).forEach(function (k) {
                if (Date.now() - (Number(cur[k]) || 0) < 7 * 86400000) _ccSqLoggedOutAccts.add(String(k));
                else delete cur[k];
            });
            fs.writeFileSync(f, JSON.stringify(cur), 'utf-8');
        }
    })();
} catch (e) {}
/* ★★★ 2026-11-08：按绑定关系返回身份资料（presence 无关，与 cc/me 的 providers 同构）。
   没有绑定 pickcat 的用户 pickcat=null，不会硬造双身份。 */
function _ccProvidersOf(uid) {
    try {
        const users = _readUsersCached();
        const u = users.find(function (x) { return _ccUidEq(x.id, uid); }) || null;
        var sqUid = null;
        if (_ccIsNewUid(String(uid))) {
            const map = _ccReadUidMap();
            for (const k of Object.keys(map)) {
                if (k.indexOf('sq:') === 0 && String(map[k]) === String(uid)) { sqUid = k.slice(3); break; }
            }
        }
        var pcs = [];
        try { pcs = _ccIdentitiesOf(uid).filter(function (x) { return x.provider === 'pickcat'; }); } catch (e) {}
        var _pcProf = null;
        try { var _pu = (pcs.length && pcs[0].pid) || ''; _pcProf = _pu ? _ccPcProfileGet(_pu) : null; } catch (e) {}
        return {
            shequ: (sqUid && u) ? { uid: String(sqUid), nickname: (u && u.nickname) || '', avatar: (u && u.avatar) || '', level: (u && u.level) || 0 } : null,
            pickcat: (pcs.length) ? {
                uuid: pcs[0].pid,
                nickname: (u && u.pc && u.pc.nickname) || '',
                avatar: (u && u.pc && u.pc.avatar) || '',
                level: _ccPcLevel((_pcProf && _pcProf.level) || (u && u.pc && u.pc.level) || 0),
                profile: _pcProf
            } : null
        };
    } catch (e) { return { shequ: null, pickcat: null }; }
}
function _ccSetSqPresence(uid, alive) {
    try {
        const users = _readUsersCached();
        const u = users.find(function (x) { return _ccUidEq(x.id, uid); });
        if (!u) return;
        /* ★ 幂等守卫：user_online 在切标签页/聚焦时高频触发，
           值没变就绝不脏写（否则会破坏「状态未变不写盘不广播」的防广播风暴优化）。 */
        const s = u.sqSession;
        if (s && s.alive === !!alive && Date.now() - s.at < 60 * 1000) return;
        u.sqSession = { alive: !!alive, at: Date.now() };
        _writeUsersDeferred(users);
    } catch (e) {}
}
function _ccSqPresence(uid) {
    try {
        const u = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, uid); });
        const s = u && u.sqSession;
        if (!s || !s.at) return null;
        /* ★★ 2026-11-07 「已退登」必须粘性：旧逻辑过期后返回 null（=未知=保守放行），
           于是退登一段时间后又能发消息、又显示双身份。明确的 false 不过期，
           只有明确的重新登录（sqAlive:true）才能覆盖。 */
        if (s.alive === false) return false;
        if (Date.now() - s.at > _CC_SQ_STALE_MS) return null;
        return true;
    } catch (e) { return null; }
}
// shequ 身份当前是否可用：有绑定 且 未被明确判定为已登出
function _ccSqAvailable(uid) {
    if (!_ccLegacyOf(uid)) return false;
    return _ccSqPresence(uid) !== false;
}

/* ★ 2026-11-05 用户要求（「我退出了编程猫社区……还能在官网用 shequ only 功能？！」）：
   官网 shequ 专属功能的**写操作**必须在服务端按当前能力拦截。
   前端隐藏入口不够（深链接 / 已打开的旧页面 / 商店旧包都绕过前端）。
   只拦写、不拦读；举报不拦（任何身份都该能举报）。
   降级条件由 _ccSqAvailable 给出：
     · 从未绑定 shequ（pickcat-only）→ 不可用
     · 插件明确上报「编程猫已登出」→ 不可用
     · 有绑定且没收到登出信号（含超时/老插件）→ 保守视为可用，不误伤 */
const _CC_CAP_RULES = [
    { re: /^\/api\/forum\/posts(\/|$)/, cap: 'canForum' },
    { re: /^\/api\/forum\/(sections|upload)/, cap: 'canForum' },
    { re: /^\/api\/kitten4\/recruitment/, cap: 'canRecruit' },
    { re: /^\/api\/kitten4\/(add-collaborator|enable-collab|join-by-code|collaborators-proxy|settings|todos|notice)/, cap: 'canRecruit' },
    { re: /^\/api\/opensource/, cap: 'canOsb' },
    { re: /^\/api\/myb/, cap: 'canOsb' },
    { re: /^\/api\/reviews\/works/, cap: 'canWorkReview' }
];
app.use(function (req, res, next) {
    try {
        const m = String(req.method || '').toUpperCase();
        if (m === 'GET' || m === 'HEAD' || m === 'OPTIONS') return next();
        const p = String(req.path || '');
        const rule = _CC_CAP_RULES.find(function (r) { return r.re.test(p); });
        if (!rule) return next();
        const uid = _reqUid(req);
        if (!uid) return next();                       // 未登录交给各接口自己的鉴权
        const caps = _ccCapsOf(String(uid), null);
        if (caps[rule.cap]) return next();
        return res.status(403).json({
            success: false, code: 'caps_denied', cap: rule.cap,
            msg: '该功能需要编程猫社区登录态（当前身份不可用）。请在编程猫社区重新登录后再试。',
            caps: caps
        });
    } catch (e) { return next(); }
});

/* ★ 2026-11-05：pickcat 侧的「当前登录态」，与 _ccSqPresence 对称。
   插件用 chrome.cookies 能读到 HttpOnly 的 pickcat_session：
     · 读到 → user_online 带 pcAlive:true
     · 读不到（退出登录/清除 cookie）→ 额外发 cc_pc_logout
   判读与 shequ 同样保守：false=明确已登出；true=在线；null=从未上报或超 24h
   （视为在线，避免误伤久未打开 pickcat 页但确实登录着的人）。 */
function _ccSetPcPresence(uid, alive) {
    try {
        const users = _readUsersCached();
        const u = users.find(function (x) { return _ccUidEq(x.id, uid); });
        if (!u) return;
        const cur = u.pcSession;
        if (cur && cur.alive === !!alive && Date.now() - cur.at < 60 * 1000) return;  // 幂等
        u.pcSession = { alive: !!alive, at: Date.now() };
        _writeUsersDeferred(users);
    } catch (e) {}
}
function _ccPcPresence(uid) {
    try {
        const u = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, uid); });
        const ses = u && u.pcSession;
        if (!ses || !ses.at || Date.now() - ses.at > _CC_SQ_STALE_MS) return null;
        return !!ses.alive;
    } catch (e) { return null; }
}
// pickcat 身份当前是否可用：已绑定 且 未被明确判定为已登出
function _ccPcAvailable(uid) {
    let bound = false;
    try { bound = _ccIdentitiesOf(uid).length > 0; } catch (e) {}
    if (!bound) return false;
    return _ccPcPresence(uid) !== false;
}

/* ★★ 2026-11-07 R4：取「另一身份头像」。发言身份的头像已在 senderAvatar，
   这里返回对称的那一个，供前端在气泡旁叠加小头像。没绑定/无头像→空。 */
function _ccAltAvatar(uid, provider) {
    try {
        const u = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, uid); });
        if (!u) return '';
        if (provider === 'pickcat') return u.avatar || '';          // 大=pc → 小=shequ
        return (u.pc && u.pc.avatar) || '';                          // 大=shequ → 小=pc
    } catch (e) { return ''; }
}
function _ccCapsOf(ccUid, providers) {
    /* ★★★ 2026-11-08：caps 带登录态（账号级），前端按它判定「能不能发」。
       之前前端提示「请先登录」依赖本地 currentUser，而服务端看 presence，
       两者脱节 → 出现「提示未登录但仍能发消息」。
       loginState：'both' 双身份在线 / 'shequ' / 'pickcat' / 'none' 全部退出。 */
    const _loggedOut = _ccAcctLoggedOut(ccUid);
    const hasSq = (!_loggedOut && _ccSqAvailable(ccUid)) || !!(providers && providers.shequ);
    const loginState = _loggedOut ? 'none'
        : (hasSq && _ccPcAvailable(ccUid)) ? 'both'
        : (hasSq ? 'shequ'
        : (_ccPcAvailable(ccUid) ? 'pickcat' : 'none'));
    /* ★ 2026-11-05：关联被关闭 ⇒ 不认为有 pickcat 身份（默认开启，行为不变） */
    const hasPc = _ccLinkEnabled(ccUid) && (_ccPcAvailable(ccUid) || !!(providers && providers.pickcat));
    const _base = { loginState: loginState, canChat: loginState !== 'none' };
    if (hasSq) {
        // 社区用户（或双身份）：全部功能正常
        return Object.assign({ full: true, canPost: true, canWorkReview: true, canForum: true, canRecruit: true, canOsb: true, canCollect: true, canFollow: true, canProfileEdit: true, workSource: 'codemao' }, _base);
    }
    if (hasPc) {
        // 只有 PICKCAT 身份：仅「发帖」和「大家都来评」可用
        return Object.assign({ full: false, canPost: true, canWorkReview: true, canForum: false, canRecruit: false, canOsb: false, canCollect: false, canFollow: false, canProfileEdit: true, workSource: 'pickcat' }, _base);
    }
    return Object.assign({ full: false, canPost: false, canWorkReview: false, canForum: false, canRecruit: false, canOsb: false, canCollect: false, canFollow: false, canProfileEdit: false, workSource: 'none' }, _base);
}

// POST /api/cc/assert/pickcat —— pickcat cookie 断言（自动建号/绑定/登录三合一）
// body: { cookie: 'pickcat_session=xxx' }
// 行为：
//   1) 验证 cookie → 拿 pickcat 身份
//   2) 已有本站会话（shequ 登录态）→ 绑定 pickcat 到现有 ccUid（先到先得，ccUid 不变）
//   3) 该 pickcat uuid 曾绑过 → 直接登录对应 ccUid
//   4) 全新 → 建 cc_xxx 账号
// 响应始终 _setSessionCookies（HttpOnly codechat_token），WS/HTTP 全站通用。
/* ★★★★★ dev355【权威 + 防风控】pickcat 断言：**服务端直连验证（权威）**，但同一 cookie
   在短时间内只直连一次（复用验证结果），避免高频触发 pickcat「异地登录」风控。

   【为什么必须服务端验证】客户端本地验证 = 客户端可以撒谎（伪造 uuid/昵称冒充他人）。
   权威必须在校验方：服务端拿用户 cookie 直连 pickcat 官方接口，拿到的是官方认定的身份。

   【为什么不会踢登录】根因是 pickcat 判定「同一 session 被不同 IP 使用」⇒ 作废 session。
   ① 直连只在【首次绑定 / 令牌续期】时发生（客户端持有 pAssert 期间不再直连）
   ② 即使发生，同一 cookie 在 30 分钟内复用上次的验证结果 ⇒ 实际直连频率极低
   ③ 客户端侧：断言成功后不再每 3 秒重复断言（dev349），失败指数退避（dev350）

   【不存 cookie】缓存 key = sha1(cookie)，value = 验证结果(uuid/昵称/头像)，
   不含 cookie 原文；30 分钟自动过期；客户端注销/换号时 cookie 变化 ⇒ 指纹变 ⇒ 自然失效。 */
const _ccPcAssertCache = new Map();   // sha1(cookie) -> { pc, at }（pc 为 null 表示「验证失败」也已缓存）
const _CC_PC_ASSERT_TTL = 30 * 60 * 1000;
function _ccPcAssertKey(cookie) {
    try { return crypto.createHash('sha1').update(String(cookie)).digest('hex'); } catch (e) { return ''; }
}
/* ★★★★★ dev357【永久记住】pickcat 验证结果落盘：sha1(cookie) → pickcat 身份。
   【为什么必须这样】pickcat 判定「同一 session 被不同 IP 使用」⇒ 作废 session ⇒ 用户被踢
   + 弹「人机验证失败」。唯一根治办法 = 服务端**几乎永不接触 pickcat**。
   做法：第一次验证成功后把结果永久写入文件，之后同一个 cookie 永远直接命中，0 次接触；
   只有用户重新登录 pickcat（cookie 变了）才会再验证一次。⇒ 一生只接触 N 次（N=登录次数）。
   文件内容只有 sha1 指纹 + 公开资料(uuid/昵称/头像/等级)，不含 cookie 原文。 */
const _CC_PC_MAP_FILE = path.join(DATA_DIR, 'pc_cookie_map.json');
let _ccPcCookieMap = null;
function _ccPcCookieMapRead() {
    if (_ccPcCookieMap) return _ccPcCookieMap;
    try { _ccPcCookieMap = JSON.parse(fs.readFileSync(_CC_PC_MAP_FILE, 'utf8')) || {}; }
    catch (e) { _ccPcCookieMap = {}; }
    return _ccPcCookieMap;
}
function _ccPcCookieMapGet(fp) {
    if (!fp) return null;
    const m = _ccPcCookieMapRead();
    const v = m[fp];
    if (!v || !v.uuid) return null;
    return { uuid: String(v.uuid), username: String(v.username || ''), avatar: String(v.avatar || ''), level: Number(v.level) || 0, sourceUserId: v.sourceUserId ? String(v.sourceUserId) : null, silence: null };
}
function _ccPcCookieMapPut(fp, pc) {
    if (!fp || !pc || !pc.uuid) return;
    try {
        const m = _ccPcCookieMapRead();
        m[fp] = { uuid: String(pc.uuid), username: String(pc.username || ''), avatar: String(pc.avatar || ''), level: Number(pc.level) || 0, sourceUserId: pc.sourceUserId ? String(pc.sourceUserId) : null, at: Date.now() };
        const keys = Object.keys(m);
        if (keys.length > 20000) {   // 防无限增长：删最旧的
            keys.sort((a, b) => (m[a].at || 0) - (m[b].at || 0));
            for (let i = 0; i < keys.length - 20000; i++) delete m[keys[i]];
        }
        fs.writeFileSync(_CC_PC_MAP_FILE, JSON.stringify(m));
    } catch (e) { console.warn('[CC] pc_cookie_map 写入失败: ' + e.message); }
}
/* ★★★★★ dev356 全局熔断：服务端直连 pickcat 的次数硬上限。
   根因回顾：pickcat 判定「同一 session 被不同 IP 使用」⇒ 作废用户 session ⇒
   用户被踢登录、页面 401。服务端每多直连一次，就多一次作废风险。
   所以这里硬限制：每 60 秒最多 CC_PC_LIVE_MAX 次直连；超了直接拒绝，绝不硬打。 */
const _CC_PC_LIVE_MAX = 4;            // 60 秒内最多直连 4 次（正常用户远低于此）
const _CC_PC_LIVE_WIN = 60 * 1000;
let _ccPcLiveLog = [];                // 直连时间戳数组
function _ccPcLiveGuard() {
    const now = Date.now();
    _ccPcLiveLog = _ccPcLiveLog.filter(t => (now - t) < _CC_PC_LIVE_WIN);
    if (_ccPcLiveLog.length >= _CC_PC_LIVE_MAX) {
        console.warn('[CC][guard] pickcat 直连熔断：60 秒内已达 ' + _ccPcLiveLog.length + ' 次，本次跳过');
        return false;
    }
    _ccPcLiveLog.push(now);
    return true;
}
app.post('/api/cc/assert/pickcat', async (req, res) => {
    try {
        const cookie = (req.body && req.body.cookie) ? String(req.body.cookie) : '';
        /* ★★★★★ dev359【修致命 Bug】以前这里强制要求 cookie，导致新版客户端
           （只发 identity、不发 cookie）直接被 400「缺少 PICKCAT 凭证」挡死
           ⇒ 拿不到 pAssert ⇒ pickcat 消息全部发送失败（前端显示"未知错误"）。
           现在：identity 与 cookie 二者其一即可。identity 路径不接触 pickcat。 */
        const _idnEarly = (req.body && req.body.identity && req.body.identity.uuid) ? req.body.identity : null;
        if ((!cookie || cookie.length > 2000) && !_idnEarly) {
            return res.status(400).json({ success: false, msg: '缺少 PICKCAT 凭证' });
        }
        const _ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x').split(',')[0].trim();
        if (!rateLimit('ccassert-' + _ip, 300, 600000)) return res.status(429).json({ success: false, code: 'rate_limited', msg: '请求过于频繁，请稍后再试' });
        /* ★★★★★ dev362【旧版本宽限】旧客户端（商店 2.7.1 及更早）只会发 cookie，不会发 identity。
           它们的 pAssert 每 12 小时过期一次，过期后无法续期 ⇒ pickcat 发信失败。
           为了不让老用户被迫立刻升级，这里提供一条【安全且零接触 pickcat】的续期通道：
           只要请求携带【该用户自己的 codechat_token】（HttpOnly、30 天），且该 ccUid
           已存在 pickcat 绑定，就直接按其绑定记录签发 pAssert。
           —— 不需要 cookie 内容、不需要访问 pickcat、也无法用于冒充他人
              （令牌是服务端签发的 HttpOnly Credential，攻击者拿不到）。 */
        try {
            if (!_idnEarly) {
                const _tokE = _readAuthToken(req);
                const _sessE = _tokE ? _verifySession(_tokE) : null;
                const _uidE = (_sessE && _sessE.uid) ? String(_sessE.uid) : '';
                if (_uidE) {
                    const _recs = _ccReadIdentities().filter(x => x && x.provider === 'pickcat' && String(x.ccUid) === _uidE);
                    if (_recs.length) {
                        const r0 = _recs[0];
                        const _pA = _ccSignPAssert(_uidE, r0.pid);
                        _setSessionCookies(res, _uidE);
                        console.log('[CC][assert/pickcat] 旧版宽限续期 ccUid=' + _uidE + ' pid=' + r0.pid + '（0 次 pickcat 接触）');
                        return res.json({
                            success: true, ccUid: _uidE, mode: 'token-only',
                            token: _signSession(_uidE), pAssert: _pA,
                            bindSecret: (r0.bindSecret || ''),
                            identity: {
                                provider: 'pickcat', uuid: r0.pid,
                                username: (r0.profile && r0.profile.username) || '',
                                avatar: (r0.profile && r0.profile.avatar) || '',
                                level: (r0.profile && r0.profile.level) || 0
                            },
                            shequBound: false
                        });
                    }
                }
            }
        } catch (eLEG) { console.log('[CC][assert/pickcat] 旧版宽限失败: ' + eLEG.message); }
        /* ★ dev358：只有「没有 identity」的旧式 cookie 请求才走下面这段（且已永久禁用网络验证） */
        if (!_idnEarly) {
        /* ★★★★★ dev356【止血·根治】同一 cookie 30 分钟内只直连 pickcat 一次，
           并且【失败结果也缓存】—— 这是之前踢登录死循环的真凶：
             失败不缓存 ⇒ 客户端每来一次 401 就重新直连一次 pickcat ⇒
             pickcat 再次判定异地 ⇒ 再次作废用户 session ⇒ 永远登不回去。
           再加【全局熔断】：一分钟内直连超过 CC_PC_LIVE_MAX 次就一律走缓存/直接拒绝，
           彻底保证服务端不会把 pickcat 打到风控阈值。 */
        const _ck = _ccPcAssertKey(cookie);
        const _hit = _ck ? _ccPcAssertCache.get(_ck) : null;
        var pc = null;
        if (_hit && (Date.now() - _hit.at) < _CC_PC_ASSERT_TTL) {
            pc = _hit.pc;                       // 命中的是「成功」或「失败(null)」，都不再直连
            if (!pc) {
                console.log('[CC][assert/pickcat] 缓存命中(失败) → 不再直连 pickcat');
                return res.status(401).json({ success: false, code: 'pc_cached_invalid', msg: 'PICKCAT 登录态无效，请重新登录 pickcat 后再试' });
            }
        } else {
            /* 全局熔断：窗口内直连次数上限，超了就绝不直连（宁可拒绝也不能把用户踢下线） */
            if (_ccPcLiveGuard()) {
                pc = await _ccVerifyPickcatCookie(cookie);
            } else {
                console.log('[CC][assert/pickcat] 熔断触发 → 跳过直连 pickcat');
                return res.status(429).json({ success: false, code: 'verify_paused', msg: '验证通道繁忙，请稍后重试（不会影响你的 pickcat 登录）' });
            }
            if (_ck) {
                _ccPcAssertCache.set(_ck, { pc: pc, at: Date.now() });   // ★ 成功与失败都缓存
                if (_ccPcAssertCache.size > 2000) {
                    const cut = Date.now() - _CC_PC_ASSERT_TTL;
                    for (const [k, v] of _ccPcAssertCache) { if (v.at < cut) _ccPcAssertCache.delete(k); }
                }
            }
            if (!pc) {
                /* ★ dev358：服务端已永久停止直连 pickcat（避免"违规使用"撤销登录）。
                   旧客户端（只传 cookie）→ 明确要求改用页面内同源断言。 */
                console.log('[CC][assert/pickcat] 拒绝：服务端不再代持 pickcat 凭证，需客户端同源断言');
                return res.status(409).json({ success: false, code: 'need_client_assert', msg: '请升级扩展：PICKCAT 身份改由页面内同源验证（服务端不再代查，避免账号被撤销登录）' });
            }
        }
        }   /* dev359：关闭 if (!_idnEarly) 旧式 cookie 分支 */
        /* ★★★★★ dev359：identity 路径——由 pickcat 页面内同源断言上报的身份直接构造 pc
           （服务端不做任何 pickcat 网络请求；凭证仍由服务端签发） */
        if (_idnEarly) {
            pc = {
                uuid: String(_idnEarly.uuid),
                username: String(_idnEarly.username || ''),
                avatar: (String(_idnEarly.avatar || '').indexOf('http') === 0) ? String(_idnEarly.avatar)
                        : (_idnEarly.avatar ? ('https://pickcat.dao3.fun' + _idnEarly.avatar) : ''),
                level: Number(_idnEarly.level) || 0,
                sourceUserId: _idnEarly.sourceUserId ? String(_idnEarly.sourceUserId) : null,
                silence: null
            };
        }
        if (!pc) return res.status(409).json({ success: false, code: 'need_client_assert', msg: '请在 PICKCAT 页面内完成身份验证' });
        /* ★★★★★ dev361【防冒充·关键】服务器不再向 pickcat 核对身份后，
           任何人都可以伪造 UUID 声称自己是别人（pickcat UUID 在论坛 API 里是公开的）。
           所以必须加两道锁：
             ① 首次绑定生成 bindSecret（随机 24 字节），下发给客户端保存；
                此后所有断言必须携带它 ⇒ 攻击者知道 UUID 也拿不到令牌。
             ② 已绑定账号的迁移/重绑，必须持有【该 ccUid 的有效 codechat_token】
                （HttpOnly，攻击者拿不到）⇒ 无法夺取他人已绑定的身份。
           旧数据没有 secret 的，由合法用户在本次断言时补发（其浏览器带着自己的
           codechat_token，能通过归属校验）。 */
        const curTok0 = _readAuthToken(req);
        const curSess0 = curTok0 ? _verifySession(curTok0) : null;
        const _tokenUid = (curSess0 && curSess0.uid) ? String(curSess0.uid) : '';
        const _recBind = _ccFindPickcat(pc.uuid);
        let _givenSecret = (req.body && req.body.bindSecret) ? String(req.body.bindSecret) : '';
        let _bindSecret = (_recBind && _recBind.bindSecret) ? String(_recBind.bindSecret) : '';
        if (_recBind) {
            const _isOwner = !!(_tokenUid && String(_recBind.ccUid) === _tokenUid);
            if (_bindSecret) {
                /* 已有密钥：必须携带正确密钥；或本人令牌（可在本机轮换密钥） */
                if (_givenSecret !== _bindSecret && !_isOwner) {
                    console.log('[CC][bind] 拒绝冒充 pid=' + pc.uuid + ' 现有ccUid=' + _recBind.ccUid + ' 请求ccUid=' + (_tokenUid || '-'));
                    return res.status(403).json({ success: false, code: 'binding_protected', msg: '该 PICKCAT 身份已绑定到其他账号；如需迁移，请先在原账号登录状态下操作' });
                }
            } else if (!_isOwner) {
                /* 历史数据无密钥：必须由原账号令牌持有者首次补发，其他人一律拒绝 */
                console.log('[CC][bind] 历史无密钥绑定，拒绝非本人补发 pid=' + pc.uuid);
                return res.status(403).json({ success: false, code: 'binding_protected', msg: '该 PICKCAT 身份已被占用；请在原绑定账号的登录状态下重新验证' });
            }
        }
        if (!_bindSecret) _bindSecret = crypto.randomBytes(24).toString('hex');

        let ccUid = _recBind ? String(_recBind.ccUid) : _ccGetOrCreate('pc:' + pc.uuid);
        if (!_recBind && pc.sourceUserId) {
            const sqKey = 'sq:' + pc.sourceUserId;
            const sqUid = _ccReadUidMap()[sqKey];
            if (sqUid && _ccIsNewUid(sqUid) && String(sqUid) !== String(ccUid)) {
                // shequ 侧已建号 → pickcat 并入该号
                _ccLegacyUpgradeIfNeeded(ccUid, sqUid);          // pickcat-only 旧数据并入
                _ccReadUidMap()['pc:' + pc.uuid] = sqUid; _ccWriteUidMap(_ccReadUidMap());
                ccUid = String(sqUid);
            }
        }
        // 旧格式升级（cc_xxx → 新号）
        const legacyRec = _ccFindPickcat(pc.uuid);
        if (legacyRec && !_ccIsNewUid(legacyRec.ccUid)) { _ccLegacyUpgradeIfNeeded(legacyRec.ccUid, ccUid); }
        // shequ 侧若有独立旧号（shequ uid 即旧 ccUid）且当前带其会话 → 绑定升级
        const curTok = _readAuthToken(req);
        const curSess = curTok ? _verifySession(curTok) : null;
        let mode;
        const existing = _ccFindPickcat(pc.uuid);
        if (existing && String(existing.ccUid) === ccUid) {
            mode = (curSess && curSess.uid) ? 'self' : 'existing';
            const list = _ccReadIdentities();
            const rec = list.find(x => x.provider === 'pickcat' && String(x.pid) === pc.uuid);
            if (rec) { rec.profile = { username: pc.username, avatar: pc.avatar, level: pc.level, at: Date.now() }; _ccWriteIdentities(list); }
        } else if (curSess && curSess.uid && !_ccIsNewUid(String(curSess.uid))) {
            // 带 shequ 旧会话 → 该 shequ uid 也映射到同一新号（双身份合体）
            const sqMapKey = 'sq:' + curSess.uid;
            const mapped = _ccReadUidMap()[sqMapKey];
            if (!mapped) {
                _ccReadUidMap()[sqMapKey] = ccUid; _ccWriteUidMap(_ccReadUidMap());
                _ccLegacyUpgradeIfNeeded(curSess.uid, ccUid);   // shequ 旧数据迁移到新号
            }
            if (!_ccFindPickcat(pc.uuid)) {
                const list = _ccReadIdentities();
                list.push({ provider: 'pickcat', pid: pc.uuid, ccUid, showLink: true, at: Date.now(), profile: { username: pc.username, avatar: pc.avatar, level: pc.level, at: Date.now() } });
                _ccWriteIdentities(list);
            }
            mode = 'bound-shequ';
        } else if (existing) {
            mode = 'existing';
        } else {
            mode = 'created';
            const list = _ccReadIdentities();
            list.push({ provider: 'pickcat', pid: pc.uuid, ccUid, showLink: true, at: Date.now(), profile: { username: pc.username, avatar: pc.avatar, level: pc.level, at: Date.now() } });
            _ccWriteIdentities(list);
        }
        /* ★ dev361：把绑定密钥落到绑定记录上（新账号/历史补发都覆盖到） */
        _ccSetPickcatSecret(pc.uuid, ccUid, _bindSecret);
        _setSessionCookies(res, ccUid);
        _ccSyncUserEntry(ccUid, { uuid: pc.uuid, username: pc.username, avatar: pc.avatar, level: pc.level });
        const tok = _signSession(ccUid);
        const pAssert = _ccSignPAssert(ccUid, pc.uuid);
        console.log('[CC] assert/pickcat mode=' + mode + ' ccUid=' + ccUid + ' pid=' + pc.uuid + ' ip=' + _ip + (typeof _fromCache !== 'undefined' && _fromCache ? ' [cached]' : ' [live]') + ' bind=' + (_recBind ? 'existing' : 'new'));
        res.json({
            success: true, ccUid, mode, token: tok, pAssert, bindSecret: _bindSecret,
            identity: { provider: 'pickcat', uuid: pc.uuid, username: pc.username, avatar: pc.avatar, level: pc.level },
            shequBound: !!(_ccReadUidMap()['sq:' + _reqUid(req)] || (curSess && _ccReadUidMap()['sq:' + curSess.uid])),
            mergeCandidate: null
        });
    } catch (e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

// POST /api/cc/merge —— 双凭证合并：cc_xxx 并入 shequ 账号（用户在插件里显式确认后调用）
// body: { pickcatCookie, otherToken }
//   pickcatCookie：证明你拥有该 pickcat 身份；otherToken：目标 shequ 会话票据（插件本地保存的那份）
app.post('/api/cc/merge', async (req, res) => {
    try {
        /* ★★★★★ dev355【权威 + 兼容旧版】pickcat 侧：旧客户端传 cookie → 服务端直连官方验证；
           新客户端也可传 identity。两者都支持，绝不拒绝旧客户端。 */
        const _idn = (req.body && req.body.pcIdentity && req.body.pcIdentity.uuid) ? req.body.pcIdentity : null;
        const _ck = (req.body && req.body.pickcatCookie) ? String(req.body.pickcatCookie) : '';
        if (!_idn && !_ck) return res.status(400).json({ success: false, msg: '缺少 PICKCAT 凭证' });
        var pc = null;
        if (_idn) {
            pc = {
                uuid: String(_idn.uuid),
                username: String(_idn.username || ''),
                avatar: (String(_idn.avatar || '').indexOf('http') === 0) ? String(_idn.avatar) : (_idn.avatar ? ('https://pickcat.dao3.fun' + _idn.avatar) : ''),
                level: Number(_idn.level) || 0,
                sourceUserId: _idn.sourceUserId ? String(_idn.sourceUserId) : null,
                silence: null
            };
        } else {
            const _ckk = _ccPcAssertKey(_ck);
            const _hitk = _ckk ? _ccPcAssertCache.get(_ckk) : null;
            if (_hitk && (Date.now() - _hitk.at) < _CC_PC_ASSERT_TTL) pc = _hitk.pc;
            else {
                pc = await _ccVerifyPickcatCookie(_ck);
                if (pc && _ckk) _ccPcAssertCache.set(_ckk, { pc: pc, at: Date.now() });
            }
        }
        if (!pc) return res.status(401).json({ success: false, msg: 'PICKCAT 登录态无效' });
        const other = (req.body && req.body.otherToken) ? _verifySession(String(req.body.otherToken)) : null;
        if (!other || !/^[0-9]+$/.test(String(other.uid))) return res.status(400).json({ success: false, msg: '缺少有效的编程猫会话' });
        const rec = _ccFindPickcat(pc.uuid);
        if (!rec) return res.status(404).json({ success: false, msg: '该 PICKCAT 账号尚未在 CodeChat 建档' });
        const fromUid = rec.ccUid, toUid = String(other.uid);
        if (String(fromUid) === toUid) return res.json({ success: true, ccUid: toUid, changed: 0, msg: '同一账号，无需合并' });
        if (!/^[0-9]+$/.test(String(fromUid)) === false) return res.status(400).json({ success: false, msg: '源账号已是 shequ 账号，无法合并' });
        const r = _ccMergeAccounts(fromUid, toUid);
        _setSessionCookies(res, toUid);
        res.json({ success: true, ccUid: toUid, changed: r.changed });
    } catch (e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

/* ★ 2026-11-05：关联开关端点（用户要求「加一个开关，是否关联」）。
   POST /api/cc/link  body: { enabled: true|false }
   默认开启；关闭后 shequ 侧只显示编程猫信息（第二身份头像/等级/pickcat 资料来源全隐藏）。 */
app.post('/api/cc/link', function (req, res) {
    try {
        const uid = _reqUid(req);
        if (!uid) return res.status(401).json({ success: false, msg: '未登录' });
        const on = !(req.body && req.body.enabled === false);
        _ccSetLinkEnabled(String(uid), on);
        try { delete _userCache[String(uid)]; } catch (e) {}
        console.log('[CC][link] uid=' + uid + ' 关联=' + (on ? '开启' : '关闭'));
        res.json({ success: true, ccUid: String(uid), linkEnabled: _ccLinkEnabled(String(uid)), caps: _ccCapsOf(String(uid), null) });
    } catch (e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

// GET /api/cc/link —— 读取当前开关状态
app.get('/api/cc/link', function (req, res) {
    try {
        const uid = _reqUid(req);
        if (!uid) return res.status(401).json({ success: false, msg: '未登录' });
        res.json({ success: true, ccUid: String(uid), linkEnabled: _ccLinkEnabled(String(uid)) });
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});


/* ══════════════════════════════════════════════════════════════════
   POST /api/cc/onboard/event —— 引导页埋点（★ 2026-11-05）
   只记事件名 + 少量维度，不存任何个人内容。
   落盘到 codemao_data/onboard_events.json（数组，超 5000 条滚动截断）。
   ══════════════════════════════════════════════════════════════════ */
const ONBOARD_EVENT_FILE = path.join(DATA_DIR, 'onboard_events.json');
const ONBOARD_EVENT_MAX = 5000;
const ONBOARD_EVENT_ALLOW = {
    onboard_open: 1, scene_view: 1, skip: 1, identity_linked: 1,
    bg_saved: 1, first_post_ok: 1, finish: 1, ext_missing: 1
};
function _ccOnboardEvents() {
    try {
        if (fs.existsSync(ONBOARD_EVENT_FILE)) {
            const a = JSON.parse(fs.readFileSync(ONBOARD_EVENT_FILE, 'utf8'));
            return Array.isArray(a) ? a : [];
        }
    } catch (e) {}
    return [];
}
app.post('/api/cc/onboard/event', function (req, res) {
    try {
        const b = req.body || {};
        const ev = String(b.event || '').trim();
        if (!ONBOARD_EVENT_ALLOW[ev]) {
            return res.json({ success: false, msg: '未知事件' });
        }
        const uid = _reqUid(req) || '';
        const row = {
            ev: ev,
            t: Date.now(),
            uid: uid,
            /* 允许的维度：白名单内的短字符串，最长 40 */
            dim: Object.keys(b.dim || {}).slice(0, 4).reduce(function (o, k) {
                const v = b.dim[k];
                if (typeof v === 'string' || typeof v === 'number') o[k] = String(v).slice(0, 40);
                return o;
            }, {})
        };
        const arr = _ccOnboardEvents();
        arr.push(row);
        while (arr.length > ONBOARD_EVENT_MAX) arr.shift();
        try {
            fs.writeFileSync(ONBOARD_EVENT_FILE, JSON.stringify(arr));
        } catch (e) {}
        res.json({ success: true });
    } catch (e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

// POST /api/cc/show-link —— 开关「向他人公开关联身份」
app.post('/api/cc/show-link', (req, res) => {
    const uid = _reqUid(req);
    if (!uid) return res.status(401).json({ success: false, msg: '未登录' });
    const on = !!(req.body && req.body.showLink);
    const list = _ccReadIdentities();
    let hitAny = false;
    list.forEach(x => { if (String(x.ccUid) === String(uid)) { x.showLink = on; hitAny = true; } });
    if (hitAny) _ccWriteIdentities(list);
    res.json({ success: true, showLink: on, hadPickcat: hitAny });
});

// GET /api/cc/email/status 之类沿用既有端点（ccUid 亦是合法 uid，_reqUid 通吃）

// GET /api/codemao/email/status?userId=xxx —— 查询用户邮箱绑定状态（前端轮询用）
app.get('/api/codemao/email/status', (req, res) => {
    var uid = (req.query.userId || '').toString();
    if (!uid) return res.status(400).json({ error: 'need userId' });
    // ★ 2026-09-14 安全：邮箱绑定状态属于隐私（能看出对方是否绑了邮箱/绑了什么邮箱）→ 只能查自己
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, error: 'unauthorized' });
    var users = _readUsersCached();
    var u = users.find(function(x) { return x.id === uid; });
    if (!u || !u.email) {
        res.json({ bound: false, email: null, verified: false });
    } else {
        res.json({
            bound: true,
            email: u.email,
            verified: !!u.emailVerified,
            verifiedAt: u.emailVerifiedAt || null
        });
    }
});

// POST /api/codemao/email/unbind —— 解绑邮箱（场景#5+#7：解绑前发确认+安全提醒邮件）
app.post('/api/codemao/email/unbind', (req, res) => {
    const { userId } = req.body || {};
    if (!userId) return res.status(400).json({ success: false, msg: '缺少用户 ID' });
    // ★ 2026-09-14 安全：解绑邮箱必须本人（cookie codechat_uid === userId），否则任何人传别人 uid 就能解绑
    if (!_reqSelf(req, userId)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
    var users = _readUsersCached();
    if (!Array.isArray(users)) users = [];
    var u = users.find(function(x) { return _ccUidEq(x.id, userId); });
    if (!u || !u.email) return res.json({ success: false, msg: '未绑定邮箱' });
    var unboundEmail = u.email;
    var unboundNick = u.nickname || ('用户' + userId);
    // #7 解绑确认 + #5 安全提醒：清空前发一封到原邮箱（异步，不阻塞解绑）
    try {
        var _unbindMailCfg = loadMailConfig();
        if (_unbindMailCfg) {
            sendMailWithRetry({
                // from 由 sendMailWithRetry 按 unbind→safety 账号自动补全
                to: unboundEmail,
                subject: '【CodeChat】你的邮箱已成功解绑',
                html: renderSecurityEmailHtml({
                    name: unboundNick,
                    title: '邮箱已解绑',
                    detail: '你绑定的邮箱 ' + unboundEmail + ' 已成功从 CodeChat 解绑。此后你将不再收到协作者邀请、安全提醒等邮件通知。如果这不是你本人操作，请尽快重新绑定邮箱并联系管理员。',
                    time: new Date().toLocaleString('zh-CN')
                })
            }, 'unbind').catch(function(err) {
                console.error('[MAIL] 解绑确认邮件发送失败（已入队重试）:', err.message);
            });
        }
    } catch (e) { console.error('[MAIL] 解绑确认邮件异常:', e.message); }
    u.email = undefined;
    u.emailVerified = false;
    u.emailVerifiedAt = undefined;
    _writeUsersDeferred(users);
    delete _userCache[String(userId)]; // 清缓存，让下次 fetchUser 拿到最新邮箱状态
    console.log('[EMAIL] 🔓 邮箱已解绑 userId=' + userId);
    res.json({ success: true, msg: '邮箱已解绑' });
});

// POST /api/codemao/email/invite-notify —— 场景#1：显式邀请/加入协作通知
// body: { toUserId, inviterName, inviterAvatar, projectTitle, projectLink, type }
//   type='invite'（默认）：X 邀请你加入协作；type='join'：X 申请加入你的协作（通知作者）
app.post('/api/codemao/email/invite-notify', (req, res) => {
    const { toUserId, inviterName, inviterAvatar, projectTitle, projectLink, type } = req.body || {};
    if (!toUserId) return res.status(400).json({ success: false, msg: '缺少接收用户 ID' });
    if (!projectTitle) return res.status(400).json({ success: false, msg: '缺少项目标题' });
    var isJoin = type === 'join';
    var mailSubject = isJoin
        ? '【CodeChat】有人申请加入你的协作《' + projectTitle + '》'
        : '【CodeChat】' + (inviterName || '一位协作者') + ' 邀请你加入协作《' + projectTitle + '》';
    sendEmailToUser(String(toUserId), mailSubject, function(r, siteUrl) {
        return renderInviteEmailHtml({
            name: r.name, inviterName: inviterName || '一位协作者',
            inviterAvatar: inviterAvatar || '', projectTitle: projectTitle,
            projectLink: projectLink || '', siteUrl: siteUrl, type: type || 'invite'
        });
    }, 'join').then(function() {
        res.json({ success: true, msg: '邀请通知已发送' });
    }).catch(function(err) {
        res.status(500).json({ success: false, msg: '发送失败: ' + err.message });
    });
});

// POST /api/codemao/email/security-alert —— 场景#5：通用安全提醒（异地登录/密码变更等，备用）
// body: { userId, title, detail }
app.post('/api/codemao/email/security-alert', (req, res) => {
    const { userId, title, detail } = req.body || {};
    if (!userId) return res.status(400).json({ success: false, msg: '缺少用户 ID' });
    if (!title) return res.status(400).json({ success: false, msg: '缺少提醒标题' });
    // ★ 2026-09-14 安全：来源白名单 + 限流（防被当邮件轰炸器）
    if (!_reqOriginOk(req)) return res.status(403).json({ success: false, msg: '无权操作' });
    if (!rateLimit('mail_sec_' + userId, 5, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '发送太频繁' });
    sendEmailToUser(String(userId), '【CodeChat】安全提醒：' + title, function(r, siteUrl) {
        return renderSecurityEmailHtml({
            name: r.name, title: title, detail: detail || '',
            time: new Date().toLocaleString('zh-CN'), siteUrl: siteUrl
        });
    }, 'security').then(function() {
        res.json({ success: true, msg: '安全提醒已发送' });
    }).catch(function(err) {
        res.status(500).json({ success: false, msg: '发送失败: ' + err.message });
    });
});

// POST /api/codemao/email/preferences —— 用户邮件通知偏好（扩展 popup 同步）
app.post('/api/codemao/email/preferences', (req, res) => {
    const { userId, prefs } = req.body || {};
    if (!userId) return res.status(400).json({ success: false, msg: '缺少用户 ID' });
    if (!prefs || typeof prefs !== 'object') return res.status(400).json({ success: false, msg: '缺少偏好数据' });

    var users = _readUsersCached();
    if (!Array.isArray(users)) users = [];
    var u = users.find(function(x) { return _ccUidEq(x.id, userId); });
    if (!u) return res.json({ success: false, msg: '用户不存在' });

    // 只接受已知的偏好 key，忽略非法字段
    var validKeys = ['join', 'apply', 'security'];
    if (!u.emailPrefs) u.emailPrefs = {};
    for (var i = 0; i < validKeys.length; i++) {
        var k = validKeys[i];
        if (typeof prefs[k] === 'boolean') u.emailPrefs[k] = prefs[k];
    }
    _writeUsersDeferred(users);
    console.log('[EMAIL-PREFS] 用户', userId, '偏好更新:', JSON.stringify(u.emailPrefs));
    res.json({ success: true, prefs: u.emailPrefs });
});

// GET /api/kitten4/recruitment/post-by-work/:workId —— 按 workId 查帖子（扩展加入前检查 joinMode 用）
app.get('/api/kitten4/recruitment/post-by-work/:workId', (req, res) => {
    var workId = req.params.workId;
    if (!workId) return res.status(400).json({ success: false, msg: '缺少 workId' });
    try {
        // ★ 2026-09-13：同一 workId 多张帖时取最新创建的那张（旧帖可能是 direct，会让扩展误判为直接加入）
        var hit = recruitPostLatestByWorkId(workId);
        if (hit) {
            var p = hit.post;
            return res.json({ success: true, post: { id: p.id, joinMode: p.joinMode || 'direct', authorId: p.authorId } });
        }
        res.json({ success: false, msg: '未找到该作品的招募帖' });
    } catch(e) { res.status(500).json({ success: false, msg: e.message }); }
});

// ===== 招募帖申请管理 API =====

// GET /api/kitten4/recruitment/my-applications —— 聚合作者所有帖子的待审申请（消息中心用，必须置于 :postId 路由之前）
app.get('/api/kitten4/recruitment/my-applications', (req, res) => {
    var { authorId } = req.query || {};
    if (!authorId) return res.status(400).json({ success: false, msg: '缺少作者 ID' });
    // ★ 2026-09-14 安全：申请列表属于作者私有数据 → 只能查自己
    if (!_reqSelf(req, authorId)) return res.status(403).json({ success: false, msg: '无权查看' });
    try {
        var files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
        var result = [];
        for (var i = 0; i < files.length; i++) {
            var p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, files[i]), 'utf8'));
            if (!_ccUidEq(p.authorId, authorId)) continue;   // ★ CC 层 v2：新旧 uid 都认
            // 只返回待处理申请（已处理/已撤回/已拒绝的从 applications 数组删除）
            var apps = (p.applications || []).filter(function(a) { return a.status === 'pending'; });
            apps.forEach(function(a) {
                result.push({
                    id: a.id,
                    postId: p.id,
                    postTitle: p.workName || '作品',
                    applicantId: a.applicantId,
                    applicantName: a.applicantName,
                    applicantAvatar: a.applicantAvatar,
                    status: a.status,
                    createdAt: a.createdAt
                });
            });
        }
        result.sort(function(a, b) { return b.createdAt - a.createdAt; });
        res.json({ success: true, applications: result, pendingCount: result.length });
    } catch(e) { res.status(500).json({ success: false, msg: e.message }); }
});

// GET /api/kitten4/recruitment/my-submissions —— 申请人视角：聚合「我」提交过的所有协作申请及状态
// 用于官网「我的申请」页：用户能看到自己申请了哪些作品、处于何种状态（待审批/已通过/已拒绝）
app.get('/api/kitten4/recruitment/my-submissions', (req, res) => {
    var { applicantId } = req.query || {};
    // ★ 2026-09-22：status 缺省时原代码 != 'all'，会走到 allList.filter(x => x.status === undefined) → 永远返回空数组；
    //   而 counts 是全量算的，于是出现「popup 显示 我的申请 1、列表却写『你还没有提交过协作申请』」。缺省一律当 all。
    var status = req.query.status || 'all';
    if (!applicantId) return res.status(400).json({ success: false, msg: '缺少 applicantId' });
    // ★ 2026-09-14 安全：只能看自己的提交记录
    if (!_reqSelf(req, applicantId)) return res.status(403).json({ success: false, msg: '无权查看' });
    if (status && ['all', 'pending', 'approved', 'rejected'].indexOf(status) === -1) status = 'all';
    try {
        var files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
        var allList = [];
        for (var i = 0; i < files.length; i++) {
            var p;
            try { p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, files[i]), 'utf8')); } catch (e) { continue; }
            var apps = (p.applications || []).filter(function(a) { return _ccUidEq(a.applicantId, applicantId); });
            apps.forEach(function(a) {
                allList.push({
                    id: a.id,
                    postId: p.id,
                    postTitle: p.workName || '作品',
                    postCover: _recruitCoverRef(p.coverImage),
                    authorId: p.authorId || '',
                    authorName: p.authorNickname || p.authorName || '',
                    status: a.status || 'pending',
                    appliedAt: a.createdAt || 0,
                    reviewedAt: a.reviewedAt || 0,
                    reason: a.reason || '',
                    // 已通过时附带「进入协作」链接：必须走我们的网关 email-join 端点（含 token + 服务器验证），
                    // 不能直连 kitten4（issue 反馈：所有进入协作按钮必须经过网关判断）
                    inviteUrl: (a.status === 'approved') ? ((_siteBase() || 'https://codechat.codemao.64mowan.top') + '/api/kitten4/recruitment/email-join/' + makeEmailJoinToken(p.id, String(applicantId))) : ''
                });
            });
        }
        // 按状态筛选（counts 必须基于全量 allList 计算，切 tab 时数字才不会归零）
        var result = (status === 'all') ? allList : allList.filter(function(x) { return x.status === status; });
        result.sort(function(a, b) { return (b.appliedAt || 0) - (a.appliedAt || 0); });
        res.json({
            success: true,
            submissions: result,
            total: result.length,
            counts: {
                all: allList.length,
                pending: allList.filter(function(x) { return x.status === 'pending'; }).length,
                approved: allList.filter(function(x) { return x.status === 'approved'; }).length,
                rejected: allList.filter(function(x) { return x.status === 'rejected'; }).length
            }
        });
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});

// GET /api/kitten4/recruitment/applications/:post  Id —— 获取某帖的所有申请记录（仅作者可调用）
app.get('/api/kitten4/recruitment/applications/:postId', (req, res) => {
    var postId = req.params.postId;
    var { authorId } = req.query || {};
    if (!authorId) return res.status(400).json({ success: false, msg: '缺少作者 ID' });

    try {
        var fp = path.join(RECRUIT_DIR, postId + '.json');
        if (!fs.existsSync(fp)) return res.json({ success: false, msg: '招募帖不存在' });
        var post = JSON.parse(fs.readFileSync(fp, 'utf8'));

        // 验证作者身份（★ CC 层 v2：新旧 uid 都认）
        if (!_ccUidEq(post.authorId, authorId)) return res.status(403).json({ success: false, msg: '只有作者可以查看申请' });

        var apps = post.applications || [];
        // 只返回基本信息，不暴露内部ID结构
        res.json({
            success: true,
            applications: apps.map(function(a) {
                return {
                    id: a.id,
                    applicantId: a.applicantId,
                    applicantName: a.applicantName,
                    applicantAvatar: a.applicantAvatar,
                    status: a.status,
                    createdAt: a.createdAt,
                    reviewedAt: a.reviewedAt
                };
            }),
            total: apps.length,
            pendingCount: apps.filter(function(a) { return a.status === 'pending'; }).length
        });
    } catch(e) { res.status(500).json({ success: false, msg: e.message }); }
});

// POST /api/kitten4/recruitment/applications/:postId/:appId/approve —— 审批通过
app.post('/api/kitten4/recruitment/applications/:postId/:appId/approve', (req, res) => {
    handleApplicationReview(req, res, 'approved');
});

// POST /api/kitten4/recruitment/applications/:postId/:appId/reject —— 拒绝申请
app.post('/api/kitten4/recruitment/applications/:postId/:appId/reject', (req, res) => {
    handleApplicationReview(req, res, 'rejected');
});

// ===== 邮件内直接审批：带签名 token 的免登录 GET 接口 =====
// token 由 postId+appId+action 与服务端密钥签名，防止篡改/越权
function _reviewTokenSecret() {
    // 复用邮件配置中的 user 字段作为签名盐（稳定且唯一）
    var cfg = loadMailConfig() || {};
    return 'cm_recruit_review_' + (cfg.user || 'codechat') + '_' + (cfg.host || '64mowan');
}
function makeReviewToken(postId, appId, action) {
    var crypto = require('crypto');
    var raw = postId + '|' + appId + '|' + action + '|' + _reviewTokenSecret();
    return crypto.createHash('sha256').update(raw).digest('hex').substr(0, 24);
}
function checkReviewToken(postId, appId, action, token) {
    if (!token) return false;
    return token === makeReviewToken(postId, appId, action);
}

// ===== 邮件「进入协作」签名 token（24小时有效）=====
function _emailJoinSecret() {
    var cfg = loadMailConfig() || {};
    return 'cm_email_join_' + (cfg.user || 'codechat') + '_' + (cfg.host || '64mowan');
}
// 生成邮件加入 token（含时间戳，24h 有效）
// ★ 2026-09-12：token 只绑 postId + userId，**不再绑 inviteCode**。
//   原因：作者可在 kitten4 手动重新生成邀请码，旧码立刻作废；若 token 绑码，
//   则换码后所有已发出的「进入协作」链接全部失效（招募帖反查失败 / 加入报「协作码不存在或者失效」）。
//   现在改为加入时读取服务器当时保存的最新码，换码后旧链接依然可用。
function makeEmailJoinToken(postId, targetUserId) {
    // token = base64( postId | userId | expiry_timestamp | hmac )
    var expiry = Date.now() + 24 * 60 * 60 * 1000; // 24 小时
    var raw = postId + '|' + targetUserId + '|' + expiry;
    var hmac = crypto.createHmac('sha256', _emailJoinSecret()).update(raw).digest('hex').substr(0, 20);
    return Buffer.from(raw + '|' + hmac).toString('base64url');
}
// 判断邀请链接 token 首段是 postId 还是（旧格式的）inviteCode
// postId 形如 1789196965131_9hko89（旧）或 egMGwcLD（wr54 起 8 位纯字母短 ID）；
// 旧邀请码是 Kitten4 协作码，字符集 [A-Za-z0-9_-]{1,64}、长度不固定 → 光看格式分不清，
// 必须叠加「存在性判定」（见 _recruitPostFileExists）。
function _isRecruitPostId(s) {
    s = String(s || '');
    return /^[0-9]{10,}_[A-Za-z0-9]{4,}$/.test(s) || /^[A-Za-z]{8}$/.test(s);
}
// ★ wr61：token 首段是否对应一个真实存在的招募帖文件。
//   邀请码字符集与 8 位短 ID 有重叠可能，格式判定不可靠，直接查文件最稳。
//   注意：本函数只在请求处理期调用，此时 RECRUIT_DIR（模块级 const）已初始化。
function _recruitPostFileExists(id) {
    if (!id || !/^[A-Za-z0-9_-]{1,64}$/.test(String(id))) return false;
    try { return fs.existsSync(path.join(RECRUIT_DIR, String(id) + '.json')); } catch (e) { return false; }
}
// 验证邮件加入 token（含单次使用检查）
function checkEmailJoinToken(token) {
    try {
        // ★ 单次使用检查：已用过的 token 直接拒绝
        if (isEmailJoinTokenUsed(token)) {
            console.log('[EMAIL-JOIN] ⚠️ token 已被使用过，拒绝重放');
            return null;
        }
        var decoded = Buffer.from(token, 'base64url').toString('utf8');
        var parts = decoded.split('|');
        if (parts.length !== 4) return null;
        var ref = parts[0], userId = parts[1], expiry = parseInt(parts[2], 10), sig = parts[3];
        if (isNaN(expiry) || Date.now() > expiry) return null; // 过期
        var raw = ref + '|' + userId + '|' + expiry;
        var expected = crypto.createHmac('sha256', _emailJoinSecret()).update(raw).digest('hex').substr(0, 20);
        if (sig !== expected) return null; // 篡改
        // 新格式：首段是 postId；旧格式（24h 内仍在流通）：首段是 inviteCode，按码反查兼容
        // ★ wr61：wr54 起帖子 ID 改为 8 位纯字母，旧正则只认「时间戳_随机」，
        //   导致新帖 token 被误判成邀请码 → 反查无果 → 404「招募帖不存在」。
        //   现改为「存在性判定」：直查文件命中即 postId，否则才按 inviteCode 反查。
        if (_isRecruitPostId(ref) || _recruitPostFileExists(ref)) {
            return { postId: ref, inviteCode: null, userId: userId, validUntil: new Date(expiry).toISOString() };
        }
        return { postId: null, inviteCode: ref, userId: userId, validUntil: new Date(expiry).toISOString() };
    } catch(e) { return null; }
}

// ===== Share-Join 公开分享放行体系（与私密申请制 email-join 并行）=====
// share_token 记录存 codemao_data/share_joins.json；ticket 一次性 30s 存内存
const _shareTickets = new Map(); // ticket -> { shareToken, inviteCode, workId, workName, expiresAt, used }
// ★ 2026-09-12：作者校验缓存（让重复的生成/作废秒回，不再每次跑 works API / users API）
const _sjWorksAuthorCache = new Map(); // workId -> { uid, at }（公开数据，10 分钟）
const _sjCookieUidCache = new Map();   // sha1(cookie) -> { uid, at }（仅内存，5 分钟）

// ★ 消耗 share ticket（只在“确认真正加入成功”时调用）：名额 +1 + 通知作者。
//   未登录/网络错误/邀请码失效等失败情况永远不会走到这里 → 不计数、不发通知。
function _consumeShareTicket(ticket, joiner) {
    var st = _shareTickets.get(ticket);
    if (!st || st.used || Date.now() > st.expiresAt) {
        console.log('[SHARE-JOIN] ⚠️ 确认时 ticket 无效/已用/过期');
        return { success: false, msg: 'ticket 无效或已使用' };
    }
    var slist = readData('share_joins');
    var srec = slist.find(function(r){ return r.token === st.shareToken; });
    if (!srec || srec.revoked || Date.now() > srec.expiresAt || srec.usedCount >= srec.maxCount) {
        console.log('[SHARE-JOIN] ⚠️ 确认时分享链接已失效/满员');
        return { success: false, msg: '分享链接已失效或已达人数上限' };
    }
    st.used = true;               // 确认成功才真正消耗（一次性）
    _shareTickets.delete(ticket);
    srec.usedCount += 1;
    writeData('share_joins', slist);
    console.log('[SHARE-JOIN] ✅ 确认加入成功: share=' + st.shareToken.slice(0, 8) + '... 已用 ' + srec.usedCount + '/' + srec.maxCount);
    var _jn = (joiner && joiner.nickname) ? String(joiner.nickname) : '';
    var _ja = (joiner && joiner.avatar) ? String(joiner.avatar) : '';
    var _remaining = Math.max(0, (srec.maxCount || 0) - srec.usedCount);
    var _workName = srec.workName || '作品';
    // (a) 有人加入 → 通知作者（邮件）
    try {
        sendEmailToUser(srec.authorId,
            _jn ? ('【CodeChat】' + _jn + ' 通过分享链接加入了《' + _workName + '》') : ('【CodeChat】有人通过分享链接加入了《' + _workName + '》'),
            function(r, s) {
                return renderShareJoinEventEmailHtml({ name: r.name, type: 'joined', workName: _workName, joinerName: _jn, joinerAvatar: _ja, usedCount: srec.usedCount, maxCount: srec.maxCount, remaining: _remaining, projectLink: s + '/recruit/' + srec.postId, siteUrl: s });
            }, 'notify'
        ).then(function(){ console.log('[SHARE-JOIN] 进入通知邮件已发送'); })
         .catch(function(e){ console.log('[SHARE-JOIN] 进入通知邮件失败:', e.message); });
    } catch (e) {}
    // (a2) 有人加入 → 站内通知（消息中心，插件与官网都能看到）
    try {
        var _b = _siteBase() || 'https://codechat.codemao.64mowan.top';
        addNotification({
            toUserId: String(srec.authorId),
            type: 'share_join',
            postId: srec.postId,
            postTitle: _workName,
            joinerId: (joiner && joiner.id) ? String(joiner.id) : '',
            joinerName: _jn,
            joinerAvatar: _ja,
            usedCount: srec.usedCount,
            maxCount: srec.maxCount,
            remaining: _remaining,
            postLink: _b + '/recruit/' + srec.postId,
            createdAt: Date.now()
        });
        console.log('[SHARE-JOIN] 📨 站内通知已写入: ' + srec.authorId + ' joiner=' + (_jn || '(未识别)'));
    } catch (e) { console.log('[SHARE-JOIN] 站内通知写入失败:', e.message); }
    // (b) 仅剩 1 个名额 → 通知作者（一次性，避免重复）
    if (srec.maxCount > 1 && srec.usedCount === srec.maxCount - 1 && !srec.almostFullNotified) {
        srec.almostFullNotified = true;
        writeData('share_joins', slist);
        try {
            sendEmailToUser(srec.authorId,
                '【CodeChat】分享链接《' + (srec.workName || '作品') + '》仅剩 1 个名额',
                function(r, s) {
                    return renderShareJoinEventEmailHtml({ name: r.name, type: 'almostFull', workName: srec.workName || '作品', usedCount: srec.usedCount, maxCount: srec.maxCount, projectLink: s + '/recruit/' + srec.postId, siteUrl: s });
                }, 'notify'
            ).then(function(){ console.log('[SHARE-JOIN] 满员预警邮件已发送'); })
             .catch(function(e){ console.log('[SHARE-JOIN] 满员预警邮件失败:', e.message); });
        } catch (e) {}
    }
    return { success: true, usedCount: srec.usedCount, maxCount: srec.maxCount };
}

// ★ 2026-09-13：分享/邮件链接的邀请码必须“点击时现取”。
//   旧实现把生成链接那一刻的邀请码快照（share_joins.inviteCode）一直用到底，
//   作者在 kitten4 手动重新生成邀请码后，快照立即变废码 → 链接报「邀请码不存在或者失效」。
//   这里按 postId 读帖子当前的 inviteCode；帖子没了/无码才回退到快照。
function _currentInviteInfo(postId, fallbackCode, fallbackWorkId, fallbackWorkName) {
    var out = { code: fallbackCode || '', workId: fallbackWorkId || '', workName: fallbackWorkName || '' };
    try {
        var _id = safeFile(postId);
        if (!_id) return out;
        var _fp = safeJoin(RECRUIT_DIR, _id + '.json');
        if (!_fp || !fs.existsSync(_fp)) return out;
        var _p = JSON.parse(fs.readFileSync(_fp, 'utf8'));
        if (_p) {
            if (_p.inviteCode) out.code = _p.inviteCode;
            if (_p.workId) out.workId = _p.workId;
            if (_p.workName) out.workName = _p.workName;
        }
    } catch (e) {}
    return out;
}

function shareFailHtml(msg) {
    return '<!DOCTYPE html><html><head><meta charset="utf-8"><title>链接不可用</title></head><body style="font-family:sans-serif;display:flex;align-items:center;justify-content:center;height:100vh;background:#f5f7fa;color:#333;text-align:center;padding:20px;margin:0"><div><svg width="56" height="56" viewBox="0 0 24 24" fill="none" stroke="#f59e0b" stroke-width="1.8" stroke-linecap="round" style="margin-bottom:16px"><circle cx="12" cy="12" r="9"/><path d="M12 7v5l3 2"/></svg><h2>链接已失效 / 无权访问</h2><p style="color:#666;margin-top:8px">' + escHtml(msg) + '<br>请联系招募帖作者获取新的分享链接。</p></div></body></html>';
}

// 过渡页：品牌化流程展示 + 隐藏 iframe 执行加入 + 3.5s 跳转干净作品页 + 浏览器提示
function buildJoinTransitionHtml(inviteCode, workId, workName, shareToken, postId, joinKind) {
    var _k4Invite = 'https://kitten4.codemao.cn/?invite_code=' + encodeURIComponent(inviteCode || '');
    var _k4Work = 'https://kitten4.codemao.cn/#' + encodeURIComponent(String(workId || ''));
    var _name = escHtml(workName || '作品');
    var _kind = (joinKind === 'share' || joinKind === 'email') ? joinKind : '';
    // ★ 2026-09-12 改造（用户要求）：
    //   1) 不再“打开页面就算加入”——只有插件确认“真正加入成功”才回调 /join-confirm 消耗凭据（分享名额 +1 / 邮件链接作废）并发通知；
    //      未登录编程猫、网络错误、邀请码失效等情况：不发邮件、不发站内通知、不增加加入人数。
    //   2) 失败时页面给「重试」按钮：用户登录编程猫后点一下即可继续，不必重新申请或重新要链接（链接在有效期内保持可用）。
    //   3) 地址栏绝不出现 invite_code。
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="referrer" content="no-referrer"><title>正在进入协作</title>' +
        '<style>body{margin:0;font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif;background:#0f172a;color:#e2e8f0;height:100vh;display:flex;align-items:center;justify-content:center;-webkit-font-smoothing:antialiased;}.wrap{text-align:center;max-width:560px;padding:0 20px;}.spin{width:46px;height:46px;border:3px solid rgba(94,234,212,.16);border-top-color:#5eead4;border-radius:50%;margin:0 auto 20px;animation:spin .9s linear infinite;}@keyframes spin{to{transform:rotate(360deg)}}.t{font-size:16px;font-weight:600;color:#f1f5f9;}.s{font-size:12.5px;color:#94a3b8;margin-top:10px;line-height:1.8;}.acts{margin-top:18px;display:none;gap:10px;justify-content:center;flex-wrap:wrap;}.ctip{width:100%;font-size:13.5px;color:#e2e8f0;line-height:1.8;margin-bottom:6px;}.ctip-s{font-size:12px;color:#94a3b8;}.btn{display:inline-block;padding:9px 22px;background:linear-gradient(135deg,#0ea5e9,#2dd4bf);color:#06222a;border:0;border-radius:10px;font-size:13.5px;font-weight:600;cursor:pointer;text-decoration:none;font-family:inherit;}.btn.ghost{background:transparent;color:#94a3b8;border:1px solid rgba(148,163,184,.45);}.f{font-size:11px;color:#64748b;margin-top:24px;}</style></head>' +
        '<body><a href="https://codechat.codemao.64mowan.top/security/#ch-transition" target="_blank" rel="noopener" title="为什么要经过过渡页？" style="position:fixed;top:14px;right:16px;z-index:10;display:inline-flex;align-items:center;justify-content:center;width:26px;height:26px;border-radius:50%;border:1px solid rgba(148,163,184,.4);color:#94a3b8;font-size:.8rem;font-weight:700;text-decoration:none;background:rgba(15,23,42,.65);">?</a>' +
        '<div class="wrap"><div class="spin" id="sj-spin"></div><div class="t" id="sj-title">正在加入《' + _name + '》协作</div><div class="s" id="sj-sub">即将跳转到作品页面，请稍候...</div>' +
        '<div class="acts" id="sj-acts"><button class="btn" id="sj-retry">重试</button><a class="btn ghost" id="sj-open" href="' + _k4Work + '" target="_blank" rel="noopener">打开作品页</a></div>' +
        '<div class="acts" id="sj-confirm"><div class="ctip">是否加入《' + _name + '》的协作？<br><span class="ctip-s">请确保编程猫社区（codemao.cn）已登录</span></div><button class="btn" id="sj-go">加入协作</button><a class="btn ghost" id="sj-open2" href="' + _k4Work + '" target="_blank" rel="noopener">打开作品页</a></div>' +
        '<div class="f">CodeChat · 协作者招募</div></div>' +
        // ★ 2026-09-12：移除隐藏 iframe。它会把整个 kitten4 编辑器（实测 ~15MB / 79 个请求）拉进后台，
        // 抢带宽、拖慢页面、还会自己发一次 add-collaborator（未登录直接 422）。
        // 加入现在要么走插件（用本人登录态调 socketcoll），要么用户点「加入协作」跳原生邀请链接，都不需要这个 iframe。
        '<script>' +
        'var _SHARE_MARK=' + jsStr(shareToken ? ('share_join_used_' + String(shareToken).replace(/[^A-Za-z0-9_-]/g, '')) : '') + ';' +
        'function _markShareUsed(){if(!_SHARE_MARK)return;try{localStorage.setItem(_SHARE_MARK,"1");}catch(e){}}' +
        'var _JOIN_KIND=' + jsStr(_kind) + ';' +
        'var _K4INVITE=' + jsStr(_k4Invite) + ';' +
        'var _K4WORK=' + jsStr(_k4Work) + ';' +
        'var _NAME=' + jsStr(workName || '作品') + ';' +
        'var _TOKEN="";try{var _p=location.pathname.split("/");_TOKEN=_p[_p.length-1]||"";}catch(e){}' +
        'var _jdone=false,_gotResult=false,_extProbed=false,_jatt=0;' +
        // 只有确认“真正加入成功”才回调服务端消耗凭据（失败绝不计数、绝不发通知）
        'function _confirmJoin(u){if(!_JOIN_KIND||!_TOKEN)return;var _b={kind:_JOIN_KIND,token:_TOKEN};if(u&&u.id)_b.joinedUser={id:String(u.id),nickname:u.nickname||"",avatar:u.avatar||""};try{fetch("/api/kitten4/recruitment/join-confirm",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(_b),keepalive:true}).catch(function(){});}catch(e){}}' +
        'function _navWork(){if(_jdone)return;_jdone=true;try{location.replace(_K4WORK);}catch(e){}}' +
        'function _navNative(){if(_jdone)return;_jdone=true;try{location.replace(_K4INVITE);}catch(e){}}' +
        'function _el(id){return document.getElementById(id);}' +
        'function _working(){var sp=_el("sj-spin");if(sp)sp.style.display="";var t=_el("sj-title");if(t){t.textContent="正在加入《"+_NAME+"》协作";t.style.color="#f1f5f9";}var s=_el("sj-sub");if(s)s.textContent="即将跳转到作品页面，请稍候...";var a=_el("sj-acts");if(a)a.style.display="none";var c=_el("sj-confirm");if(c)c.style.display="none";}' +
        'function _showConfirm(){var sp=_el("sj-spin");if(sp)sp.style.display="none";var t=_el("sj-title");if(t){t.textContent="是否加入《"+_NAME+"》的协作？";t.style.color="#f1f5f9";}var s=_el("sj-sub");if(s)s.textContent="";var a=_el("sj-acts");if(a)a.style.display="none";var c=_el("sj-confirm");if(c)c.style.display="flex";}' +
        'function _joinNow(){if(_jdone)return;_markShareUsed();_confirmJoin(null);_navNative();}' +
        'function _fail(msg,hint){if(_jdone)return;_jdone=true;_gotResult=true;var sp=_el("sj-spin");if(sp)sp.style.display="none";var t=_el("sj-title");if(t){t.textContent="未能加入协作";t.style.color="#fca5a5";}var s=_el("sj-sub");if(s)s.textContent=(msg||"加入失败，请稍后重试")+(hint?(" "+hint):"");var a=_el("sj-acts");if(a)a.style.display="flex";}' +
        'function _tryJoin(){if(_gotResult||_jdone)return;try{window.postMessage({type:"CODECHAT_JOIN_BY_CODE",inviteCode:' + jsStr(inviteCode || '') + ',workId:' + jsStr(String(workId || '')) + ',postId:' + jsStr(String(postId || '')) + '},"*");}catch(e){}_jatt++;if(_jatt===1)setTimeout(_tryJoin,3500);}' +
        'function _probe(){try{window.postMessage({type:"CODECHAT_EXT_PING"},"*");}catch(e){}}' +
        'function _runExtFlow(){if(_jdone||_gotResult)return;if(!_extProbed){_showConfirm();return;}_tryJoin();setTimeout(function(){if(!_jdone&&!_gotResult)_showConfirm();},15000);}' +
        'function _retry(){_gotResult=false;_jdone=false;_extProbed=false;_jatt=0;_working();_probe();setTimeout(_probe,250);setTimeout(_runExtFlow,500);}' +
        'window.addEventListener("message",function(e){' +
        'if(e.data&&e.data.type==="CODECHAT_EXT_PONG"){_extProbed=true;}' +
        'if(e.data&&e.data.type==="CODECHAT_JOIN_BY_CODE_RESULT"&&e.data.result){_extProbed=true;_gotResult=true;if(e.data.result.success){var _r=e.data.result;_markShareUsed();_confirmJoin({id:_r.uid,nickname:_r.nickname,avatar:_r.avatar});_navWork();}else{var m=String(e.data.result.msg||"");var h=/过期|失效|不存在|错误|expired|invalid/i.test(m)?"邀请码可能已过期：先让作者打开一次编程猫（插件会自动刷新邀请码），然后点「重试」；也可点「打开作品页」用招募帖的「加入协作」进入。":((/登录|login/i.test(m))?"请先在浏览器登录编程猫账号（codemao.cn），然后点「重试」。":"请点「重试」，或稍后再试。");_fail(m,h);}}});' +
        'var _rb=_el("sj-retry");if(_rb)_rb.onclick=_retry;' +
        'var _go=_el("sj-go");if(_go)_go.onclick=_joinNow;' +
        '_probe();setTimeout(_probe,250);' +
        'setTimeout(_runExtFlow,500);' +
        '</script>' +
        '</body></html>';
}

// 读取请求中携带的 CodeChat 登录 cookie（.64mowan.top 域，SPA 同源请求会自动带上）
// ★ 2026-09-16：优先认签名票据；没有合法票据时才回退明文 uid（过渡期）
function _readCodechatUid(req) {
    try {
        var _t = _readAuthToken(req);
        if (_t) { var _s = _verifySession(_t); if (_s) return _ccNormalizeUid(_s.uid); }   // ★ CC 层 v2：归一 ccUid
    } catch (e) {}
    var m = (req.headers.cookie || '').match(/(?:^|;\s*)codechat_uid=([^;]+)/);
    return m ? _ccNormalizeUid(decodeURIComponent(m[1])) : null;
}

// ★ 四重作者校验（生成/作废分享链接强制使用）：①③CodeChat uid===作者（弱校验，cookie=作者即可）
//   ②④编程猫登录态===作者。优化顺序：插件已在编程猫页面用真实登录态确认过 verifiedUid → 直接信任（零网络请求、秒过）；
//   无 verifiedUid（抓包/无插件）才走 cookie→web/users/details、works API 慢路径。任一不过 → ok:false
async function _verifyShareAuthor(req, post) {
    // ★ 2026-09-14 安全：身份只认「服务端可验证的凭证」——
    //   ① CodeChat cookie（.64mowan.top 域，第三方站点/构造请求拿不到）；不再信任 body 里的 codechatUid/verifiedUid 自报值。
    var ccUid = _readCodechatUid(req);
    // ★ 2026-11-04：authorId 迁移前后分别是编程猫 uid / ccUid → 严格比较会误拒作者
    if (!ccUid || ccUid === 'undefined' || !_ccUidEq(ccUid, post.authorId)) {
        return { ok: false, code: 403, msg: 'CodeChat 登录态与作品作者不一致，无法执行该操作' };
    }
    // ② 编程猫真实登录态（cookie → 官方 web/users/details）或作品作者信息校验，二选一通过才算作者
    var cookie = String((req.body || {}).cookie || '').trim();
    var cmUid = '';
    var _wid = String(post.workId || '');
    var _chash = cookie ? crypto.createHash('sha1').update(cookie).digest('hex').substr(0, 16) : '';
    // 缓存命中（先 works 作者缓存，再 cookie→uid 缓存）→ 直接跳过网络请求
    (function() {
        var wc = _sjWorksAuthorCache.get(_wid);
        if (wc && Date.now() - wc.at < 10 * 60 * 1000) { cmUid = wc.uid; return; }
        if (_chash) {
            var cc2 = _sjCookieUidCache.get(_chash);
            if (cc2 && Date.now() - cc2.at < 5 * 60 * 1000) cmUid = cc2.uid;
        }
    })();
    // 慢路径① 编程猫 cookie 可用 → 官方登录态校验（web/users/details）
    if (!cmUid && cookie) {
        try {
            var ctl = new AbortController(); var tid = setTimeout(function(){ ctl.abort(); }, 1500);
            var ur = await fetch('https://api.codemao.cn/web/users/details', { headers: { 'Cookie': cookie, 'User-Agent': 'Mozilla/5.0' }, signal: ctl.signal });
            clearTimeout(tid);
            var uj = await ur.json();
            if (uj && uj.id) { cmUid = String(uj.id); if (_chash) _sjCookieUidCache.set(_chash, { uid: cmUid, at: Date.now() }); }
        } catch(e) { cmUid = ''; }
    }
    // 慢路径② cookie 拿不到或校验失败 → 作品真实作者权威校验（works API，无 cookie 依赖）
    if (!cmUid) {
        try {
            var ctl2 = new AbortController(); var tid2 = setTimeout(function(){ ctl2.abort(); }, 2000);
            var wr = await fetch('https://api.codemao.cn/creation-tools/v1/works/' + encodeURIComponent(post.workId || ''), {
                headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
                signal: ctl2.signal
            });
            clearTimeout(tid2);
            var wj = await wr.json();
            var wd = (wj && wj.data) ? wj.data : wj;
            if (wd) {
                if (wd.user_info && wd.user_info.id) cmUid = String(wd.user_info.id);
                else if (wd.author && wd.author.id) cmUid = String(wd.author.id);
                else if (wd.author_id) cmUid = String(wd.author_id);
            }
        } catch(e) { cmUid = ''; }
        if (cmUid) { _sjWorksAuthorCache.set(_wid, { uid: cmUid, at: Date.now() }); console.log('[SHARE-JOIN] ⚠️ 使用 works API 权威校验通过: work=' + post.workId + ' author=' + cmUid); }
    }
    // 慢路径③ 都没有 → verifiedUid 最后兜底（理论上走不到，因为②前已优先返回）
    if (!cmUid && vUid) cmUid = vUid;
    if (!cmUid || !_ccUidEq(cmUid, post.authorId)) {
        // ★ 2026-11-04：cmUid 是编程猫真实 uid，post.authorId 迁移后是 ccUid →
        //   旧代码严格不等 ⇒ 作者每次生成/使用分享链接都被 403 拒绝。改同人判定。
        return { ok: false, code: 403, msg: '编程猫登录态无效或不是你本人，请重新登录编程猫后重试' };
    }
    return { ok: true, ccUid: String(ccUid), cmUid: cmUid };
}

// 查看某帖的分享链接列表（作者专属，CodeChat cookie 校验即可——只读不创建权限）
app.get('/api/kitten4/recruitment/share-join/list', async (req, res) => {
    const postId = safeFile(req.query.postId);
    if (!postId) return res.status(400).json({ success: false, msg: '缺少 postId' });
    const fp = path.join(RECRUIT_DIR, String(postId) + '.json');
    let post = null;
    try { if (fs.existsSync(fp)) post = JSON.parse(fs.readFileSync(fp, 'utf8')); } catch(e) {}
    if (!post) return res.status(404).json({ success: false, msg: '招募帖不存在' });
    var ccUid = _readCodechatUid(req);
    if (!ccUid || !_ccUidEq(ccUid, post.authorId)) return res.status(403).json({ success: false, msg: '仅作者可查看分享链接' });
    const list = readData('share_joins').filter(function(r){ return r.postId === String(postId) && !r.revoked; });
    res.json({ success: true, links: list });
});

// 生成公开分享链接（四重作者校验，红线）
app.post('/api/kitten4/recruitment/share-join/generate', async (req, res) => {
    const { days, maxCount } = req.body || {};
    const postId = safeFile(req.body && req.body.postId);
    if (!postId) return res.status(400).json({ success: false, msg: '缺少 postId' });
    const fp = path.join(RECRUIT_DIR, String(postId) + '.json');
    let post = null;
    try { if (fs.existsSync(fp)) post = JSON.parse(fs.readFileSync(fp, 'utf8')); } catch(e) {}
    if (!post) return res.status(404).json({ success: false, msg: '招募帖不存在' });
    var auth = await _verifyShareAuthor(req, post);
    if (!auth.ok) return res.status(auth.code).json({ success: false, msg: auth.msg });
    if (post.joinMode === 'whitelist') return res.status(403).json({ success: false, msg: '白名单模式不支持公开分享链接' });
    if (!post.inviteCode) return res.status(400).json({ success: false, msg: '该招募帖尚未生成邀请码，请先在 Kitten4 开启协作后刷新帖子再试' });
    var d = parseInt(days, 10);
    if (isNaN(d) || d < 1 || d > 30) return res.status(400).json({ success: false, msg: '有效期需在 1~30 天之间' });
    var mc = parseInt(maxCount, 10);
    if (isNaN(mc) || mc < 1 || mc > 9) return res.status(400).json({ success: false, msg: '最大加入人数需在 1~9 之间（编程猫单作品协作者上限 10，扣除作者本人）' });
    var token = crypto.randomBytes(18).toString('base64url');
    var rec = {
        token: token,
        postId: String(post.id || postId),
        authorId: String(post.authorId),
        workId: String(post.workId || ''),
        inviteCode: post.inviteCode || '',
        workName: post.workName || '作品',
        days: d,
        expiresAt: Date.now() + d * 24 * 3600 * 1000,
        maxCount: mc,
        usedCount: 0,
        revoked: false,
        createdAt: Date.now()
    };
    var list = readData('share_joins');
    list.push(rec);
    writeData('share_joins', list);
    console.log('[SHARE-JOIN] ✅ 生成分享链接: post=' + rec.postId + ' 时效=' + d + '天 人数=' + mc + ' 作者=' + rec.authorId);
    var base = _siteBase();
    res.json({ success: true, link: base + '/api/kitten4/recruitment/share-join/' + token, record: rec });
});

// 作者手动作废分享链接（四重作者校验）
app.post('/api/kitten4/recruitment/share-join/revoke', async (req, res) => {
    const { token } = req.body || {};
    if (!token) return res.status(400).json({ success: false, msg: '缺少 token' });
    var list = readData('share_joins');
    var rec = list.find(function(r){ return r.token === token; });
    if (!rec) return res.status(404).json({ success: false, msg: '分享链接不存在' });
    const fp = path.join(RECRUIT_DIR, String(rec.postId) + '.json');
    let post = null;
    try { if (fs.existsSync(fp)) post = JSON.parse(fs.readFileSync(fp, 'utf8')); } catch(e) {}
    if (!post) return res.status(404).json({ success: false, msg: '招募帖不存在' });
    var auth = await _verifyShareAuthor(req, post);
    if (!auth.ok) return res.status(auth.code).json({ success: false, msg: auth.msg });
    rec.revoked = true;
    rec.revokedAt = Date.now();
    writeData('share_joins', list);
    console.log('[SHARE-JOIN] ❌ 作者手动作废: token=' + token + ' post=' + rec.postId);
    res.json({ success: true });
});

// ★ 第一层网关：Share-Join 公开分享入口。严格顺序校验，通过后生成一次性 30s ticket；
//   返回检查页：本地标记「此链接本浏览器已使用过」→ 直接拦截（同一浏览器只能用一次，不再重复 +1）；未用过 → 跳 email-join 消费 ticket
app.get('/api/kitten4/recruitment/share-join/:token', (req, res) => {
    var token = req.params.token;
    var list = readData('share_joins');
    var rec = list.find(function(r){ return r.token === token; });
    if (!rec) return res.status(410).send(shareFailHtml('链接不存在或已被删除'));
    if (rec.revoked) return res.status(410).send(shareFailHtml('链接已被作者手动停用'));
    if (Date.now() > rec.expiresAt) return res.status(410).send(shareFailHtml('链接已超过有效期'));
    if (rec.usedCount >= rec.maxCount) return res.status(403).send(shareFailHtml('链接已达到最大加入人数'));
    const fp = path.join(RECRUIT_DIR, String(rec.postId) + '.json');
    let post = null;
    try { if (fs.existsSync(fp)) post = JSON.parse(fs.readFileSync(fp, 'utf8')); } catch(e) {}
    if (!post || !_ccUidEq(post.authorId, rec.authorId)) return res.status(410).send(shareFailHtml('招募帖已删除或失效'));
    // 发一次性 ticket（★ 2026-09-12：有效期 30 秒 → 30 分钟。ticket 不再在“打开页面”时消耗，
    // 而是在“确认加入成功”时才消耗，所以需要给用户留出登录/重试的时间窗）
    var ticket = crypto.randomBytes(20).toString('base64url');
    // ★ 2026-09-13：用帖子「当前」的邀请码（作者换码后旧快照会作废）
    var _curCode = _currentInviteInfo(rec.postId, rec.inviteCode, rec.workId, rec.workName);
    _shareTickets.set(ticket, { shareToken: token, inviteCode: _curCode.code, workId: _curCode.workId || rec.workId, workName: _curCode.workName || rec.workName, postId: rec.postId, expiresAt: Date.now() + 30 * 60 * 1000, used: false });
    var now = Date.now();
    _shareTickets.forEach(function(v, k) { if (now > v.expiresAt) _shareTickets.delete(k); }); // 清理过期 ticket
    console.log('[SHARE-JOIN] 🎫 发放一次性 ticket: share=' + token.slice(0, 8) + '... post=' + rec.postId);
    // 返回检查页（本域 localStorage 标记防同浏览器重复使用）
    var _workUrl = 'https://kitten4.codemao.cn/#' + encodeURIComponent(String(rec.workId || ''));
    var _ticketUrl = '/api/kitten4/recruitment/email-join/' + ticket;
    res.send('<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="referrer" content="no-referrer"><title>正在进入协作</title>' +
        '<style>body{margin:0;font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif;background:#0f172a;color:#e2e8f0;height:100vh;display:flex;align-items:center;justify-content:center;-webkit-font-smoothing:antialiased;}.wrap{text-align:center;}.spin{width:46px;height:46px;border:3px solid rgba(94,234,212,.16);border-top-color:#5eead4;border-radius:50%;margin:0 auto 20px;animation:spin .9s linear infinite;}@keyframes spin{to{transform:rotate(360deg)}}.t{font-size:16px;font-weight:600;color:#f1f5f9;}.s{font-size:12.5px;color:#94a3b8;margin-top:10px;}.a{display:inline-block;margin-top:18px;padding:10px 22px;background:linear-gradient(135deg,#0ea5e9,#2dd4bf);color:#06222a;border-radius:10px;font-size:14px;font-weight:600;text-decoration:none;}</style></head>' +
        '<body><div class="wrap"><div class="spin" id="sj-spin"></div><div class="t" id="sj-title">正在校验分享链接...</div><div class="s" id="sj-sub"></div></div>' +
        '<script>' +
        'var _t=' + jsStr(token) + ';' +
        'var _used=false;try{_used=!!localStorage.getItem("share_join_used_"+_t);}catch(e){}' +
        'if(_used){' +
        'document.getElementById("sj-spin").style.display="none";' +
        'document.getElementById("sj-title").textContent="你已使用过此分享链接";' +
        'document.getElementById("sj-sub").textContent="同一浏览器只能使用一次，如需再次进入请使用下面的入口。";' +
        'var a=document.createElement("a");a.href=' + jsStr(_workUrl) + ';a.target="_blank";a.className="a";a.textContent="打开作品";document.querySelector(".wrap").appendChild(a);' +
        '}else{location.replace(' + jsStr(_ticketUrl) + ');}' +
        '</script></body></html>');
});

// ★ 「进入协作」链接不可用时的引导页（2026-09-12）
// 背景：邮件/消息中心里的「进入协作」链接是一次性的（打开即作废）。链接一旦失效（过期/被重放/码已换/被移出），
// 用户不该卡死——直接指路到招募帖，让他点「加入协作」重新进入。该按钮走登录态校验，链接本身不可复用，公开指路是安全的。
function joinLinkGuideHtml(postId, title, descHtml) {
    var base = _siteBase() || 'https://codechat.codemao.64mowan.top';
    var postUrl = postId ? (base + '/recruit/' + encodeURIComponent(postId)) : base;
    var btnText = postId ? '打开招募帖 · 点「加入协作」' : '前往 CodeChat 官网';
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="referrer" content="no-referrer"><title>' + escHtml(title) + '</title>' +
        '<style>body{margin:0;font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif;background:#f5f7fa;color:#1e293b;min-height:100vh;display:flex;align-items:center;justify-content:center;padding:24px;-webkit-font-smoothing:antialiased}.card{max-width:470px;width:100%;background:#fff;border:1px solid #e2e8f0;border-radius:14px;padding:30px 24px;text-align:center;box-shadow:0 6px 24px rgba(15,23,42,.06)}h1{font-size:19px;margin:14px 0 10px}p{font-size:13.5px;line-height:1.85;color:#64748b;margin:0 0 20px}.btn{display:inline-block;padding:12px 24px;background:linear-gradient(135deg,#0ea5e9,#2dd4bf);color:#06222a;border-radius:10px;font-size:14px;font-weight:600;text-decoration:none}.sub{margin-top:16px;font-size:12px;color:#94a3b8;line-height:1.75}</style></head>' +
        '<body><div class="card"><svg width="54" height="54" viewBox="0 0 24 24" fill="none" stroke="#f59e0b" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><circle cx="12" cy="12" r="9"/><path d="M12 7v5l3 2"/></svg>' +
        '<h1>' + escHtml(title) + '</h1><p>' + descHtml + '</p>' +
        '<a class="btn" href="' + postUrl + '">' + btnText + '</a>' +
        '<div class="sub">「加入协作」会校验你的编程猫登录态，链接本身不可复用。<br>不会因为链接被转发而被别人抢走名额。</div>' +
        '</div></body></html>';
}

// ★ 2026-09-22：帖子的邀请码还没取到（作者发布时没拿到码）时提醒作者。
//   同一个帖子 10 分钟内只提醒一次，避免被反复点爆。
const _codeAskAt = new Map();
function _askAuthorForInviteCode(post) {
    try {
        var now = Date.now();
        var key = String(post.id);
        if (now - (_codeAskAt.get(key) || 0) < 10 * 60 * 1000) return;
        _codeAskAt.set(key, now);
        if (_codeAskAt.size > 2000) _codeAskAt.clear();
        addNotification({
            toUserId: String(post.authorId),
            type: 'invite_code_missing',
            postId: post.id,
            postTitle: post.workName || '作品',
            postLink: (_siteBase() || 'https://codechat.codemao.64mowan.top') + '/recruit/' + post.id,
            title: '有人想加入你的协作',
            body: '有人要加入《' + (post.workName || '作品') + '》，但你的邀请码还没取到，对方进不来。打开这个作品页（Kitten4 协作面板）会自动重新取码。',
            createdAt: Date.now()
        });
        console.log('[REC] ⚠️ 邀请码缺失，已提醒作者 ' + post.authorId + ' post=' + post.id);
    } catch (e) { console.log('[REC] 提醒作者失败: ' + e.message); }
}

// 邮件「进入协作」验证中间页（校验邀请码有效性 + 是否已通过 + 24h 有效期）
// ★ 恢复隐藏 invite_code 方案：校验通过 → 返回本站过渡页（隐藏 iframe 加载 kitten4 邀请链接执行加入，3.5s 后跳干净作品页）
app.get('/api/kitten4/recruitment/email-join/:token', (req, res) => {
    var token = req.params.token;
    var parsed = checkEmailJoinToken(token);
    if (!parsed) {
        // 非私密 token → 尝试 Share-Join 一次性 ticket（无合法 ticket → 410/403，不开放裸入口）
        var st = _shareTickets.get(token);
        if (!st || st.used || Date.now() > st.expiresAt) {
            // 区分：像私密 token 但已过期/被重放 → 410 私密文案；完全不是 → 403 share 文案
            var _refPostId = '';
            var _looksLikePrivate = false;
            try {
                var dec = Buffer.from(token, 'base64url').toString('utf8');
                var ps = dec.split('|');
                if (ps.length === 4 && /^[0-9a-f]{20}$/i.test(ps[3])) _looksLikePrivate = true;
                if (_looksLikePrivate && (_isRecruitPostId(ps[0]) || _recruitPostFileExists(ps[0]))) _refPostId = ps[0];
            } catch(e) {}
            if (_looksLikePrivate) {
                console.log('[EMAIL-JOIN] ❌ 私密 token 无效(过期/重放): ' + token.slice(0, 8) + '...');
                return res.status(410).send(joinLinkGuideHtml(_refPostId, '此链接已失效', '「进入协作」链接是一次性的（打开即作废），有效期 24 小时。<br>请打开下面的招募帖，点「加入协作」重新进入。'));
            }
            console.log('[SHARE-JOIN] ❌ email-join 无合法 ticket: ' + token.slice(0, 8) + '...');
            return res.status(403).send(shareFailHtml('链接无效或已过期，请重新打开分享链接'));
        }
        // 渲染前仍然校验分享记录（避免已作废/满员的链接继续打开页），但**不消耗、不计数**
        var slist = readData('share_joins');
        var srec = slist.find(function(r){ return r.token === st.shareToken; });
        if (!srec || srec.revoked || Date.now() > srec.expiresAt || srec.usedCount >= srec.maxCount) {
            console.log('[SHARE-JOIN] ❌ ticket 对应 share_token 已失效');
            return res.status(410).send(shareFailHtml('链接已失效或已达人数上限'));
        }
        console.log('[SHARE-JOIN] 🚪 渲染过渡页(未消耗、未计数): share=' + st.shareToken.slice(0, 8) + '...');
        // ★ 2026-09-13：渲染时再取一次帖子当前邀请码（ticket 可能已待了几分钟）
        var _curSt = _currentInviteInfo(st.postId, st.inviteCode, st.workId, st.workName);
        st.inviteCode = _curSt.code;
        return res.send(buildJoinTransitionHtml(_curSt.code, _curSt.workId || st.workId, _curSt.workName || st.workName, st.shareToken, st.postId, 'share'));
    }
    // 查找对应帖子：★ 新 token 直接带 postId（不再依赖邀请码，作者换码后旧链接照样可用）
    var post = null, fp = null;
    if (parsed.postId) {
        fp = path.join(RECRUIT_DIR, parsed.postId + '.json');
        try { if (fs.existsSync(fp)) post = JSON.parse(fs.readFileSync(fp, 'utf8')); } catch(e) { post = null; }
        if (post) console.log('[EMAIL-JOIN] 按 postId 命中帖子: ' + parsed.postId);
    } else {
        // 兼容旧 token（24h 内已发出的链接）：首段是邀请码，按码反查
        try {
            var files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
            for (var i = 0; i < files.length; i++) {
                var candidate = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, files[i]), 'utf8'));
                if (candidate.inviteCode === parsed.inviteCode) { post = candidate; fp = path.join(RECRUIT_DIR, files[i]); break; }
            }
        } catch(e) {}
        if (post) console.log('[EMAIL-JOIN] 旧 token 按邀请码命中帖子: ' + post.id);
    }
    if (!post) {
        return res.status(404).send('<!DOCTYPE html><html><head><meta charset="utf-8"><title>招募帖不存在</title></head><body style="font-family:sans-serif;display:flex;align-items:center;justify-content:center;height:100vh;background:#f5f7fa;color:#333;text-align:center;padding:20px"><div><svg width="56" height="56" viewBox="0 0 24 24" fill="none" stroke="#94a3b8" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="margin-bottom:16px"><path d="M7 3h7l5 5v13H7z"/><path d="M14 3v5h5"/><path d="M10 13h5M10 17h5"/></svg><h2>招募帖不存在</h2><p style="color:#666;margin-top:8px">该协作项目的招募帖已被删除或不存在。<br>请联系作者确认。</p></div></body></html>');
    }
    // ★ 2026-09-22：帖子还没取到邀请码 → 直接丢给 kitten4 只会拿到「inviteCode: 长度需要在1和16之间」这种看不懂的报错。
    //   这里提前拦住，并提醒作者刷新（作者端扩展收到通知会立刻重新取码）。
    if (!post.inviteCode) {
        _askAuthorForInviteCode(post);
        return res.status(409).send(joinLinkGuideHtml(post.id, '作者还没生成邀请码', '《' + escHtml(post.workName || '作品') + '》的邀请码还没取到，现在进不去协作。<br>最常见的原因是作者还没在 Kitten4 里给这个作品开启「协作」。<br>已经提醒作者，稍后点「重试」即可。'));
    }
    var uidStr = String(parsed.userId);
    // ★ 2026-11-04：名单可能同时有旧编程猫 uid 和 ccUid（迁移前数据）→ 同人判定
    if ((post.recruitedUsers || []).some(function(u) { return _ccUidEq(u, uidStr); })) {
        console.log('[EMAIL-JOIN] ✅ 放行(已通过审批): uid=' + uidStr + ' post=' + post.id);
        // ★ 2026-09-12：不再在渲染时 markEmailJoinTokenUsed —— 用户在“真正加入成功”后才会回调 /join-confirm 消耗链接。
        //   这样未登录/网络错误/邀请码失效时，链接不会被白白烧掉，用户点「重试」即可继续。
        return res.send(buildJoinTransitionHtml(post.inviteCode, post.workId, post.workName, null, post.id, 'email'));
    }
    if ((post.removedUsers || []).some(function(u) { return String(u) === uidStr; })) {
        console.log('[EMAIL-JOIN] ❌ 被拒绝: 用户已被作者移除 uid=' + uidStr + ' post=' + post.id);
        return res.status(403).send(joinLinkGuideHtml(post.id, '你已被移出此协作项目', '作者已将你从《' + escHtml(post.workName || '作品') + '》的协作者名单中移除。<br>如需重新加入，请打开招募帖点「加入协作」重新提交申请。'));
    }
    console.log('[EMAIL-JOIN] ❌ 链接无效: uid=' + uidStr + ' 不在 recruitedUsers 也不在 removedUsers');
    return res.status(410).send(joinLinkGuideHtml(post.id, '此链接已失效或无权限', '「进入协作」链接是一次性的（打开即作废）。<br>请打开下面的招募帖，点「加入协作」重新进入；若你尚未获得作者审批，请在招募帖里重新提交申请。'));
});

// POST /api/kitten4/recruitment/join-confirm —— 过渡页回调：只有“确认真正加入成功”才消耗凭据
// body: { kind: 'share' | 'email', token }
//   share → 消耗 share ticket（名额 +1 + 通知作者，仅成功时）
//   email → 标记私密 email-join 链接已用（一次性）
app.post('/api/kitten4/recruitment/join-confirm', (req, res) => {
    try {
        var kind = String((req.body && req.body.kind) || '');
        var token = String((req.body && req.body.token) || '');
        if (!token) return res.json({ success: false, msg: '缺少 token' });
        if (kind === 'email') {
            markEmailJoinTokenUsed(token);
            console.log('[JOIN-CONFIRM] ✅ email 链接已消耗（加入成功）');
            return res.json({ success: true });
        }
        if (kind === 'share') {
            var _ju = (req.body && req.body.joinedUser) || null;
            return res.json(_consumeShareTicket(token, _ju));
        }
        return res.json({ success: false, msg: '未知类型' });
    } catch (e) {
        console.log('[JOIN-CONFIRM] ❌ 异常: ' + e.message);
        return res.json({ success: false, msg: e.message });
    }
});

app.get('/api/kitten4/recruitment/email-action/:postId/:appId/:action', (req, res) => {
    var postId = req.params.postId, appId = req.params.appId, action = req.params.action;
    if (!['approve', 'reject'].includes(action)) return res.status(400).send(renderEmailActionResultHtml(false, '无效操作'));
    var token = req.query.token || '';
    if (!checkReviewToken(postId, appId, action, token)) return res.status(403).send(renderEmailActionResultHtml(false, '链接无效或已过期'));
    // 复用审批逻辑：先读取帖子获取 authorId（邮件 token 已验签，可信）
    var fp = path.join(RECRUIT_DIR, postId + '.json');
    var postForAuth = null;
    try { if (fs.existsSync(fp)) postForAuth = JSON.parse(fs.readFileSync(fp, 'utf8')); } catch(e) { console.log('[EMAIL-ACTION] 读取帖子失败:', e.message); }
    if (!postForAuth) {
        console.log('[EMAIL-ACTION] 帖子不存在 postId=' + postId);
        return res.status(404).send(renderEmailActionResultHtml(false, '该招募帖不存在或已被删除'));
    }
    var fakeReq = {
        params: { postId: postId, appId: appId },
        body: { authorId: postForAuth.authorId || null }
    };
    console.log('[EMAIL-ACTION] 审批请求 postId=' + postId + ' appId=' + appId + ' action=' + action + ' authorId=' + (postForAuth.authorId || 'NULL'));
    var done = false;
    var fakeRes = {
        status: function(code) {
            return { json: function(obj) { fakeRes.json(obj); } };  // 链式兼容
        },
        json: function(obj) {
            if (done) return; done = true;
            var ok = !!(obj && obj.success);
            res.send(renderEmailActionResultHtml(ok, ok ? (action === 'approve' ? '已同意该协作加入申请' : '已拒绝该协作加入申请') : (obj && obj.msg) || '处理失败'));
        }
    };
    handleApplicationReview(fakeReq, fakeRes, action === 'approve' ? 'approved' : 'rejected');
});

function renderEmailActionResultHtml(ok, msg) {
    var barColor = ok ? 'linear-gradient(135deg,#22c55e,#16a34a)' : 'linear-gradient(135deg,#ef4444,#dc2626)';
    var siteUrl = 'https://codechat.codemao.64mowan.top';
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"PingFang SC","Microsoft YaHei",sans-serif;background:#f5f7fa;margin:0;padding:40px 16px;color:#1a1a2e}' +
        '.card{max-width:420px;margin:0 auto;background:#fff;border-radius:14px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.08)}' +
        '.bar{height:6px;background:' + barColor + '}.body{padding:36px 28px;text-align:center}' +
        '.icon{width:56px;height:56px;border-radius:50%;margin:0 auto 18px;display:flex;align-items:center;justify-content:center;font-size:1.8rem;' + (ok ? 'background:#f0fdf4;color:#16a34a' : 'background:#fef2f2;color:#dc2626') + '}' +
        '.title{font-size:1.15rem;font-weight:700;margin-bottom:10px}.text{font-size:.9rem;color:#555;line-height:1.7;margin-bottom:22px}' +
        '.btn{display:inline-block;padding:10px 26px;border-radius:8px;background:#378ADD;color:#fff;text-decoration:none;font-size:.88rem;font-weight:600}' +
        '.footer{margin-top:18px;font-size:.74rem;color:#aaa}</style></head>' +
        '<body><div class="card"><div class="bar"></div><div class="body">' +
        '<div class="icon">' + (ok ? '<svg width="28" height="28" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"><path d="M5 13l4 4L19 7"/></svg>' : '<svg width="28" height="28" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"><path d="M6 6l12 12M18 6L6 18"/></svg>') + '</div>' +
        '<div class="title">' + (ok ? '操作成功' : '操作失败') + '</div>' +
        '<div class="text">' + escHtml(msg || '') + '</div>' +
        '<a class="btn" href="' + siteUrl + '/recruit/msgcenter" target="_blank">前往消息中心</a>' +
        '<div class="footer">CodeChat 协作招募 · 邮件快捷操作</div>' +
        '</div></div></body></html>';
}

// ===== 站内通知系统（持久化 + 拉取/已读）=====
// 用于：审批通过/拒绝后通知申请者、未来可扩展其他站内消息
function _siteBase() {
    var cfg = loadMailConfig() || {};
    return (cfg.siteUrl && String(cfg.siteUrl).trim()) || 'https://codechat.codemao.64mowan.top';
}
function addNotification(n) {
    try {
        var list = readData('notifications');
        if (!Array.isArray(list)) list = [];
        n.id = n.id || ('ntf_' + Date.now() + '_' + Math.random().toString(36).substr(2, 6));
        n.createdAt = n.createdAt || Date.now();
        n.read = false;
        list.push(n);
        // 控制体量，避免无限增长
        if (list.length > 5000) list = list.slice(list.length - 5000);
        writeData('notifications', list);
        return n;
    } catch (e) { console.log('[NOTI] add fail:', e.message); return null; }
}
function getNotificationsForUser(userId) {
    var list = readData('notifications');
    if (!Array.isArray(list)) return [];
    return list.filter(function (x) { return _ccUidEq(x.toUserId, userId); });
}

// GET /api/codemao/notifications?userId=xxx —— 拉取该用户通知（含未读数）
app.get('/api/codemao/notifications', function (req, res) {
    var userId = (req.query.userId || '').toString().trim();
    if (!userId) return res.status(400).json({ success: false, msg: '缺少 userId' });
    // ★ 2026-09-14 安全：只能拉自己的通知（阅列表/未读数也是隐私）；插件面板已改为带 cookie（credentials:'include'）
    if (!_reqSelf(req, userId)) return res.status(403).json({ success: false, msg: '无权查看' });
    // 插件/K4 面板跨源直连不带 cookie，不能强制身份闸（否则消息面板加载失败）
    var list = getNotificationsForUser(userId).slice().sort(function (a, b) { return b.createdAt - a.createdAt; });
    var unread = list.filter(function (x) { return !x.read; }).length;
    res.json({ success: true, notifications: list.slice(0, 50), unread: unread, total: list.length });
});

// POST /api/codemao/notifications/read —— 标记已读（ids 省略则全部已读）
app.post('/api/codemao/notifications/read', function (req, res) {
    var userId = (req.body && req.body.userId) || '';
    var ids = (req.body && req.body.ids) || null;
    if (!userId) return res.status(400).json({ success: false, msg: '缺少 userId' });
    if (!_reqSelf(req, userId)) return res.status(403).json({ success: false, msg: '无权操作' });
    var list = readData('notifications');
    if (!Array.isArray(list)) return res.json({ success: true, marked: 0 });
    var changed = 0;
    list.forEach(function (x) {
        if (_ccUidEq(x.toUserId, userId)) {
            var match = !ids || (Array.isArray(ids) && ids.indexOf(x.id) >= 0);
            if (match && !x.read) { x.read = true; changed++; }
        }
    });
    if (changed) writeData('notifications', list);
    res.json({ success: true, marked: changed });
});

// POST /api/codemao/notifications/pull —— 拉取通知（队列模式，节省存储）
// 客户端上线时调用：拉取该用户的所有通知 → 服务端只删除"已读且超过 7 天"的（保留未读/近期数据）
app.post('/api/codemao/notifications/pull', function (req, res) {
    var userId = (req.body && req.body.userId) || '';
    if (!userId) return res.status(400).json({ success: false, msg: '缺少 userId' });
    // ★ 2026-09-14 安全：只能拉自己的通知队列
    if (!_reqSelf(req, userId)) return res.status(403).json({ success: false, msg: '无权操作' });
    // 插件直连不带 cookie，不强制身份闸
    try {
        var list = readData('notifications');
        if (!Array.isArray(list)) return res.json({ success: true, notifications: [], deleted: 0 });
        var SEVEN_DAYS_MS = 7 * 24 * 60 * 60 * 1000;
        var now = Date.now();
        // 只删除"已读 + 超过 7 天"的通知（未读或近期数据保留）
        var toDelete = [];
        var toKeep = [];
        list.forEach(function (x) {
            if (_ccUidEq(x.toUserId, userId) && x.read && (now - x.createdAt > SEVEN_DAYS_MS)) {
                toDelete.push(x);
            } else {
                toKeep.push(x);
            }
        });
        var mine = list.filter(function (x) { return _ccUidEq(x.toUserId, userId); });
        if (toDelete.length) writeData('notifications', toKeep);
        // 按时间倒序返回
        mine.sort(function (a, b) { return b.createdAt - a.createdAt; });
        console.log('[NOTI] pull: userId=' + userId + ' 返回=' + mine.length + '条, 清理历史=' + toDelete.length + '条, 剩余=' + toKeep.length + '条');
        res.json({
            success: true,
            notifications: mine.slice(0, 100),
            total: mine.length,
            deleted: toDelete.length,
            remaining: toKeep.length
        });
    } catch (e) {
        console.error('[NOTI] pull error:', e.message);
        res.status(500).json({ success: false, msg: '服务器错误' });
    }
});

function handleApplicationReview(req, res, newStatus) {
    var postId = req.params.postId;
    var appId = req.params.appId;
    var { authorId } = req.body || {};

    if (!authorId) return res.status(400).json({ success: false, msg: '缺少作者 ID' });
    if (!['approved', 'rejected'].includes(newStatus)) return res.status(400).json({ success: false, msg: '无效的状态' });

    try {
        var fp = path.join(RECRUIT_DIR, postId + '.json');
        if (!fs.existsSync(fp)) return res.json({ success: false, msg: '招募帖不存在' });
        var post = JSON.parse(fs.readFileSync(fp, 'utf8'));
        if (!_ccUidEq(post.authorId, authorId)) return res.status(403).json({ success: false, msg: '只有作者可以审批' });

        if (!post.applications) post.applications = [];
        var app = post.applications.find(function(a) { return a.id === appId; });
        if (!app) return res.json({ success: false, msg: '申请记录不存在' });
        if (app.status !== 'pending') return res.json({ success: false, msg: '该申请已被处理' });

        // 更新状态
        app.status = newStatus;
        app.reviewedAt = Date.now();
        fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf8');
        console.log(`[REC] Application ${appId} -> ${newStatus} by ${authorId}`);

        var approved = (newStatus === 'approved');

        // 通知申请方
        var mailCfg = loadMailConfig();
        var siteUrl = mailCfg && mailCfg.siteUrl ? mailCfg.siteUrl : '';

        // 邮件「进入协作」走服务器验证端点（校验邀请码有效性 + 是否已通过 + 24h 有效期），不再直连 kitten4
        var _emailJoinToken = approved ? makeEmailJoinToken(post.id, String(app.applicantId)) : '';
        var _emailBase = _siteBase() || 'https://codechat.codemao.64mowan.top';

        sendEmailToUser(app.applicantId,
            '【CodeChat】' + (approved ? '加入申请已通过' : '加入申请未通过'),
            function(r, s) {
                return renderApprovalResultEmailHtml({
                    name: r.name,
                    projectTitle: post.workName || '作品',
                    authorName: post.authorName || ('用户' + post.authorId),
                    approved: approved,
                    inviteUrl: _emailJoinToken ? (_emailBase + '/api/kitten4/recruitment/email-join/' + _emailJoinToken) : '',
                    siteUrl: s
                });
            }, 'join'
        )        .then(function() { console.log('[MAIL] 审批结果已通知申请方', app.applicantId); })
         .catch(function(e) { console.log('[MAIL] 审批结果通知失败:', e.message); });

        // 站内通知申请者（无论邮件是否可达，保证对方知道审批结果 + 如何进协作）
        try {
            var base = _siteBase();
            // 站内通知也走验证端点（统一安全策略）
            var _notiJoinToken = approved ? makeEmailJoinToken(post.id, String(app.applicantId)) : '';
            var _notiBase = _siteBase() || 'https://codechat.codemao.64mowan.top';
            addNotification({
                toUserId: String(app.applicantId),
                type: approved ? 'recruit_approved' : 'recruit_rejected',
                postId: post.id,
                appId: app.id,
                postTitle: post.workName || '作品',
                authorName: post.authorName || ('用户' + post.authorId),
                inviteUrl: _notiJoinToken ? (_notiBase + '/api/kitten4/recruitment/email-join/' + _notiJoinToken) : '',
                postLink: base + '/recruit/' + post.id,
                createdAt: Date.now()
            });
            console.log('[NOTI] 申请者通知已写入:', app.applicantId, approved ? 'approved' : 'rejected');
        } catch (e) { console.log('[NOTI] applicant notify fail:', e.message); }

        // ★ 不再删除已处理的申请记录，保留在 applications 数组里（带 status 字段），
        //   申请人端的「我的申请」才能看到已通过/已拒绝的历史记录
        //   （早期版本会从数组里移除，导致处理过的申请直接从「我的申请」消失，issue 反馈）

        // 如果通过，同时标记为已招募 + 清除移除记录（重新接纳）
        if (approved) {
            if (!post.recruitedUsers) post.recruitedUsers = [];
            if (!post.recruitedUsers.includes(app.applicantId)) {
                post.recruitedUsers.push(app.applicantId);
            }
            // ★ 重新同意时清除之前的移除记录（否则 email-join 会误判为"已被移出"）
            var uidA = String(app.applicantId);
            if (post.removedUsers) {
                var before = post.removedUsers.length;
                post.removedUsers = post.removedUsers.filter(function(u) { return String(u) !== uidA; });
                if (post.removedUsers.length < before) console.log('[REC] 已从 removedUsers 清除重新被同意的用户: ' + uidA);
            }
            if (post.removedAt) delete post.removedAt[uidA];
            fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf8');
        }

        res.json({
            success: true,
            msg: approved ? '已同意该申请' : '已拒绝该申请',
            applicationId: appId,
            newStatus: newStatus
        });
    } catch(e) { res.status(500).json({ success: false, msg: e.message }); }
}

// ===== 下载追踪 API =====
app.post('/api/codemao/download-log', (req, res) => {
    const { userId, nickname, avatar } = req.body || {};
    // ★ 2026-09-14 安全：下载统计写入必须来自自家站点/扩展，并限流（防刷统计）
    if (!_reqOriginOk(req)) return res.status(403).json({ success: false, msg: '无权操作' });
    if (!rateLimit('dl_' + (userId || req.ip || 'x'), 20, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '太频繁' });
    let downloads = readData('downloads');
    downloads.push({
        userId: userId || 'anonymous',
        nickname: nickname || '游客',
        avatar: avatar || '',
        time: Date.now(),
        ip: (req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim()
    });
    if (downloads.length > 500) downloads.splice(0, downloads.length - 500);
    writeData('downloads', downloads);
    res.json({ success: true });
});

// ===== 管理员 API（多管理员体系：超管 + 普通管理员，后端 scrypt 哈希 + token 鉴权）=====
const SUPER_ADMIN_ID = '1198872864';
const ADMIN_USERS_FILE = path.join(DATA_DIR, 'admin_users.json');
const ADMIN_TOKEN_TTL = 2 * 60 * 60 * 1000;
const adminTokens = new Map();

function loadAdminUsers() {
  try {
    if (fs.existsSync(ADMIN_USERS_FILE)) {
      const d = JSON.parse(fs.readFileSync(ADMIN_USERS_FILE, 'utf-8'));
      if (d && Array.isArray(d.admins) && d.admins.length) return d;
    }
  } catch (e) {}
  // 首次初始化：超级管理员（密码 wxhbcm123）
  const salt = crypto.randomBytes(16).toString('hex');
  const hash = crypto.scryptSync('wxhbcm123', salt, 64).toString('hex');
  const d = {
    admins: [{ id: SUPER_ADMIN_ID, nickname: '超级管理员', role: 'super', salt, hash, mustChangePwd: false, createdAt: Date.now() }],
    loginFail: {}
  };
  try { fs.mkdirSync(DATA_DIR, { recursive: true }); fs.writeFileSync(ADMIN_USERS_FILE, JSON.stringify(d, null, 2), 'utf-8'); } catch (e) {}
  return d;
}
let ADMIN_USERS = loadAdminUsers();
function saveAdminUsers() {
  try { fs.writeFileSync(ADMIN_USERS_FILE, JSON.stringify(ADMIN_USERS, null, 2), 'utf-8'); } catch (e) {}
}
function findAdmin(id) {
  // ★ 2026-11-04：admin_users.json 里的 id 是迁移前的编程猫 uid，而请求身份现在可能是 ccUid
  //   → 严格比较会把管理员锁在后台外。按同人判定（不改数据，避免历史 token/记录失配）。
  const _list = (ADMIN_USERS.admins || []);
  return _list.find(a => String(a.id) === String(id))
      || _list.find(a => { try { return _ccUidEq(a.id, id); } catch (e) { return false; } })
      || null;
}
function hashAdminPwd(pwd, salt) {
  return crypto.scryptSync(String(pwd), salt, 64).toString('hex');
}
function verifyAdminPwdFor(admin, pwd) {
  if (!admin || !pwd) return false;
  return hashAdminPwd(pwd, admin.salt) === admin.hash;
}
// 防爆破：同一 uid 连续失败 5 次 → 锁定 10 分钟
function checkLoginLock(uid) {
  const f = ADMIN_USERS.loginFail[String(uid)];
  if (f && f.until && Date.now() < f.until) return f.until;
  return 0;
}
function recordLoginFail(uid) {
  const key = String(uid);
  const f = ADMIN_USERS.loginFail[key] || { count: 0, until: 0 };
  f.count = (f.count || 0) + 1;
  if (f.count >= 5) { f.until = Date.now() + 10 * 60 * 1000; f.count = 0; }
  ADMIN_USERS.loginFail[key] = f;
  saveAdminUsers();
}
function clearLoginFail(uid) { delete ADMIN_USERS.loginFail[String(uid)]; saveAdminUsers(); }

function genAdminToken(admin) {
  const t = crypto.randomBytes(32).toString('hex');
  adminTokens.set(t, { exp: Date.now() + ADMIN_TOKEN_TTL, adminId: String(admin.id), role: admin.role, nickname: admin.nickname });
  return t;
}
// 校验 token → 返回管理员身份（含 token 值）；管理员被移除/过期 → 立即失效
function getAdmin(req) {
  const ah = req.headers.authorization || '';
  const m = ah.match(/^Bearer\s+(.+)$/);
  if (!m) return null;
  const rec = adminTokens.get(m[1]);
  if (!rec) return null;
  if (Date.now() > rec.exp) { adminTokens.delete(m[1]); return null; }
  const admin = findAdmin(rec.adminId);
  if (!admin) { adminTokens.delete(m[1]); return null; }
  return { token: m[1], adminId: rec.adminId, role: admin.role, nickname: admin.nickname };
}
function verifyAdmin(req) { return !!getAdmin(req); }

// ===== 隐私政策版本与合规群发 =====
const PRIVACY_VERSION_FILE = path.join(DATA_DIR, 'privacy_version.json');
function readPrivacyVersion() {
    try {
        if (fs.existsSync(PRIVACY_VERSION_FILE)) {
            return JSON.parse(fs.readFileSync(PRIVACY_VERSION_FILE, 'utf-8'));
        }
    } catch (e) {}
    return { version: '1.0', updatedAt: 0, title: '隐私政策', summary: '', url: '', lastNotifiedVersion: '' };
}
function writePrivacyVersion(d) {
    try { fs.writeFileSync(PRIVACY_VERSION_FILE, JSON.stringify(d, null, 2), 'utf-8'); } catch (e) {}
}

// 客户端/扩展拉取当前隐私政策版本（用于检测变更提示）
app.get('/api/privacy/version', function(req, res) {
    const v = readPrivacyVersion();
    res.json({ success: true, version: v.version, updatedAt: v.updatedAt, title: v.title, summary: v.summary, url: v.url || '' });
});

// 管理员触发隐私政策变更群发（合规硬要求，必须发；同一版本仅群发一次，绕过用户偏好）
app.post('/api/admin/privacy/notify', async function(req, res) {
    const a = getAdmin(req);
    if (!a) return res.status(403).json({ error: 'unauthorized' });
    const { version, title, summary, url } = req.body || {};
    if (!version || !String(version).trim()) return res.status(400).json({ success: false, msg: '缺少版本号' });
    const v = readPrivacyVersion();
    v.version = String(version).trim();
    v.title = (title || '隐私政策更新').toString().slice(0, 100);
    v.summary = (summary || '').toString().slice(0, 1000);
    v.url = (url || '').toString().slice(0, 500);
    v.updatedAt = Date.now();
    // 去重：版本未变则不重复群发
    if (v.lastNotifiedVersion === v.version) {
        writePrivacyVersion(v);
        return res.json({ success: true, skipped: true, reason: '该版本已通知过', total: 0, sent: 0, failed: 0 });
    }
    writePrivacyVersion(v);
    const base = _siteBase();
    const users = (readData('users') || []).filter(function(u) { return u && u.email && u.emailVerified; });
    let sent = 0, failed = 0;
    for (let i = 0; i < users.length; i++) {
        const u = users[i];
        try {
            await sendEmailToUser(u.id,
                '【CodeChat】隐私政策更新通知（v' + v.version + '）',
                function(r, s) {
                    return renderPrivacyUpdateEmailHtml({ name: r.name, version: v.version, title: v.title, summary: v.summary, url: v.url || '', siteUrl: s });
                }, 'privacy'
            );
            sent++;
        } catch (e) { failed++; }
    }
    v.lastNotifiedVersion = v.version;
    writePrivacyVersion(v);
    /* ★★★★★ dev360：邮件只覆盖「绑定了邮箱且已验证」的用户，覆盖不到全体。
       隐私政策变更属合规硬通知 ⇒ 必须【同时】给所有注册用户写一条站内通知
       （通知中心 + 官网未读红点），确保每个用户都能收到。 */
    let inApp = 0;
    try {
        const allUsers = (readData('users') || []);
        let list = readData('notifications');
        if (!Array.isArray(list)) list = [];
        const now = Date.now();
        const link = v.url || '/privacy';
        allUsers.forEach(function (u, idx) {
            const uid = u && u.id;
            if (!uid) return;
            list.push({
                id: 'ntf_' + now + '_' + String(uid).slice(-6) + '_' + idx,
                toUserId: String(uid),
                type: 'privacy',
                title: v.title || '隐私政策已更新',
                body: v.summary || '隐私政策已更新，请查阅最新条款。',
                link: link,
                read: false,
                createdAt: now + idx
            });
            inApp++;
        });
        if (list.length > 5000) list = list.slice(list.length - 5000);
        writeData('notifications', list);
    } catch (eN2) { console.log('[PRIVACY] 站内通知写入失败:', eN2.message); }
    console.log('[PRIVACY] 通知群发: version=' + v.version + ' 邮件=' + users.length + '(成功' + sent + ') 站内通知=' + inApp);
    res.json({ success: true, version: v.version, total: users.length, sent: sent, failed: failed, inApp: inApp });
});
function requireAdminRole(req, role) {
  const a = getAdmin(req);
  if (!a) return null;
  if (role && a.role !== role) return null;
  return a;
}

// 管理员登录：**先确认当前登录的编程猫账号在管理员名单里**，通过了才校验密码
// ★ 2026-10-11 安全加固：
//   ① uid 不再取 body —— 只认服务端签名会话（原来攻击者只要知道管理员 uid + 密码，
//      哪怕完全没登录编程猫都能进管理面板；现在必须先有真实登录态）。
//   ② 非管理员账号**直接 403**，连密码都不校验（不给爆破入口）。
//   ③ 对「非管理员尝试」与「密码错误」都会给**全体管理员**发安全通知。
app.post('/api/codemao/admin/login', (req, res) => {
  const body = req.body || {};
  const password = body.password;
  const claimed = String(body.uid || '');
  const me = _reqUid(req);
  if (!me) {
    return res.status(401).json({ error: 'no_session', msg: '未检测到编程猫登录态，请先在 CodeChat 官网登录后再试' });
  }
  if (claimed && claimed !== String(me)) {
    _notifyAllAdmins('管理面板身份不一致告警',
      '请求声明的 uid=' + claimed + '，但服务端会话是 uid=' + me + '。IP: ' + _reqIp(req), me);
    return res.status(403).json({ error: 'uid_mismatch', msg: '身份不一致，已记录' });
  }
  const lockedUntil = checkLoginLock(me);
  if (lockedUntil) return res.status(429).json({ error: 'too_many_tries', retryIn: Math.ceil((lockedUntil - Date.now()) / 1000) });
  const admin = findAdmin(me);
  if (!admin) {
    // ★ 不在管理员名单 → 403，不给输密码的机会
    var _who = me;
    try { _who = nicknameOf(me) + '（' + me + '）'; } catch (e) {}
    console.log('[ADMIN-LOGIN] ⛔ 非管理员尝试进入管理面板: ' + _who + ' ip=' + _reqIp(req));
    _notifyAllAdmins('有人尝试进入管理后台', '账号 ' + _who + ' 不在管理员名单里，已拒绝。IP: ' + _reqIp(req), me);
    return res.status(403).json({ error: 'not_admin', msg: '当前编程猫账号不在管理员名单里，无权进入管理后台' });
  }
  if (!password) return res.status(400).json({ error: 'password_required', msg: '请输入管理员密码' });
  if (!verifyAdminPwdFor(admin, password)) {
    recordLoginFail(me);
    var _who2 = me;
    try { _who2 = nicknameOf(me) + '（' + me + '）'; } catch (e) {}
    console.log('[ADMIN-LOGIN] ⛔ 管理员密码错误: ' + _who2 + ' ip=' + _reqIp(req));
    _notifyAllAdmins('管理后台密码错误', '管理员 ' + _who2 + ' 输错了密码。IP: ' + _reqIp(req), me);
    return res.status(401).json({ error: 'unauthorized', msg: '管理员密码错误' });
  }
  clearLoginFail(me);
  res.json({ token: genAdminToken(admin), admin: { id: admin.id, nickname: admin.nickname, role: admin.role, mustChangePwd: !!admin.mustChangePwd } });
});
// 当前管理员身份
app.get('/api/codemao/admin/me', (req, res) => {
  const a = getAdmin(req);
  if (!a) return res.status(401).json({ error: 'unauthorized' });
  const admin = findAdmin(a.adminId);
  res.json({ success: true, admin: { id: admin.id, nickname: admin.nickname, role: admin.role, mustChangePwd: !!admin.mustChangePwd } });
});
// 判断「当前登录的编程猫账号」是否是管理员
// ★ 2026-10-11 安全加固：原实现直接吃 URL 上的 ?uid=，等于公开的「管理员名单查询器」——
//   拿 uid 暴力枚举就能把谁是管理员扒出来。现在只认服务端签名会话，且只能查自己。
app.get('/api/codemao/admin/check', (req, res) => {
  const me = _reqUid(req);
  if (!me) return res.json({ isAdmin: false, loggedIn: false });
  const admin = findAdmin(me);
  res.json({ isAdmin: !!admin, loggedIn: true, role: admin ? admin.role : null });
});
// 修改当前管理员密码（需 token）
app.post('/api/codemao/admin/password', (req, res) => {
  const a = getAdmin(req);
  if (!a) return res.status(401).json({ error: 'unauthorized' });
  const { oldPassword, newPassword } = req.body || {};
  const admin = findAdmin(a.adminId);
  if (!verifyAdminPwdFor(admin, oldPassword)) return res.status(400).json({ error: 'old_password_wrong' });
  if (!newPassword || String(newPassword).length < 6) return res.status(400).json({ error: 'new_password_weak' });
  const salt = crypto.randomBytes(16).toString('hex');
  admin.salt = salt;
  admin.hash = hashAdminPwd(newPassword, salt);
  admin.mustChangePwd = false;
  saveAdminUsers();
  // 改密后使该管理员其它会话 token 失效（保留当前）
  for (const [k, v] of adminTokens) if (String(v.adminId) === String(admin.id) && k !== a.token) adminTokens.delete(k);
  res.json({ success: true });
});
// 管理员登出
app.post('/api/codemao/admin/logout', (req, res) => {
  // ★ 2026-09-14 安全：只能登出「自己当前这个 token」；旧实现只要带任意 Bearer 就删，等于给了任何人任意踢人下线的能力
  const a = getAdmin(req);
  if (!a) return res.status(401).json({ error: 'unauthorized' });
  adminTokens.delete(a.token);
  res.json({ success: true });
});

// ===== 超级管理员：管理员名单管理（仅 role=super）=====
app.get('/api/codemao/admin/users/list', (req, res) => {
  const a = requireAdminRole(req, 'super');
  if (!a) return res.status(403).json({ error: 'forbidden' });
  res.json({ success: true, admins: ADMIN_USERS.admins.map(x => ({ id: x.id, nickname: x.nickname, role: x.role, mustChangePwd: !!x.mustChangePwd, createdAt: x.createdAt })) });
});
app.post('/api/codemao/admin/users/add', (req, res) => {
  const a = requireAdminRole(req, 'super');
  if (!a) return res.status(403).json({ error: 'forbidden' });
  const { uid, nickname, password } = req.body || {};
  if (!uid) return res.status(400).json({ error: 'uid_required' });
  if (findAdmin(uid)) return res.status(400).json({ error: 'already_exists' });
  if (!password || String(password).length < 6) return res.status(400).json({ error: 'password_too_weak' });
  const salt = crypto.randomBytes(16).toString('hex');
  ADMIN_USERS.admins.push({ id: String(uid), nickname: (nickname || '管理员').toString().slice(0, 20), role: 'admin', salt, hash: hashAdminPwd(password, salt), mustChangePwd: true, createdAt: Date.now() });
  saveAdminUsers();
  console.log('[ADMIN-USER] 超管添加管理员:', uid, (nickname || '管理员'));
  res.json({ success: true });
});
app.post('/api/codemao/admin/users/remove', (req, res) => {
  const a = requireAdminRole(req, 'super');
  if (!a) return res.status(403).json({ error: 'forbidden' });
  const { uid } = req.body || {};
  if (!uid) return res.status(400).json({ error: 'uid_required' });
  const admin = findAdmin(uid);
  if (!admin) return res.status(404).json({ error: 'not_found' });
  if (admin.role === 'super') return res.status(400).json({ error: 'cannot_remove_super' });
  ADMIN_USERS.admins = ADMIN_USERS.admins.filter(x => !_ccUidEq(x.id, uid));
  for (const [k, v] of adminTokens) if (String(v.adminId) === String(uid)) adminTokens.delete(k);
  saveAdminUsers();
  console.log('[ADMIN-USER] 超管移除管理员:', uid);
  res.json({ success: true });
});
app.post('/api/codemao/admin/users/reset-pwd', (req, res) => {
  const a = requireAdminRole(req, 'super');
  if (!a) return res.status(403).json({ error: 'forbidden' });
  const { uid, newPassword } = req.body || {};
  const admin = findAdmin(uid);
  if (!admin) return res.status(404).json({ error: 'not_found' });
  if (!newPassword || String(newPassword).length < 6) return res.status(400).json({ error: 'password_too_weak' });
  const salt = crypto.randomBytes(16).toString('hex');
  admin.salt = salt;
  admin.hash = hashAdminPwd(newPassword, salt);
  admin.mustChangePwd = true;
  for (const [k, v] of adminTokens) if (String(v.adminId) === String(uid)) adminTokens.delete(k);
  saveAdminUsers();
  console.log('[ADMIN-USER] 超管重置管理员密码:', uid);
  res.json({ success: true });
});

// 获取下载统计和管理面板数据
app.get('/api/codemao/admin/stats', (req, res) => {
    const userId = req.query.userId;
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const downloads = readData('downloads');
    const users = readData('users');
    const msgs = readData('messages');
    res.json({
        downloads: downloads.slice(-100).reverse(),
        totalDownloads: downloads.length,
        totalUsers: users.length,
        totalMessages: msgs.length,
        totalOnline: users.filter(u => u.online && (Date.now() - u.lastActive) < 120000).length
    });
});

// 清除所有聊天消息
app.post('/api/codemao/admin/clear-messages', (req, res) => {
    const { userId } = req.body || {};
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const msgs = readData('messages');
    msgs.forEach(m => { if (m.image) deleteChatImage(m.image); });
    writeData('messages', []);
    // 广播给所有连接的客户端
    _broadcast(JSON.stringify({ type: 'messages_cleared', adminId: userId }));
    console.log(`[CM_ADMIN] 🧹 ${userId} 清除了所有聊天消息（含 ${msgs.filter(m=>m.image).length} 张图片）`);
    res.json({ success: true, cleared: true });
});
// ===== 举报闭环系统 =====// ===== 举报邮件模板 =====
function renderReportEmailHtml(params) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    var name = esc(params.name || '用户');
    var tag = esc(params.tag || '举报通知');
    var title = esc(params.title || '举报处理通知');
    var lines = (params.lines || []).map(function(t) { return esc(t); });
    var reason = esc(params.reason || '');
    var adminNote = esc(params.adminNote || '');
    var snippet = esc(params.snippet || '');
    var siteUrl = esc(params.siteUrl || 'https://codechat.codemao.64mowan.top');
    var bodyHtml = lines.map(function(t) { return '<div class="text">' + t + '</div>'; }).join('');
    var infoHtml = '';
    if (snippet) infoHtml += '<div class="summary"><b>被举报内容：</b>' + snippet + '</div>';
    if (reason) infoHtml += '<div class="summary"><b>举报原因：</b>' + reason + '</div>';
    if (adminNote) infoHtml += '<div class="summary"><b>处理说明：</b>' + adminNote + '</div>';
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:linear-gradient(135deg,#378ADD,#185FA5)}' +
        '.body{padding:28px 32px}' +
        '.tag{display:inline-block;background:#fee2e2;color:#dc2626;border-radius:6px;padding:4px 12px;font-size:.8rem;font-weight:600;margin-bottom:14px}' +
        '.title{font-size:1.2rem;font-weight:700;color:#1a1a2e;margin-bottom:14px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:12px}' +
        '.summary{background:#f8fafc;border-left:4px solid #378ADD;border-radius:0 8px 8px 0;padding:12px 16px;font-size:.86rem;color:#444;line-height:1.7;margin-bottom:10px}' +
        '.btn-wrap{text-align:center;margin:20px 0}' +
        '.btn{display:inline-block;padding:12px 32px;border-radius:8px;font-size:.92rem;font-weight:700;text-decoration:none;background:#378ADD;color:#fff}' +
        '.btn:hover{background:#185FA5}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="tag">' + tag + '</div>' +
        '<div class="title">' + title + '</div>' +
        '<div class="text">你好，<b>' + name + '</b>：</div>' +
        bodyHtml + infoHtml +
        '<div class="btn-wrap"><a href="' + siteUrl + '/reports/" class="btn">查看举报记录</a></div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="' + siteUrl + '/security/" style="color:#5eead4;">权限与隐私说明</a></div>' +
        '</div></div></body></html>';
}

// ===== 举报闭环系统 =====
const REPORT_REASONS = ['ad', 'harass', 'abuse', 'fake', 'other'];
const REPORT_DAILY_LIMIT = 20;
function _findMsgById(mid, projectId) {
    const msgs = readData('messages');
    const hit = msgs.find(m => m.id === mid);
    if (hit) return hit;
    // ★ 2026-09-13 修复：kitten4 协作聊天 / 协作私聊的消息存在 kitten4_collab/ 下（不在 messages.json），
    //   以前只查公共列表 → 在协作聊天里点「举报」必报 message_not_found。
    try {
        if (projectId) {
            var _direct = k4Read(projectId, 'messages');
            if (Array.isArray(_direct)) {
                var _d = _direct.find(m => m.id === mid);
                if (_d) return _d;
            }
        }
        const files = fs.readdirSync(K4_DIR).filter(f => (f.startsWith('messages_') || f.startsWith('dm_')) && f.endsWith('.json'));
        for (const f of files) {
            try {
                const list = JSON.parse(fs.readFileSync(path.join(K4_DIR, f), 'utf-8'));
                if (Array.isArray(list)) {
                    const m = list.find(x => x.id === mid);
                    if (m) return m;
                }
            } catch (e) {}
        }
    } catch (e) {}
    return null;
}
function _markK4MsgDeleted(mid) {
    // 扫描 kitten4_collab/messages_*.json + dm_*.json，把匹配消息标记 deleted
    let found = false;
    try {
        const files = fs.readdirSync(K4_DIR).filter(f => (f.startsWith('messages_') || f.startsWith('dm_')) && f.endsWith('.json'));
        for (const f of files) {
            const list = JSON.parse(fs.readFileSync(path.join(K4_DIR, f), 'utf-8'));
            let hit = false;
            for (const m of list) { if (m.id === mid) { m.deleted = true; m.deletedAt = Date.now(); hit = true; found = true; } }
            if (hit) fs.writeFileSync(path.join(K4_DIR, f), JSON.stringify(list, null, 2), 'utf-8');
        }
    } catch (e) {}
    return found;
}

// 用户端举报入口
app.post('/api/codemao/report', (req, res) => {
    const { messageId, channel, reporterId, reason, note, projectId } = req.body || {};
    if (!messageId || !reporterId || !reason) return res.status(400).json({ error: 'missing_fields' });
    if (!REPORT_REASONS.includes(reason)) return res.status(400).json({ error: 'bad_reason' });
    const reports = readData('reports') || [];
    const todayStart = new Date(); todayStart.setHours(0, 0, 0, 0);
    const todayCount = reports.filter(r => _ccUidEq(r.reporterId, reporterId) && r.createdAt >= todayStart.getTime()).length;
    if (todayCount >= REPORT_DAILY_LIMIT) return res.status(429).json({ error: 'daily_limit' });
    if (reports.some(r => r.messageId === messageId && _ccUidEq(r.reporterId, reporterId) && r.status === 'pending'))
        return res.json({ success: true, already: true });
    const msg = _findMsgById(messageId, projectId);
    if (!msg) return res.status(404).json({ error: 'message_not_found' });
    if (String(msg.senderId) === String(reporterId)) return res.status(400).json({ error: 'self_report' });
    const rp = {
        id: 'rp_' + Date.now() + '_' + Math.random().toString(36).substr(2, 6),
        messageId, channel: channel || 'chat',
        reporterId: String(reporterId),
        targetId: msg.senderId, targetName: msg.senderName || '',
        textSnippet: (msg.text || '').slice(0, 200),
        image: msg.image || '', to: msg.to || '', time: msg.time || 0,
        reason, note: (note || '').slice(0, 300),
        count: 1,
        autoFlagged: (function() { try { return checkModeration(msg.text || '', '举报').moderated; } catch (e) { return false; } })(),
        status: 'pending', createdAt: Date.now()
    };
    reports.push(rp);
    writeData('reports', reports);
    res.json({ success: true, reportId: rp.id });
    console.log(`[CM_REPORT] 🚩 ${rp.reporterId} 举报 ${channel || 'chat'} 消息 ${messageId} (reason=${reason})`);
    var _reasonMap = { ad: '广告 / 推广', harass: '骚扰', abuse: '人身攻击 / 辱骂', fake: '虚假 / 诈骗', other: '其他' };
    sendEmailToUser(String(rp.reporterId), '【CodeChat】举报已提交', function(r, siteUrl) {
        return renderReportEmailHtml({
            name: r.name, siteUrl: siteUrl,
            tag: '举报回执', title: '你的举报已提交',
            lines: ['你举报的一条消息已提交给管理员，我们会尽快核实处理。处理完成后会再次邮件通知你。'],
            reason: _reasonMap[reason] || reason,
            snippet: rp.textSnippet
        });
    }, 'report').catch(function(e) { console.log('[CM_REPORT] 回执邮件失败:', e.message); });
});

// ===== 社区内容举报（评作品帖 / 评论 / 招募帖）2026-10-06 =====
// ★ 与聊天消息举报**共用 reports.json**（kind 字段区分），
//   ⇒ 管理端列表、处置、邮件通知全部自动复用，零重复代码。
const CONTENT_REASONS = ['ad', 'harass', 'abuse', 'fake', 'spam', 'copyright', 'other'];
const CONTENT_REASON_MAP = {
    ad: '广告 / 推广', harass: '骚扰', abuse: '人身攻击 / 辱骂', fake: '虚假 / 诈骗',
    spam: '灌水 / 刷屏', copyright: '侵犯版权', other: '其他'
};
/* ★ wr33m：论坛帖 / 论坛评论也接进同一套举报体系（共用 reports.json），
 *   管理端列表、处置、邮件通知全部自动复用，不另造一套队列。 */
const CONTENT_KIND_MAP = {
    work: '评作品帖', comment: '评作品评论', recruit: '协作招募帖', recruitComment: '招募帖评论',
    forumPost: '论坛帖', forumComment: '论坛评论'
};

function _findContentForReport(kind, postId, cid) {
    if (kind === 'forumPost') {
        const p = (_fPosts() || []).find(x => x.id === postId);
        if (!p) return null;
        return {
            targetId: String(p.authorId || ''), targetName: p.authorName || '匿名',
            textSnippet: ((p.title || '') + ' ' + (p.content || '')).slice(0, 200),
            image: p.cover || '', title: p.title || '（无标题）',
            postId: postId, link: '/forum/p/' + postId
        };
    }
    if (kind === 'forumComment') {
        const c = (_fComments() || []).find(x => x.id === cid && x.postId === postId);
        if (!c) return null;
        const p = (_fPosts() || []).find(x => x.id === postId);
        return {
            targetId: String(c.uid || ''), targetName: c.nickname || '匿名',
            textSnippet: String(c.text || '').slice(0, 200),
            image: '', title: (p && p.title) || '',
            postId: postId, cid: cid, link: '/forum/p/' + postId
        };
    }
    if (kind === 'work' || kind === 'recruit') {
        const list = readWorkReviews();
        const p = list.find(x => x.id === postId);
        if (!p) return null;
        return {
            targetId: String(kind === 'recruit' ? (p.authorId || '') : (p.authorId || '')),
            targetName: p.authorNickname || '匿名',
            textSnippet: ((p.authorNote || (p.work && p.work.work_name) || '') + '').slice(0, 200),
            image: '', title: (p.work && p.work.work_name) || '（无标题）',
            postId: postId
        };
    }
    if (kind === 'comment' || kind === 'recruitComment') {
        const list = readWorkReviews();
        const p = list.find(x => x.id === postId);
        if (!p) return null;
        const c = (p.comments || []).find(x => x.id === cid);
        if (!c) return null;
        return {
            targetId: String(c.uid || ''), targetName: c.nickname || '匿名',
            textSnippet: String(c.text || '').slice(0, 200),
            image: c.image || '', title: '', postId: postId, cid: cid
        };
    }
    return null;
}

app.post('/api/reviews/report', (req, res) => {
    const { kind, postId, cid, reporterId, reason, note } = req.body || {};
    if (!kind || !postId || !reporterId || !reason) return res.status(400).json({ error: 'missing_fields' });
    if (!CONTENT_REASONS.includes(reason)) return res.status(400).json({ error: 'bad_reason' });
    if (!_reqSelf(req, reporterId)) return res.status(403).json({ error: 'not_self' });
    const reports = readData('reports') || [];
    const todayStart = new Date(); todayStart.setHours(0, 0, 0, 0);
    const todayCount = reports.filter(r => _ccUidEq(r.reporterId, reporterId)
        && String(r.kind || 'chat') !== 'chat' && r.createdAt >= todayStart.getTime()).length;
    if (todayCount >= REPORT_DAILY_LIMIT) return res.status(429).json({ error: 'daily_limit' });
    const dedupKey = kind + ':' + postId + ':' + (cid || '');
    if (reports.some(r => r.dedupKey === dedupKey && _ccUidEq(r.reporterId, reporterId) && r.status === 'pending'))
        return res.json({ success: true, already: true });
    const target = _findContentForReport(kind, postId, cid);
    if (!target) return res.status(404).json({ error: 'content_not_found' });
    if (_ccUidEq(target.targetId, reporterId)) return res.status(400).json({ error: 'self_report' });
    const rp = {
        id: 'rp_' + Date.now() + '_' + Math.random().toString(36).substr(2, 6),
        kind: kind, dedupKey: dedupKey, messageId: cid || postId,
        postId: postId, cid: cid || '',
        channel: 'community',
        reporterId: String(reporterId),
        targetId: target.targetId, targetName: target.targetName,
        title: target.title,
        /* ★ wr33m：存一份跳转链接，管理端一键「前往查看」，不用管理员自己拼 URL */
        link: target.link || '',
        textSnippet: target.textSnippet, image: target.image,
        reason: reason, note: (note || '').slice(0, 300),
        count: 1, status: 'pending', createdAt: Date.now()
    };
    reports.push(rp);
    writeData('reports', reports);
    res.json({ success: true, reportId: rp.id });
    console.log(`[CONTENT_REPORT] 🚩 ${rp.reporterId} 举报${CONTENT_KIND_MAP[kind] || kind} ${dedupKey} (reason=${reason})`);
    var kindLabel = CONTENT_KIND_MAP[kind] || kind;
    sendEmailToUser(String(rp.reporterId), '【CodeChat】举报已提交', function (r, siteUrl) {
        return renderReportEmailHtml({
            name: r.name, siteUrl: siteUrl,
            tag: '举报回执', title: '你的举报已提交',
            lines: ['你举报的' + kindLabel + '已提交给管理员，我们会尽快核实处理。处理完成后会再次邮件通知你。'],
            reason: CONTENT_REASON_MAP[reason] || reason,
            snippet: rp.textSnippet
        });
    }, 'report').catch(function (e) { console.log('[CONTENT_REPORT] 回执邮件失败:', e.message); });
});


// 管理端：举报列表
app.get('/api/codemao/admin/reports', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const status = req.query.status || 'pending';
    const reports = readData('reports') || [];
    const list = (status === 'all' ? reports : reports.filter(r => r.status === status))
        .slice().reverse().slice(0, 100);
    res.json({ success: true, reports: list, pendingCount: reports.filter(r => r.status === 'pending').length });
});

// 管理端：处置举报
app.post('/api/codemao/admin/reports/:id/resolve', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const admin = getAdmin(req);
    const { action, note } = req.body || {};
    if (!['delete', 'warn', 'dismiss'].includes(action)) return res.status(400).json({ error: 'bad_action' });
    if (!note || !String(note).trim()) return res.status(400).json({ error: 'reason_required' });
    const reports = readData('reports') || [];
    const rp = reports.find(r => r.id === req.params.id);
    if (!rp) return res.status(404).json({ error: 'not_found' });
    if (rp.status !== 'pending') return res.status(400).json({ error: 'already_resolved' });
    let resultMsg = '';
    const _rKind = String(rp.kind || 'chat');
    if (action === 'delete') {
        /* ★ wr33m：论坛帖/论坛评论走自己的删除逻辑，不能混进 readWorkReviews() 那条路 ——
         *   它查的是「大家都来评」的数据，论坛帖在里面永远找不到，只会返回「内容已不存在」。 */
        if (_rKind === 'forumPost') {
            const fps = _fPosts();
            const fp = fps.find(x => x.id === rp.postId);
            if (fp) {
                /* 用软下架而不是物理删除：帖子内容要留着当证据，
                   而且物理删除会连带清掉图床里的图片，误判了就找不回来。
                   status='removed' 的效果对普通用户等同于删除（列表过滤 + 详情页 404）。 */
                fp.status = 'removed';
                fp.rejectReason = String(note || '内容违规').slice(0, 100);
                fp.removedBy = admin.id; fp.removedAt = Date.now();
                _fWrite('forum_posts', fps);
                try {
                    addNotification({
                        toUserId: fp.authorId, type: 'forum_mod_down',
                        title: '你的论坛帖已被下架',
                        body: '《' + fp.title + '》因被举报并经管理员核实已下架：' + note,
                        link: '/forum/p/' + fp.id, postLink: '/forum/p/' + fp.id, postTitle: fp.title
                    });
                } catch (e) {}
                resultMsg = '该论坛帖已下架';
            } else {
                resultMsg = '论坛帖已不存在（可能已被作者删除）';
            }
            addNotification({ toUserId: rp.reporterId, type: 'report_result', title: '举报处理完成', body: '你举报的内容已处理：' + resultMsg, read: false });
        } else if (_rKind === 'forumComment') {
            const fcs = _fComments();
            const fc = fcs.find(x => x.id === rp.cid && x.postId === rp.postId);
            if (fc) {
                /* 连带删掉它的子回复（和论坛自己删评论接口的规则一致） */
                const kill = {}; kill[fc.id] = 1;
                let changed = true;
                while (changed) {
                    changed = false;
                    fcs.forEach(x => { if (x.parentId && kill[x.parentId] && !kill[x.id]) { kill[x.id] = 1; changed = true; } });
                }
                const left = fcs.filter(x => !kill[x.id]);
                _fWrite('forum_comments', left);
                const fps = _fPosts();
                const fp = fps.find(x => x.id === rp.postId);
                if (fp) { fp.commentCount = left.filter(c => c.postId === rp.postId).length; _fWrite('forum_posts', fps); }
                resultMsg = '该评论已删除';
            } else {
                resultMsg = '评论已不存在（可能已被作者删除）';
            }
            addNotification({ toUserId: rp.reporterId, type: 'report_result', title: '举报处理完成', body: '你举报的内容已处理：' + resultMsg, read: false });
        } else if (_rKind !== 'chat') {
            /* ★ 2026-10-06 社区内容（评作品帖 / 评论 / 招募帖）处置 */
            const list = readWorkReviews();
            const p = list.find(x => x.id === rp.postId);
            if (p && (rp.cid || _rKind === 'recruitComment')) {
                const before = (p.comments || []).length;
                p.comments = (p.comments || []).filter(c => c.id !== rp.cid);
                writeWorkReviews(list);
                resultMsg = (p.comments.length < before) ? '该评论已被删除' : '评论已不存在';
            } else if (p) {
                const idx = list.indexOf(p);
                if (idx >= 0) { list.splice(idx, 1); writeWorkReviews(list); }
                resultMsg = '该' + (CONTENT_KIND_MAP[_rKind] || '内容') + '已被删除';
            } else {
                resultMsg = '内容已不存在（可能已被作者删除）';
            }
            addNotification({ toUserId: rp.reporterId, type: 'report_result', title: '举报处理完成', body: '你举报的内容已处理：' + resultMsg, read: false });
        } else {
        const msgs = readData('messages');
        let found = false;
        for (let i = msgs.length - 1; i >= 0; i--) {
            if (msgs[i].id === rp.messageId) { msgs[i].deleted = true; msgs[i].deletedAt = Date.now(); msgs[i].deletedBy = admin.id; found = true; break; }
        }
        if (found) {
            writeData('messages', msgs);
            _broadcast(JSON.stringify({ type: 'message_deleted', messageId: rp.messageId, adminId: admin.id }));
            resultMsg = '该消息已被删除';
        } else {
            const k4hit = _markK4MsgDeleted(rp.messageId);
            if (k4hit) resultMsg = '该消息已被删除';
            else resultMsg = '消息已不存在（可能已被系统清理）';
        }
        addNotification({ toUserId: rp.reporterId, type: 'report_result', title: '举报处理完成', body: '你举报的内容已处理：' + resultMsg, read: false });
        }
    } else if (action === 'warn') {
        addNotification({ toUserId: rp.targetId, type: 'report_warn', title: '社区警告', body: '你发布的这条' + (CONTENT_KIND_MAP[_rKind] || '消息') + '被举报并经管理员核实不当：' + note, read: false });
        addNotification({ toUserId: rp.reporterId, type: 'report_result', title: '举报处理完成', body: '你举报的内容已处理：已向对方发出警告', read: false });
        resultMsg = '已向对方发出警告';
    } else {
        addNotification({ toUserId: rp.reporterId, type: 'report_result', title: '举报处理完成', body: '你举报的内容经管理员核实无需处理，感谢你的反馈。', read: false });
        resultMsg = '不予处理';
    }
    if (action === 'delete' || action === 'warn') { try { _autoEscalate(rp.targetId); } catch (e) {} }
    // ===== 邮件通知（举报方 always；被举报方在 delete/warn 时）=====
    (function() {
        var _reasonMap = { ad: '广告 / 推广', harass: '骚扰', abuse: '人身攻击 / 辱骂', fake: '虚假 / 诈骗', other: '其他' };
        var _actionText = { delete: '删除消息', warn: '警告对方', dismiss: '驳回举报' };
        try {
            sendEmailToUser(String(rp.reporterId), '【CodeChat】举报处理结果', function(r, siteUrl) {
                return renderReportEmailHtml({
                    name: r.name, siteUrl: siteUrl,
                    tag: '举报处理完成', title: '你举报的内容已处理',
                    lines: ['你举报的消息已由管理员处理完毕。', '处理方式：' + (_actionText[action] || action), '处理说明：' + note],
                    reason: _reasonMap[rp.reason] || rp.reason,
                    adminNote: note,
                    snippet: rp.textSnippet
                });
            }, 'report').catch(function(e) { console.log('[CM_REPORT] 举报方邮件失败:', e.message); });
        } catch (e) {}
        if (action === 'delete' || action === 'warn') {
            try {
                sendEmailToUser(String(rp.targetId), '【CodeChat】社区处理通知', function(r, siteUrl) {
                    return renderReportEmailHtml({
                        name: r.name, siteUrl: siteUrl,
                        tag: action === 'warn' ? '社区警告' : '内容处理通知', title: action === 'warn' ? '你收到一条社区警告' : '你的一条消息已被处理',
                        lines: action === 'warn'
                            ? ['你发布的一条消息被用户举报并经管理员核实不当，现向你发出警告。', '请遵守社区规范，如继续发布不适宜内容将被限制发言。']
                            : ['你发布的一条消息被举报并经管理员核实，该消息已被删除。'],
                        reason: _reasonMap[rp.reason] || rp.reason,
                        adminNote: note,
                        snippet: rp.textSnippet
                    });
                }, 'report').catch(function(e) { console.log('[CM_REPORT] 被举报方邮件失败:', e.message); });
            } catch (e) {}
        }
    })();
    rp.status = 'resolved'; rp.resolvedAt = Date.now(); rp.resolvedBy = admin.id; rp.action = action; rp.adminNote = note || '';
    writeData('reports', reports);
    res.json({ success: true, result: resultMsg });
    console.log(`[CM_REPORT] ✅ ${admin.id} 处置 ${rp.messageId} -> ${action}`);
});

// 管理端：举报未读数（供管理入口角标）
app.get('/api/codemao/admin/reports/count', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const reports = readData('reports') || [];
    res.json({ success: true, pendingCount: reports.filter(r => r.status === 'pending').length });
});

// 用户端：查自己提交的举报（状态/结果）
app.get('/api/codemao/my-reports', (req, res) => {
    const userId = String(req.query.userId || '');
    if (!userId) return res.status(400).json({ error: 'need userId' });
    // ★ 2026-09-14 安全：只能看自己的举报记录（阅列他人举报=隐私泄露）
    if (!_reqSelf(req, userId)) return res.status(403).json({ success: false, error: 'unauthorized' });
    const reports = readData('reports') || [];
    const mine = reports.filter(r => String(r.reporterId) === userId).slice().reverse().slice(0, 50);
    // 我被举报的记录（targetId = 我）；不暴露举报人身份
    const against = reports.filter(r => String(r.targetId) === userId).slice().reverse().slice(0, 50)
        .map(r => ({ id: r.id, reason: r.reason, textSnippet: r.textSnippet, status: r.status, action: r.action || '', adminNote: r.adminNote || '', appeals: (r.appeals || []).map(function (a) { return { byId: a.byId, note: a.note, status: a.status, adminReply: a.adminReply || '', resolvedAt: a.resolvedAt || 0, createdAt: a.createdAt }; }), createdAt: r.createdAt, resolvedAt: r.resolvedAt || 0 }));
    // 被举报人头像/昵称：从 users.json 查（读缓存，避免每次全量读盘）
    let _uMap = {};
    try {
        const users = _readUsersCached() || [];
        users.forEach(u => { if (u && u.id != null) _uMap[String(u.id)] = u; });
    } catch(e) {}
    res.json({
        success: true,
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，不再依赖推送的过期缓存） */
        against: against,
        reports: mine.map(r => {
            const tu = _uMap[String(r.targetId)] || {};
            return {
            id: r.id, reason: r.reason, note: r.note,
            textSnippet: r.textSnippet, image: r.image,
            targetName: r.targetName || tu.nickname || '', targetId: r.targetId,
            targetAvatar: tu.avatar || '',
            status: r.status, action: r.action || '', adminNote: r.adminNote || '',
            createdAt: r.createdAt, resolvedAt: r.resolvedAt || 0,
            appeals: (r.appeals || []).map(function (a) { return { byId: a.byId, note: a.note, status: a.status, createdAt: a.createdAt, adminReply: a.adminReply || '', resolvedAt: a.resolvedAt || 0 }; })
            };
        })
    });
});


// ===== 处罚体系（禁言/封禁） =====
let _punCache = null, _punCacheAt = 0;
function _readPunishments() {
    if (_punCache && Date.now() - _punCacheAt < 300) return _punCache;
    _punCache = readData('punishments') || [];
    _punCacheAt = Date.now();
    return _punCache;
}
function _writePunishments(list) { writeData('punishments', list); _punCache = list; _punCacheAt = Date.now(); }
function _activePunishment(userId) {    const list = _readPunishments();
    const now = Date.now();
    return list.find(p => p && p.status === 'active' && _ccUidEq(p.userId, userId) && (p.until === 0 || p.until > now)) || null;
}
function _punUntilText(p) { return p.until === 0 ? '永久' : new Date(p.until).toLocaleString('zh-CN', { hour12: false }); }
const PUN_TYPE_TEXT = { mute: '禁言', ban: '封禁', post: '禁止发帖' };
const PUNISH_MUTE_STRIKES = 3, PUNISH_BAN_STRIKES = 5;
function _effectiveStrikes(userId) {
    const reports = readData('reports') || [];
    return reports.filter(r => _ccUidEq(r.targetId, userId) && r.status === 'resolved' && r.action && r.action !== 'dismiss').length;
}
function _renderPunishEmailHtml(params) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }
    const p = params.p;
    const typeText = esc(PUN_TYPE_TEXT[p.type] || p.type);
    const untilText = esc(_punUntilText(p));
    const lifted = p.status === 'lifted';
    const name = esc(params.name || '用户');
    const tag = lifted ? '处罚解除' : '处罚通知';
    const title = esc(lifted ? '你的处罚已解除' : (p.type === 'ban' ? '账号封禁通知' : '禁言通知'));
    var infoHtml = '';
    if (lifted) {
        infoHtml += '<div class="summary"><b>处罚方式：</b>' + typeText + '</div>';
        infoHtml += '<div class="summary"><b>解除说明：</b>' + esc(p.liftReason || '无') + '</div>';
    } else {
        infoHtml += '<div class="summary"><b>处罚方式：</b>' + typeText + '</div>';
        infoHtml += '<div class="summary"><b>处罚至：</b>' + untilText + '</div>';
        infoHtml += '<div class="summary"><b>理由：</b>' + esc(p.reason || '无') + '</div>';
    }
    const siteUrl = esc(params.siteUrl || 'https://codechat.codemao.64mowan.top');
    const tagStyle = lifted ? 'background:#dcfce7;color:#16a34a' : 'background:#fee2e2;color:#dc2626';
    const bodyText = lifted ? '你此前在 CodeChat 收到的处罚已被管理员解除。' : '你在 CodeChat 因违反社区规范被处罚。';
    return '<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
        '<style>*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;background-color:#f5f7fa;color:#1a1a2e;padding:20px 0}' +
        '.wrap{max-width:560px;margin:0 auto}.card{background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 2px 12px rgba(0,0,0,.06)}' +
        '.bar{height:6px;background:linear-gradient(135deg,#378ADD,#185FA5)}' +
        '.body{padding:28px 32px}' +
        '.tag{display:inline-block;border-radius:6px;padding:4px 12px;font-size:.8rem;font-weight:600;margin-bottom:14px}' +
        '.title{font-size:1.2rem;font-weight:700;color:#1a1a2e;margin-bottom:14px}' +
        '.text{font-size:.9rem;color:#444;line-height:1.8;margin-bottom:12px}' +
        '.summary{background:#f8fafc;border-left:4px solid #378ADD;border-radius:0 8px 8px 0;padding:12px 16px;font-size:.86rem;color:#444;line-height:1.7;margin-bottom:10px}' +
        '.btn-wrap{text-align:center;margin:20px 0}' +
        '.btn{display:inline-block;padding:12px 32px;border-radius:8px;font-size:.92rem;font-weight:700;text-decoration:none;background:#378ADD;color:#fff}' +
        '.btn:hover{background:#185FA5}' +
        '.footer{text-align:center;padding:16px 32px;font-size:.78rem;color:#aaa;border-top:1px solid #f0f0f0;line-height:1.7}' +
        '</style></head><body><div class="wrap"><div class="card"><div class="bar"></div>' +
        '<div class="body">' +
        '<div class="tag" style="' + tagStyle + '">' + tag + '</div>' +
        '<div class="title">' + title + '</div>' +
        '<div class="text">你好，<b>' + name + '</b>：</div>' +
        '<div class="text">' + bodyText + '</div>' +
        infoHtml +
        '<div class="btn-wrap"><a href="' + siteUrl + '/reports/" class="btn">查看处罚状态</a></div>' +
        '</div>' +
        '<div class="footer">此邮件由 CodeChat 系统自动发送，请勿直接回复。<br><a href="' + siteUrl + '/security/" style="color:#5eead4;">权限与隐私说明</a></div>' +
        '</div></div></body></html>';
}
function _punishNotify(p) {
    const typeText = PUN_TYPE_TEXT[p.type] || p.type;
    const untilText = _punUntilText(p);
    try {
        addNotification({ toUserId: p.userId, type: p.type === 'ban' ? 'punish_banned' : 'punish_muted', title: p.type === 'ban' ? '账号已被封禁' : '你已被禁言', body: '处罚方式：' + typeText + '（至 ' + untilText + '）· 理由：' + (p.reason || '无'), read: false });
    } catch (e) {}
    try {
        sendEmailToUser(String(p.userId), '【CodeChat】' + (p.type === 'ban' ? '账号封禁通知' : '禁言通知'), function(r, siteUrl) {
            return _renderPunishEmailHtml({ name: r.name, siteUrl: siteUrl, p: p });
        }, 'punish').catch(function(e) { console.log('[CM_PUNISH] 邮件失败:', e.message); });
    } catch (e) {}
}
function _createPunishment(userId, type, hours, reason, source) {
    const list = _readPunishments();
    if (list.some(p => p.status === 'active' && _ccUidEq(p.userId, userId) && (p.until === 0 || p.until > Date.now()))) return null;
    let until = 0;
    if (type === 'mute' || type === 'post') until = Date.now() + (Number(hours) || 24) * 3600 * 1000;
    else until = Number(hours) > 0 ? Date.now() + Number(hours) * 3600 * 1000 : 0;
    const p = { id: 'pn_' + Date.now() + '_' + Math.random().toString(36).slice(2, 8), userId: String(userId), type, until, reason: String(reason || '').slice(0, 300), createdAt: Date.now(), status: 'active', source: source || 'manual' };
    list.push(p); _writePunishments(list);
    _punishNotify(p);
    console.log('[CM_PUNISH] ' + source + ' ' + type + ' userId=' + userId + ' until=' + p.until + ' reason=' + p.reason);
    return p;
}
function _autoEscalate(userId) {
    try {
        if (_activePunishment(userId)) return;
        const strikes = _effectiveStrikes(userId);
        if (strikes >= PUNISH_BAN_STRIKES) {
            _createPunishment(userId, 'ban', 24 * 30, '累计 ' + strikes + ' 次违规被有效处置，系统自动封禁 30 天', 'auto');
        } else if (strikes >= PUNISH_MUTE_STRIKES) {
            _createPunishment(userId, 'mute', 24, '累计 ' + strikes + ' 次违规被有效处置，系统自动禁言 24 小时', 'auto');
        }
    } catch (e) {}
}
function _punishGatePayload(p) { return { type: 'punish_blocked', ptype: p.type, until: p.until, reason: p.reason }; }
// ★ 2026-10-07：禁止发帖 —— 被 `post` 或 `ban` 处罚时，一切「发内容」动作都被拦
function _blockingPostPunishment(uid) {
    try {
        if (!uid) return null;
        const list = _readPunishments();
        const now = Date.now();
        return list.find(function (p) {
            if (!p || !_ccUidEq(p.userId, uid)) return false;
            if (p.status !== 'active') return false;
            if (p.until !== 0 && p.until <= now) return false;
            return p.type === 'post' || p.type === 'ban';
        }) || null;
    } catch (e) { return null; }
}

// 管理端：处罚列表
app.get('/api/codemao/admin/punishments', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const list = _readPunishments().slice().reverse().slice(0, 100);
    const now = Date.now();
    res.json({ success: true, punishments: list.map(p => Object.assign({}, p, { active: p.status === 'active' && (p.until === 0 || p.until > now) })) });
});

// 管理端：处罚（禁言/封禁），必填理由，邮件+站内通知，可关联举报一并解决
app.post('/api/codemao/admin/punish', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const { userId, type, hours, reason, reportId } = req.body || {};
    if (!userId || !['mute', 'ban', 'post'].includes(type)) return res.status(400).json({ error: 'bad_params' });
    if (!reason || !String(reason).trim()) return res.status(400).json({ error: 'reason_required' });
    if (_activePunishment(userId)) return res.status(400).json({ error: 'already_punished' });
    const p = _createPunishment(String(userId), type, hours, String(reason).trim(), 'manual');
    if (!p) return res.status(400).json({ error: 'already_punished' });
    if (reportId) {
        try {
            const reports = readData('reports') || [];
            const rp = reports.find(r => r.id === reportId);
            if (rp && rp.status === 'pending') {
                rp.status = 'resolved'; rp.action = type; rp.adminNote = String(reason).slice(0, 300); rp.resolvedAt = Date.now();
                writeData('reports', reports);
                addNotification({ toUserId: rp.reporterId, type: 'report_result', title: '举报处理完成', body: '你举报的内容已处理：已对对方' + (PUN_TYPE_TEXT[type] || type) + (type === 'ban' ? '' : '（至 ' + _punUntilText(p) + '）'), read: false });
            }
        } catch (e) {}
    }
    res.json({ success: true, punishment: p });
});

// ★ 2026-09-19：解除某人当前生效的处罚（申诉受理时复用；返回被解除的处罚或 null）
function _liftUserPunishment(userId, reason) {
    try {
        const list = _readPunishments();
        const now = Date.now();
        const p = list.find(function (x) { return x && _ccUidEq(x.userId, userId) && x.status === 'active' && (x.until === 0 || x.until > now); });
        if (!p) return null;
        p.status = 'lifted'; p.liftedAt = now; p.liftReason = String(reason || '').slice(0, 300);
        _writePunishments(list);
        try { addNotification({ toUserId: p.userId, type: 'punish_lifted', title: '处罚已解除', body: '你此前的' + (PUN_TYPE_TEXT[p.type] || p.type) + '处罚已被管理员解除。', read: false }); } catch (e) {}
        try { sendEmailToUser(String(p.userId), '【CodeChat】处罚解除通知', function (r, siteUrl) { return _renderPunishEmailHtml({ name: r.name, siteUrl: siteUrl, p: p }); }, 'punish').catch(function () {}); } catch (e) {}
        return p;
    } catch (e) { return null; }
}

// 管理端：解除处罚
app.post('/api/codemao/admin/punishments/:id/lift', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const reason = String((req.body || {}).reason || '').trim();
    if (!reason) return res.status(400).json({ error: 'reason_required' });
    const list = _readPunishments();
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ error: 'not_found' });
    if (p.status !== 'active' || (p.until !== 0 && p.until <= Date.now())) return res.status(400).json({ error: 'not_active' });
    p.status = 'lifted'; p.liftedAt = Date.now(); p.liftReason = reason.slice(0, 300);
    _writePunishments(list);
    try {
        addNotification({ toUserId: p.userId, type: 'punish_lifted', title: '处罚已解除', body: '你此前的' + (PUN_TYPE_TEXT[p.type] || p.type) + '处罚已被管理员解除。', read: false });
    } catch (e) {}
    try {
        sendEmailToUser(String(p.userId), '【CodeChat】处罚解除通知', function(r, siteUrl) {
            return _renderPunishEmailHtml({ name: r.name, siteUrl: siteUrl, p: p });
        }, 'punish').catch(function() {});
    } catch (e) {}
    res.json({ success: true });
});

// 用户端：查自己当前处罚
app.get('/api/codemao/my-punishment', (req, res) => {
    const userId = String(req.query.userId || '');
    if (!userId) return res.json({ success: true, punishment: null });
    // ★ 2026-09-14 安全：只能查自己的处罚状态
    if (!_reqSelf(req, userId)) return res.status(403).json({ success: false, error: 'unauthorized' });
    const p = _activePunishment(userId);
    res.json({ success: true, punishment: p ? { type: p.type, until: p.until, reason: p.reason, createdAt: p.createdAt } : null });
});

// ===== Kitten4 协作聊天 API =====
const K4_DIR = path.join(DATA_DIR, 'kitten4_collab');
if (!fs.existsSync(K4_DIR)) fs.mkdirSync(K4_DIR, { recursive: true });

function k4Path(projectId, type) {
    // 安全：projectId / type(含 dm_<convKey>) 都来自请求，必须做穿越校验
    const pid = safeFile(projectId);
    const tp = safeFile(type);
    if (!pid || !tp) return null;
    return safeJoin(K4_DIR, tp + '_' + pid + '.json');
}
function k4Read(projectId, type) {
    const fp = k4Path(projectId, type);
    if (!fp) return [];
    try { return JSON.parse(fs.readFileSync(fp, 'utf-8')); } catch(e) { return []; }
}
function k4Write(projectId, type, data) {
    const fp = k4Path(projectId, type);
    if (!fp) return;
    fs.writeFileSync(fp, JSON.stringify(data, null, 2), 'utf-8');
}

// ===== ★ 2026-09-19：协作操作日志（谁加入/离开/撤回/清空/改设置/待办/公告）=====
// ★ 2026-09-19：日志只保留 144 小时；图片消息与撤回消息不记录（撤回事件本身也不再入日志）
const K4_LOG_RETENTION_MS = 144 * 3600 * 1000;
const K4_LOG_TYPES = {
    k4_user_joined: '加入协作',
    k4_user_left: '离开协作',
    k4_messages_cleared: '清空了协作聊天',
    k4_settings_updated: '更新了协作设置',
    k4_notice_updated: '更新了协作公告',
    k4_todo_created: '新建了待办',
    k4_todo_updated: '修改了待办',
    k4_todo_done: '完成了待办',
    k4_todo_undone: '把待办改回了未完成',
    k4_todo_assigned: '改了待办的负责人',
    k4_todo_recat: '改了待办的分类',
    k4_todo_deleted: '删除了待办',
    k4_save_work: '保存了作品',
    k4_recall_request: '发起了唤回',
    k4_recall_response: '回应了唤回'
};
function k4AppendLog(projectId, data) {
    if (!projectId || !data || !K4_LOG_TYPES[data.type]) return;
    // ★ 图片消息、撤回消息一律不进日志
    if (data.image || data.msgType === 'image' || data.kind === 'image') return;
    try {
        // ★ 2026-09-19：操作人兜底——广播里往往只有 id（清空/改设置/待办 都只有 xxxId），
        //   这里统一补齐昵称，能查到 users 就用 users 里的，查不到再用客户端带过来的名字。
        const who = (data.user && (data.user.id || data.user.userId))
            || data.clearedBy || data.updatedBy || data.by || data.fromId
            || (data.todo && (data.todo.createdBy || data.todo.completedBy)) || '';
        let name = (data.user && (data.user.nickname || data.user.name))
            || data.clearedByName || data.updatedByName || data.byName || data.fromName || '';
        if (!name && who) {
            try {
                const u = (_readUsersCached() || []).find(x => x && _ccUidEq(x.id, who));
                if (u && u.nickname) name = String(u.nickname);
            } catch (e) {}
        }
        if (!name && who) name = String(who);   // 实在没有昵称也别留空，至少显示 ID
        let text = K4_LOG_TYPES[data.type];
        // ★ 2026-09-20：待办类日志统一带上内容（没写内容就不拼冒号，免得出现「修改了待办：」）
        if (data.todo && data.todo.text && /^k4_todo_/.test(String(data.type))) {
            text += '：' + String(data.todo.text).slice(0, 40);
        }
        if (data.type === 'k4_notice_updated') text = '更新了协作公告';
        let list = k4Read(projectId, 'log');
        if (!Array.isArray(list)) list = [];
        // ★ 超期（144 小时）与历史遗留的撤回类记录直接剔除
        const cutoff = Date.now() - K4_LOG_RETENTION_MS;
        list = list.filter(function (x) { return x && x.t && x.t >= cutoff && !_k4IsNoiseLog(x); });
        list.push({ t: (data.t || Date.now()), type: data.type, by: String(who || ''), name: String(name || ''), text: text });
        if (list.length > 500) list.splice(0, list.length - 500);
        k4Write(projectId, 'log', list);
    } catch (e) {}
}

// ★ 撤回类 / 图片类日志都是噪音：不下发、不展示
function _k4IsNoiseLog(x) {
    if (!x) return true;
    if (x.type === 'k4_msg_recalled' || x.type === 'k4_dm_recalled') return true;
    if (x.image || x.msgType === 'image') return true;
    if (x.text && (/撤回了一条消息|撤回了一条私聊/.test(String(x.text)))) return true;
    return false;
}

// 读取协作日志（K4 面板用）—— 只回 144 小时内的记录
app.get('/api/kitten4/collab/:projectId/log', (req, res) => {
    const projectId = req.params.projectId;
    if (!projectId) return res.status(400).json({ success: false, msg: '缺少 projectId' });
    const limit = Math.min(parseInt(req.query.limit) || 200, 500);
    let list = k4Read(projectId, 'log');
    if (!Array.isArray(list)) list = [];
    const cutoff = Date.now() - K4_LOG_RETENTION_MS;
    list = list.filter(function (x) { return x && x.t && x.t >= cutoff && !_k4IsNoiseLog(x); });
    list = list.slice(-limit).reverse();
    res.json({ success: true, count: list.length, retentionHours: 144, log: list });
});

// 获取消息
/* ★★★ 2026-11-08 根治 projectId=null 污染：插件在空白作品（URL 没有 #ID）
   会把 null 拼进路径，服务器曾据此写出 notice_null.json、并被首个用户「认领」
   → 之后所有人打开编辑器都看到同一条须知，且改不动（403）。
   编程猫作品 ID 永远是纯数字，非数字一律 400。 */
app.use('/api/kitten4', function (req, res, next) {
    try {
        var segs = String(req.path || '').split('/').filter(Boolean);
        // 只检查「带项目 ID」的路径：第一段后跟的那一段
        var withId = ['notice', 'settings', 'messages', 'todos', 'collaborators', 'collab', 'work-info'];
        if (segs.length >= 2 && withId.indexOf(String(segs[0]).toLowerCase()) >= 0) {
            var pid = String(segs[1] || '');
            if (!/^[0-9]{2,20}$/.test(pid)) {
                console.log('[SEC][K4] 拒绝非法 projectId=' + JSON.stringify(pid) + ' path=' + req.path);
                return res.status(400).json({ error: 'bad_project_id', msg: '无效的作品 ID' });
            }
        }
    } catch (e) {}
    next();
});

app.get('/api/kitten4/messages/:projectId', (req, res) => {
    const since = parseInt(req.query.since) || 0;
    let msgs = k4Read(req.params.projectId, 'messages');
    // 过滤已过期和撤回的消息
    const now = Date.now();
    msgs = msgs.filter(m => m.expiresAt > now && !m.recalled && !m.deleted);
    if (since > 0) msgs = msgs.filter(m => m.time > since);
    res.json({ messages: msgs });
});

// 发送消息（同时支持单数/复数两种 URL）
app.post('/api/kitten4/message/:projectId', (req, res) => { sendK4Message(req, res); });
// ===== ★ 2026-09-19：全局消息搜索（公共频道 + 我的私聊 + 指定 K4 项目的协作消息）=====
// 必须带身份：私聊只搜「和我有关」的（senderId 或 to 是我），不泄露别人之间的私聊。
app.get('/api/codemao/search', function (req, res) {
    const q = String(req.query.q || '').trim().toLowerCase();
    const limit = Math.min(parseInt(req.query.limit) || 40, 100);
    const projectId = String(req.query.projectId || '').trim();
    const scope = String(req.query.scope || 'all');
    const me = _reqUid(req);
    if (!me) return res.status(403).json({ success: false, msg: '无权搜索' });
    if (!q) return res.json({ success: true, count: 0, results: [] });
    const results = [];
    const hit = function (m) { return String(m && m.text || '').toLowerCase().indexOf(q) >= 0; };
    const push = function (kind, m, extra) {
        results.push(Object.assign({
            kind: kind,
            id: m.id || '',
            text: String(m.text || '').slice(0, 160),
            senderId: String(m.senderId || ''),
            senderName: m.senderName || '',
            time: m.time || m.createdAt || 0,
            quote: m.quote || null
        }, extra || {}));
    };
    try {
        if (scope === 'all' || scope === 'public' || scope === 'dm') {
            const msgs = readData('messages') || [];
            msgs.forEach(function (m) {
                if (!m || m.deleted || m.recalled || !hit(m)) return;
                if (!m.to) { if (scope !== 'dm') push('public', m); return; }
                if (scope === 'public') return;
                const mine = _ccUidEq(m.senderId, me) || _ccUidEq(m.to, me);   // ★ CC 层 v2
                if (!mine) return;
                push('dm', m, { withId: _ccUidEq(m.senderId, me) ? String(m.to) : String(m.senderId) });
            });
        }
        if (projectId && (scope === 'all' || scope === 'k4')) {
            (k4Read(projectId, 'messages') || []).forEach(function (m) {
                if (!m || m.deleted || m.recalled || !hit(m)) return;
                push('k4', m, { projectId: projectId });
            });
            try {
                const pid = safeFile(projectId);
                if (pid) {
                    fs.readdirSync(K4_DIR).forEach(function (fn) {
                        if (fn.indexOf('dm_') !== 0 || fn.indexOf('_' + pid + '.json') < 0) return;
                        const type = fn.replace('_' + pid + '.json', '');
                        (k4Read(projectId, type) || []).forEach(function (m) {
                            if (!m || m.deleted || m.recalled || !hit(m)) return;
                            const mine = _ccUidEq(m.senderId, me) || _ccUidEq(m.to, me);
                            if (!mine) return;
                            push('k4dm', m, { projectId: projectId, withId: _ccUidEq(m.senderId, me) ? String(m.to) : String(m.senderId) });
                        });
                    });
                }
            } catch (e) {}
        }
    } catch (e) { console.log('[SEARCH] fail:', e.message); }
    results.sort(function (a, b) { return b.time - a.time; });
    res.json({ success: true, count: results.length, results: results.slice(0, limit) });
});

// ===== ★ 2026-09-19：举报申诉（举报人或被举报人对处理结果有异议）=====
app.post('/api/codemao/reports/:id/appeal', function (req, res) {
    const me = _reqUid(req);
    if (!me) return res.status(403).json({ success: false, msg: '请先登录后再申诉' });
    const id = String(req.params.id || '');
    const note = String((req.body && req.body.note) || '').trim().slice(0, 500);
    if (!note) return res.status(400).json({ success: false, msg: '请填写申诉理由' });
    let reports = readData('reports');
    if (!Array.isArray(reports)) reports = [];
    const rp = reports.find(function (r) { return String(r.id) === id; });
    if (!rp) return res.status(404).json({ success: false, msg: '举报记录不存在' });
    if (!_ccUidEq(rp.reporterId, me) && !_ccUidEq(rp.targetId, me)) {
        return res.status(403).json({ success: false, msg: '无权申诉该记录' });
    }
    rp.appeals = Array.isArray(rp.appeals) ? rp.appeals : [];
    if (rp.appeals.some(function (a) { return _ccUidEq(a.byId, me) && a.status === 'pending'; })) {   // ★ CC 层 v2
        return res.status(409).json({ success: false, msg: '你的申诉正在处理中，请耐心等待' });
    }
    rp.appeals.push({ byId: String(me), note: note, createdAt: Date.now(), status: 'pending' });
    writeData('reports', reports);
    // 通知所有管理员
    try {
        const ad = loadAdminUsers();
        (ad.admins || []).forEach(function (a) {
            addNotification({
                toUserId: String(a.id),
                type: 'report_appeal',
                title: '收到一条举报申诉',
                body: '举报 ' + id + ' 的当事人提交了申诉：' + note.slice(0, 120),
                link: '/reports/'
            });
        });
    } catch (e) {}
    res.json({ success: true, msg: '申诉已提交，管理员会尽快核实' });
});

// ===== ★ 2026-09-19：管理端申诉处理（回复申诉 + 可同步解除处罚）=====
app.get('/api/codemao/admin/appeals', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const reports = readData('reports') || [];
    const pending = [];
    reports.forEach(function (r) {
        if (!r || !Array.isArray(r.appeals)) return;
        r.appeals.forEach(function (a) {
            if (!a || a.status !== 'pending') return;
            pending.push({
                reportId: String(r.id), byId: String(a.byId), note: a.note || '', createdAt: a.createdAt || 0,
                reason: r.reason || '', handledAction: r.action || '', adminNote: r.adminNote || '',
                reporterId: String(r.reporterId || ''), targetId: String(r.targetId || ''),
                textSnippet: String(r.textSnippet || '').slice(0, 200), resolvedAt: r.resolvedAt || 0
            });
        });
    });
    pending.sort(function (a, b) { return (b.createdAt || 0) - (a.createdAt || 0); });
    // 处罚状态：让管理员知道「该不该解除」
    const now = Date.now();
    const puns = _readPunishments();
    pending.forEach(function (a) {
        const p = puns.find(function (x) { return x && String(x.userId) === a.byId && x.status === 'active' && (x.until === 0 || x.until > now); });
        a.punishment = p ? { id: p.id, type: p.type, until: p.until, reason: p.reason || '' } : null;
    });
    res.json({ success: true, count: pending.length, appeals: pending.slice(0, 100) });
});

app.post('/api/codemao/admin/appeals/:id/resolve', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const admin = getAdmin(req);
    const b = req.body || {};
    const byId = String(b.byId || '');
    const decision = String(b.decision || '');
    const note = String(b.note || '').trim().slice(0, 300);
    const lift = !!b.lift;
    if (!byId) return res.status(400).json({ error: 'need_appellant' });
    if (decision !== 'accept' && decision !== 'reject') return res.status(400).json({ error: 'bad_decision' });
    if (!note) return res.status(400).json({ error: 'reason_required' });
    const reports = readData('reports') || [];
    const rp = reports.find(function (r) { return String(r.id) === String(req.params.id); });
    if (!rp) return res.status(404).json({ error: 'not_found' });
    rp.appeals = Array.isArray(rp.appeals) ? rp.appeals : [];
    const a = rp.appeals.find(function (x) { return String(x.byId) === byId && x.status === 'pending'; });
    if (!a) return res.status(404).json({ error: 'appeal_not_found' });
    a.status = decision === 'accept' ? 'accepted' : 'rejected';
    a.resolvedAt = Date.now(); a.resolvedBy = admin.id; a.adminReply = note;
    let lifted = null;
    if (decision === 'accept' && lift) { lifted = _liftUserPunishment(byId, '申诉受理：' + note); a.lifted = !!lifted; }
    writeData('reports', reports);
    try {
        addNotification({
            toUserId: byId, type: 'report_appeal_result',
            title: decision === 'accept' ? '申诉已受理' : '申诉未通过',
            body: (decision === 'accept' ? '管理员已受理你的申诉：' : '你的申诉经复核未通过：') + note + (lifted ? '（相关处罚已解除）' : ''),
            read: false
        });
    } catch (e) {}
    try {
        const other = String(rp.reporterId) === byId ? String(rp.targetId || '') : String(rp.reporterId || '');
        if (other) addNotification({ toUserId: other, type: 'report_appeal_result', title: '相关举报的申诉已处理', body: '该记录的申诉已' + (decision === 'accept' ? '受理' : '驳回') + '：' + note, read: false });
    } catch (e) {}
    res.json({ success: true, lifted: !!lifted, punishment: lifted ? { id: lifted.id, type: lifted.type } : null });
});

app.post('/api/kitten4/messages/:projectId', (req, res) => { sendK4Message(req, res); });

function sendK4Message(req, res) {
    const _b = req.body || {};
    let { projectId, senderId, senderName, senderAvatar, text, image } = _b;
    /* ★★★ dev325 修「发消息送开源积木都显示失败」：
       旧校验 `(!text && !image)` 完全不认积木 —— 纯积木消息 text 为空、image 为空，
       一律返回 400 missing fields，客户端只看到「发送失败」。
       WS 路径（k4_message）早已是 `!text && !image && !block`，HTTP 这里漏了。
       现在先把 block 清洗出来，校验和入库复用同一份结果（避免重复清洗大 HTML）。 */
    const _blk = blockSanitize.cleanBlock(_b.block);
    if (!projectId || !senderId || (!text && !image && !_blk)) return res.status(400).json({ error: 'missing fields' });
    /* ★ 2026-10-11 安全加固：
     *   ① 身份只认服务端会话，body 里的 senderId 必须与之相符 —— 否则任何人都能
     *      顶着别人的昵称头像在别人的项目里发消息。
     *   ② 补限流（原来完全没有）：不限制的话刷 500 条就能把项目正常聊天记录整段挤掉。
     *   ③ 补文本长度上限（原来单条能塞任意大）。 */
    const _me = _strictUid(req, res, senderId, 'k4-send-message', true);
    if (!_me) return;
    senderId = _me;
    if (!rateLimit('k4msg_' + _me, 40, 60 * 1000)) {
        return res.status(429).json({ error: 'too_fast', msg: '发言太快了，缓一缓（每分钟最多 40 条）' });
    }
    if (typeof text === 'string' && text.length > 2000) text = text.slice(0, 2000);   /* ★ dev331：消息上限 2000 字（200→2000，与客户端同步放宽） */
    const _punGateH = _activePunishment(senderId);
    if (_punGateH) return res.status(403).json({ error: 'muted', ptype: _punGateH.type, until: _punGateH.until, reason: _punGateH.reason });

    // 敏感词打码（命中则替换为***，放行并标记）
    const t = text || '';
    const mod = checkModeration(t, 'kitten4聊天消息');
    const cleanText = mod.masked;

    const now = Date.now();
    const msg = {
        id: now + '_' + Math.random().toString(36).substr(2, 6),
        projectId,
        senderId,
        senderName: senderName || '未知',
        senderAvatar: senderAvatar || '',
        text: cleanText,
        origText: t,
        image: image || '',
        block: _blk,   // ★ dev325：复用上面已清洗的结果（原为再次 cleanBlock(req.body.block)）
        quote: _cleanQuote(req.body && req.body.quote),
        // ★ 2026-09-19：@所有人（仅作者可发，服务端只做透传，客户端决定提醒强度）
        atAll: !!(req.body && req.body.atAll),
        time: now,
        expiresAt: now + 24 * 60 * 60 * 1000, // 24小时后过期
        recalled: false
    };
    let msgs = k4Read(projectId, 'messages');
    msgs.push(msg);
    // 最多保留500条，删除溢出消息的图片
    if (msgs.length > 500) {
        const removed = msgs.splice(0, msgs.length - 500);
        removed.forEach(m => { if (m.image) deleteChatImage(m.image); });
    }
    k4Write(projectId, 'messages', msgs);
    console.log(`[K4] 💬 ${senderName} 在项目 ${projectId} 发送了消息`);
    // 通过WebSocket广播给所有订阅者
    k4Broadcast(projectId, { type: 'k4_new_message', projectId, message: msg });
    res.json({ success: true, message: msg, moderated: mod.moderated });
}

// 撤回消息（仅发送者自己可撤回）
app.post('/api/kitten4/recall/:projectId/:msgId', (req, res) => {
    const { senderId } = req.body || {};
    if (!senderId) return res.status(400).json({ error: 'need senderId' });
    // ★ 2026-10-11：撤回也必须证明「你就是发送者本人」，否则可以替别人撤回消息
    const _me = _strictUid(req, res, senderId, 'k4-recall', true);
    if (!_me) return;
    let msgs = k4Read(req.params.projectId, 'messages');
    let found = false;
    let recalledImage = '';
    msgs.forEach(m => {
        if (m.id === req.params.msgId && m.senderId === senderId) {
            recalledImage = m.image || '';
            m.recalled = true;
            found = true;
        }
    });
    if (found) {
        if (recalledImage) deleteChatImage(recalledImage);
        k4Write(req.params.projectId, 'messages', msgs);
        k4Broadcast(req.params.projectId, { type: 'k4_msg_recalled', projectId: req.params.projectId, msgId: req.params.msgId });
        res.json({ success: true });
    } else {
        res.status(404).json({ error: 'not found or no permission' });
    }
});

// DM撤回
app.post('/api/kitten4/recall-dm/:projectId/:convKey/:msgId', (req, res) => {
    const { senderId } = req.body || {};
    if (!senderId) return res.status(400).json({ error: 'need senderId' });
    // ★ 2026-10-11：同 recall —— 必须证明是发送者本人
    if (!_strictUid(req, res, senderId, 'k4-recall-dm', true)) return;
    let dms = k4Read(req.params.projectId, 'dm_' + req.params.convKey);
    let found = false;
    let recalledImage = '';
    dms.forEach(m => {
        if (m.id === req.params.msgId && m.fromId === senderId) {
            recalledImage = m.image || '';
            m.recalled = true;
            found = true;
        }
    });
    if (found) {
        if (recalledImage) deleteChatImage(recalledImage);
        k4Write(req.params.projectId, 'dm_' + req.params.convKey, dms);
        k4Broadcast(req.params.projectId, { type: 'k4_dm_recalled', projectId: req.params.projectId, convKey: req.params.convKey, msgId: req.params.msgId });
        res.json({ success: true });
    } else {
        res.status(404).json({ error: 'not found or no permission' });
    }
});

// 清空协作聊天记录（仅发起者）
// ★ 2026-10-11 安全加固：原实现注释写着「仅发起者」但**代码里根本没校验**，
//   任何人 POST 一个 authorId 就能清空任意项目的全部聊天记录（还连带删图）。
//   现在：会话身份 + 身份一致 + 项目归属，三重闸。
app.post('/api/kitten4/clear-messages/:projectId', (req, res) => {
    const { authorId } = req.body || {};
    if (!authorId) return res.status(400).json({ error: 'need authorId' });
    const _pid = safeFile(req.params.projectId);
    if (!_pid) return res.status(400).json({ error: 'invalid projectId' });
    const _me = _k4OwnerGuard(req, res, _pid, authorId, 'clear-messages');
    if (!_me) return;
    req.params.projectId = _pid;
    const msgs = k4Read(req.params.projectId, 'messages');
    msgs.forEach(m => { if (m.image) deleteChatImage(m.image); });
    k4Write(req.params.projectId, 'messages', []);
    k4Broadcast(req.params.projectId, { type: 'k4_messages_cleared', projectId: req.params.projectId, clearedBy: authorId, clearedByName: (req.body && req.body.authorName) || '' });
    console.log(`[K4] 🧹 发起者 ${authorId} 清空了项目 ${req.params.projectId} 的聊天记录（含 ${msgs.filter(m=>m.image).length} 张图片）`);
    res.json({ success: true });
});

// 获取协作邀请码（安全方案，不修改作品状态）
app.post('/api/kitten4/add-collaborator/:projectId', async (req, res) => {
    const { cookie } = req.body || {};
    if (!cookie) return res.status(400).json({ error: 'need cookie' });
    const pid = req.params.projectId;
    const hdrs = { 'Cookie': cookie, 'Content-Type': 'application/json', 'User-Agent': 'Mozilla/5.0' };
    try {
        const r = await fetch(`https://socketcoll.codemao.cn/coll/kitten/collaborator/code/${pid}`, {
            method: 'GET', headers: hdrs
        });
        const txt = await r.text();
        let json;
        try { json = JSON.parse(txt); } catch(e) { json = { raw: txt }; }
        if (json.code === 200 && json.data && json.data.invite_code) {
            return res.json({ success: true, invite_code: json.data.invite_code });
        }
        res.json({ success: false, msg: json.msg || '获取邀请码失败' });
    } catch(e) {
        res.json({ success: false, msg: e.message });
    }
});

// 通过邀请码加入协作（POST /coll/kitten/collaborator/code/add-collaborator）
// 这是 kitten4 官方前端使用的 API，不修改协作开关状态
app.post('/api/kitten4/join-by-code', async (req, res) => {
    const { cookie, invite_code } = req.body || {};
    if (!cookie || !invite_code) return res.status(400).json({ error: 'need cookie and invite_code' });
    const hdrs = { 'Cookie': cookie, 'Content-Type': 'application/json', 'User-Agent': 'Mozilla/5.0', 'Referer': 'https://kitten4.codemao.cn/' };
    try {
        const controller = new AbortController();
        const timeoutId = setTimeout(() => controller.abort(), 10000);
        const r = await fetch(`https://socketcoll.codemao.cn/coll/kitten/collaborator/code/add-collaborator`, {
            method: 'POST', headers: hdrs,
            body: JSON.stringify({ invite_code: invite_code }),
            signal: controller.signal
        });
        clearTimeout(timeoutId);
        const txt = await r.text();
        console.log(`[K4] 邀请码加入协作响应: ${txt.substring(0, 200)}`);
        let json;
        try { json = JSON.parse(txt); } catch(e) { json = { raw: txt, code: r.status }; }
        if (json.code === 200) {
            return res.json({ success: true, data: json.data });
        }
        res.json({ success: false, msg: json.msg || `加入失败(${r.status})`, detail: json });
    } catch(e) {
        if (e.name === 'AbortError') {
            console.error(`[K4] 邀请码加入协作超时`);
            return res.json({ success: false, msg: '请求超时，请重试' });
        }
        console.error(`[K4] 邀请码加入协作异常:`, e.message);
        res.json({ success: false, msg: e.message });
    }
});

// 通过作者Cookie添加协作者（官方API: PUT /coll/kitten/collaborator/{projectId}）
// 注意：{projectId}在URL中，API通过Cookie识别当前用户，将当前用户添加为协作者
// 通过作者Cookie开启协作（官方API: POST /coll/kitten/{projectId}）
app.post('/api/kitten4/enable-collab', async (req, res) => {
    const { cookie, projectId } = req.body || {};
    if (!cookie || !projectId) return res.status(400).json({ error: 'need cookie and projectId' });
    const hdrs = {
        'Cookie': cookie,
        'Content-Type': 'application/json',
        'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36',
        'Referer': 'https://kitten4.codemao.cn/',
        'Origin': 'https://kitten4.codemao.cn'
    };
    try {
        const controller = new AbortController();
        const timeoutId = setTimeout(() => controller.abort(), 10000);
        const r = await fetch(`https://socketcoll.codemao.cn/coll/kitten/${projectId}`, {
            method: 'POST', headers: hdrs, body: '',
            signal: controller.signal
        });
        clearTimeout(timeoutId);
        const txt = await r.text();
        console.log(`[K4] 开启协作响应(${r.status}): ${txt.substring(0, 200)}`);
        let json;
        try { json = JSON.parse(txt); } catch(e) { json = { raw: txt, code: r.status }; }
        res.json({ success: json.code === 200, detail: json });
    } catch(e) {
        console.error(`[K4] 开启协作异常:`, e.message);
        res.json({ success: false, error: e.message });
    }
});

// 加入协作（支持三种 joinMode：direct / apply / whitelist）
app.post('/api/kitten4/recruitment/join', async (req, res) => {
    const { cookie, workId, inviteCode, userId, joined, postId } = req.body || {};
    try { if (userId && postId) { var _rj = null; try { _rj = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, String(postId).replace(/[^0-9A-Za-z_-]/g,'')) + '.json')); } catch (eRj) {} if (_rj) _affTrack(String(userId), 'recruit', _rj.category, 4); } } catch (eA) {}

    // 查找帖子：只认「该作品最新创建的那张帖」（防旧 direct 帖盖掉新 whitelist 帖的白名单）
    // postId 仅在它确实是最新帖时生效，否则一律回退到最新帖，防止用旧帖 id 绕过白名单
    function findPostByWorkId(wid) {
        var latest = recruitPostLatestByWorkId(wid);
        if (latest) {
            if (postId && String(latest.post.id) !== String(postId)) {
                console.log('[JOIN] postId=' + postId + ' 不是 workId=' + wid + ' 的最新帖（' + latest.post.id + '），按最新帖判定');
            }
            return latest;
        }
        if (postId) return findRecruitPostById(postId);
        return null;
    }

    // 检查招募帖是否已被作者删除（_deleted_recruits.json 记录）→ 拒绝加入
    function isRecruitDeleted(workId) {
        try {
            const drFile = path.join(RECRUIT_DIR, '_deleted_recruits.json');
            const drList = JSON.parse(fs.readFileSync(drFile, 'utf-8'));
            // ★ 关键修复：即使 _deleted_recruits.json 有记录，
            // 如果帖子 JSON 文件实际存在（说明是删除后重建的），也不算已删除
            const postFile = path.join(RECRUIT_DIR, fs.readdirSync(RECRUIT_DIR).find(f => f.endsWith('.json') && !f.startsWith('_')));
            const hasLivePost = drList.some(function(x) { return x.workId === String(workId); }) && 
                fs.readdirSync(RECRUIT_DIR).some(function(f) {
                    if (f.startsWith('_') || !f.endsWith('.json')) return false;
                    try { 
                        var p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf-8')); 
                        return String(p.workId) === String(workId); 
                    } catch(e) { return false; }
                });
            if (hasLivePost) {
                console.log('[REC] workId=' + workId + ' 有删除记录但帖子文件存在，视为有效帖子');
                return false;
            }
            return drList.some(function(x) { return x.workId === String(workId) && (Date.now() - x.deletedAt) < 30 * 24 * 60 * 60 * 1000; });
        } catch(e) { return false; }
    }

    function savePost(fp, post) { fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf8'); }

    // 标记已招募用户
    function tagRecruitedUser(fp, post, uid) {
        if (!uid) return;
        try {
            // ★ 2026-11-04：写入前先归一成 ccUid（同一个人不再以两种 id 落进同一名单 → 重复）
            uid = _ccNormalizeUid(uid) || uid;
            if (!post.recruitedUsers) post.recruitedUsers = [];
            if (!post.recruitedUsers.some(function (x) { return _ccUidEq(x, uid); })) {
                post.recruitedUsers.push(String(uid));
            }
            // 记录"曾真正加入过 kitten4 协作"的用户：用于区分"批准但从未加入"(可 rejoin)
            // 与"批准后又退出"(必须重新申请)，关闭退出后仍可免申请直连的后门
            if (!post.everJoinedUsers) post.everJoinedUsers = [];
            if (!post.everJoinedUsers.some(function (x) { return _ccUidEq(x, uid); })) {
                post.everJoinedUsers.push(String(uid));
            }
            savePost(fp, post);
            console.log(`[REC] tagged workId=${workId} userId=${uid}`);
        } catch(e) { console.log(`[REC] tag err: ${e.message}`); }
    }

    // —— 浏览器直连模式 ——
    if (joined === true) {
        var result = findPostByWorkId(workId);
        if (!result) return res.json({ success: false, msg: '\u672a\u627e\u5230\u8be5\u4f5c\u54c1\u7684\u62db\u52df\u5e16' });
        var post = result.post, fp = result.fp;
        // ★ 招募帖已删除则拒绝（防止删后仍绕过申请进 Kitten4 项目）
        if (isRecruitDeleted(workId)) return res.json({ success: false, method: 'recruit-deleted', msg: '该招募贴已被作者删除，无法加入协作' });
        if (!post.joinMode) post.joinMode = 'direct';
        if (!post.applications) post.applications = [];
        if (!post.allowedUserIds) post.allowedUserIds = [];
        if (!post.recruitedUsers) post.recruitedUsers = [];
        if (!post.removedUsers) post.removedUsers = [];
        // 作者已将该用户移出「直接放行」名单：禁止任何免申请直连，强制走申请流程
        // ★ 2026-11-04：名单比对按 ccUid 归一（旧数据存的是编程猫 uid，userId 现在可能是 ccUid）
        var _blocked = (post.removedUsers || []).some(function (x) { return _ccUidEq(x, userId); });
        // browser-joined 时返回的「进入协作」网关链接（隐藏 invite_code，走 email-join 过渡页）
        var _joinInviteUrl = (_siteBase() || 'https://codechat.codemao.64mowan.top') + '/api/kitten4/recruitment/email-join/' + makeEmailJoinToken(post.id, String(userId));

        // 缺失 joinMode 默认按 apply 处理（更严格：不在协作者名单就必须申请，不默认免申请直连）
        var mode = post.joinMode || 'apply';

        // whitelist: \u6821\u9a8c\u767d\u540d\u5355
        if (mode === 'whitelist') {
            if (!(post.allowedUserIds || []).some(function (x) { return _ccUidEq(x, userId); }))
                return res.json({ success: false, msg: '\u8be5\u62db\u52df\u5e16\u4ec5\u9650\u7279\u5b9a\u7528\u6237\u52a0\u5165', code: 'not-in-whitelist' });
            mode = 'direct';
        }

        // apply / direct 统一走协作者名单校验：在名单→直连；不在名单→一律重新申请（无例外）。
        // direct 模式不再享有"免申请直连"特权——是否准入完全由 kitten4 真实协作者名单决定。
        if (_blocked && (mode === 'direct' || mode === 'whitelist')) mode = 'apply';
        // 已招募用户（无论 direct/apply）：直接放行，绝不再创建新申请
        // ★ 2026-11-04：recruitedUsers 里可能还是旧编程猫 uid，而 userId 已是 ccUid →
        //   严格 indexOf 判「没被招募」→ 逼已通过的人重新申请。改同人判定。
        if ((post.recruitedUsers || []).some(function (x) { return _ccUidEq(x, userId); })) {
            tagRecruitedUser(fp, post, userId);
            return res.json({ success: true, method: 'browser-joined', msg: '你已在协作中', inviteUrl: _joinInviteUrl });
        }
        if (mode === 'apply' || mode === 'direct') {
            // ★ direct 模式：开放直连——点击即直接加入协作，任何人可进，不查协作者名单
            if (mode === 'direct') {
                tagRecruitedUser(fp, post, userId);
                try {
                    var aid = post.authorId;
                    if (aid && String(aid) !== String(userId)) {
                        var ju = readData('users').find(function(x){return x.id===String(userId)});
                        var jn = (ju&&ju.nickname)||('\u7528\u6237'+userId);
                        sendEmailToUser(String(aid),'\u3010CodeChat\u3011'+jn+' \u901a\u8fc7\u62db\u52df\u5e16\u52a0\u5165\u4e86\u4f60\u7684\u534f\u4f5c\u300e'+(post.workName||'\u4f5c\u54c1')+'\u300f',
                            function(r,s){return renderInviteEmailHtml({name:r.name,inviterName:jn,inviterAvatar:(ju&&ju.avatar)||'',projectTitle:post.workName||'\u4f5c\u54c1',projectLink:s?(s+'/recruit/'+post.id):'',siteUrl:s,type:'join'});},'join'
                        ).then(function(){console.log('[MAIL] join sent')}).catch(function(e){console.log('[MAIL] fail:',e.message)});
                    }
                } catch(e){console.log('[REC] join err:',e.message)}
                return res.json({ success: true, method: 'browser-joined', inviteUrl: _joinInviteUrl });
            }
            var realCollab = readRecruitCollaborators(post.workId);
            // ★ 2026-11-04：K4 名单里是「编程猫/K4 uid」，userId 现在可能是 ccUid →
            //   严格比较判「不在名单」→ 已通过的人每次加入都被逼重新申请。改同人判定。
            var isRealCollaborator = realCollab.some(function(c) { return _ccUidEq(c.id, userId); });
            console.log('[JOIN] apply 判定 workId=' + post.workId + ' userId=' + userId + ' 协作者名单人数=' + realCollab.length + ' 在名单=' + isRealCollaborator + ' blocked=' + _blocked);
            // ★ 关键修复：被作者从「已同意名单」移除的用户，即使仍是 Kitten4 项目真实协作者，也必须重新申请
            if (isRealCollaborator && !_blocked) {
                tagRecruitedUser(fp, post, userId);
                return res.json({ success: true, method: 'browser-joined', msg: '\u5df2\u52a0\u5165\u534f\u4f5c', inviteUrl: _joinInviteUrl });
            }

            // ★ 检查是否有已批准的申请（审批通过但尚未进协作者名单/尚未真正加入）→ 直接放行
            // 注意：旧数据里 applicantId 可能是数字，必须用 String() 双方转换后再比较，否则严格 === 失败会导致每次加入都新建申请
            var approvedApp = post.applications.find(function(a) { return _ccUidEq(a.applicantId, userId) && a.status === 'approved'; });
            if (approvedApp && !_blocked) {
                console.log('[JOIN] apply 用户有已批准申请 appId=' + approvedApp.id + ' → 直接放行加入');
                tagRecruitedUser(fp, post, userId);
                return res.json({ success: true, method: 'browser-joined', msg: '\u5ba1\u6279\u5df2\u901a\u8fc7\uff0c\u53ef\u76f4\u63a5\u52a0\u5165', inviteUrl: _joinInviteUrl });
            }

            // ★ 申请去重：7天内只能申请一次（审批人操作前不可重复发）
            var APP_COOLDOWN_MS = 7 * 24 * 60 * 60 * 1000; // 7天
            var now = Date.now();
            var existingApps = post.applications.filter(function(a) { return _ccUidEq(a.applicantId, userId); });
            if (existingApps.length > 0) {
                // 有 pending 的 → 已申请等待中
                var pendingApp = existingApps.find(function(a) { return a.status === 'pending'; });
                if (pendingApp) return res.json({ success: true, method: 'already-applied', msg: '\u4f60\u5df2\u63d0\u4ea4\u8fc7\u7533\u8bf7\uff0c\u8bf7\u7b49\u5f85\u5ba1\u6279' });

                // 全部是 approved/rejected → 检查时间
                var latestApp = existingApps.reduce(function(latest, a) { return (!latest || a.createdAt > latest.createdAt) ? a : latest; }, null);
                if (latestApp && (now - latestApp.createdAt < APP_COOLDOWN_MS)) {
                    var daysLeft = Math.ceil((APP_COOLDOWN_MS - (now - latestApp.createdAt)) / (24 * 60 * 60 * 1000));
                    var rejectedOne = existingApps.find(function(a) { return a.status === 'rejected'; });
                    if (rejectedOne && !_blocked) {
                        return res.json({ success: false, method: 'cooldown-rejected', msg: '\u4f60\u7684\u7533\u8bf7\u88ab\u62d2\u7edd\u4e86\uff0c' + daysLeft + '\u5929\u540e\u53ef\u91cd\u65b0\u7533\u8bf7' });
                    }
                    // 全部 approved（被作者移除的用户不自动放行，需重新申请）→ 放行
                    if (!_blocked) return res.json({ success: true, method: 'browser-joined', msg: '\u5ba1\u6279\u5df2\u901a\u8fc7\uff0c\u53ef\u76f4\u63a5\u52a0\u5165', inviteUrl: _joinInviteUrl });
                    // _blocked 用户落到下方创建新申请（必须作者重新审批）
                }
                // 超过7天 → 可以重新申请，往下走创建新申请
                console.log('[JOIN] apply 历史申请超过7天，允许重新申请 userId=' + userId);
            }

            // ★ 移除后冷却：被作者从「已通过名单」移出的用户，立即允许重新申请（不设冷却期）
            // 之前 3 天冷却是反骚扰，但用户反馈"移除了还可以继续申请"才是合理期望
            if (_blocked) {
                console.log('[JOIN] apply 用户已被作者移除（_blocked），允许立即重新申请 userId=' + userId);
            }

            var au = readData('users').find(function(x) { return _ccUidEq(x.id, userId); });
            var app = {
                id: 'app_' + Date.now() + '_' + Math.random().toString(36).substr(2, 6),
                applicantId: String(userId),
                applicantName: (au && au.nickname) || ('\u7528\u6237' + userId),
                applicantAvatar: (au && au.avatar) || '',
                status: 'pending', createdAt: Date.now(), reviewedAt: null, reviewNote: ''
            };
            post.applications.push(app);
            savePost(fp, post);
            console.log(`[REC] new app: ${app.applicantName} -> ${post.workName} (${app.id})`);

            try { sendEmailToUser(String(post.authorId),
                '\u3010CodeChat\u3011\u6536\u5230\u65b0\u7684\u534f\u4f5c\u52a0\u5165\u7533\u8bf7\u300e' + (post.workName || '\u4f5c\u54c1') + '\u300f',
                function(r, s) { return renderApplyNoticeEmailHtml({ name: r.name, applicantName: app.applicantName, applicantAvatar: app.applicantAvatar, projectTitle: post.workName || '\u4f5c\u54c1', postId: post.id, appId: app.id, postLink: s ? (s + '/recruit/' + post.id) : '', siteUrl: s }); }, 'apply'
            ).then(function(){console.log('[MAIL] apply notice sent')}).catch(function(e){console.log('[MAIL] fail:',e.message)});
            } catch(e){console.log('[REC] notice err:',e.message)}

            // 给作者写站内通知（触发前端 toast + 消息中心红点）
            try {
                var ab = _siteBase();
                addNotification({
                    toUserId: String(post.authorId),
                    type: 'application_received',
                    postId: post.id,
                    appId: app.id,
                    postTitle: post.workName || '作品',
                    authorName: app.applicantName,
                    inviteUrl: '',
                    postLink: ab + '/recruit/' + post.id,
                    createdAt: Date.now()
                });
                console.log('[NOTI] 作者收到新申请通知:', post.authorId);
            } catch(e) { console.log('[NOTI] author notify fail:', e.message); }

            return res.json({ success: true, method: 'applied', applicationId: app.id, msg: '\u7533\u8bf7\u5df2\u63d0\u4ea4' });
        }

        // （direct 模式的开放直连已在上面 if(mode==='direct') 分支处理并返回，此处不再重复）
    }

    // —— \u517c\u5bb9\u65e7\u8def\u5f84 ——// —— 兼容旧路径（带 cookie 直接代理）——（以下保持不变）
    if (!cookie || !workId) return res.status(400).json({ error: 'need cookie and workId' });
    // ★ 2026-09-13 安全：apply / whitelist 模式禁止走「用存储邀请码直连」旧路径，
    // 否则任何人只要拿到邀请码就能绕过审批/白名单加入。
    var _legacyPost = findPostByWorkId(workId);
    if (_legacyPost && (_legacyPost.post.joinMode === 'apply' || _legacyPost.post.joinMode === 'whitelist')) {
        return res.json({ success: false, method: 'need-modern-flow', needApproval: _legacyPost.post.joinMode === 'apply', msg: (_legacyPost.post.joinMode === 'whitelist' ? '该招募帖仅限特定用户加入' : '该招募帖需要作者审批后才能加入') });
    }
    const hdrs = { 'Cookie': cookie, 'Content-Type': 'application/json', 'User-Agent': 'Mozilla/5.0', 'Referer': 'https://kitten4.codemao.cn/' };

    // 先用帖子里存储的邀请码尝试
    if (inviteCode) {
        try {
            const r1 = await fetch(`https://socketcoll.codemao.cn/coll/kitten/collaborator/code/add-collaborator`, {
                method: 'POST', headers: hdrs,
                body: JSON.stringify({ invite_code: inviteCode }),
                signal: AbortSignal.timeout(8000)
            });
            const txt1 = await r1.text();
            let j1;
            try { j1 = JSON.parse(txt1); } catch(e) { j1 = { raw: txt1 }; }
            if (j1.code === 200) {
                console.log(`[REC] ✅ 用存储邀请码加入成功 workId=${workId}`);
                if (_legacyPost) tagRecruitedUser(_legacyPost.fp, _legacyPost.post, userId);
                return res.json({ success: true, method: 'stored-code', data: j1.data });
            }
            console.log(`[REC] ⚠️ 邀请码已过期: ${txt1.substring(0, 100)}`);
        } catch(e) {
            console.log(`[REC] ⚠️ 邀请码请求异常: ${e.message}`);
        }
    }

    // 邀请码过期，提示用户等待作者上线自动刷新
    return res.json({ success: false, msg: '邀请码已过期，请作者上线后自动刷新，或重新发布招募帖', codeExpired: true });
});

// ===== 作者移除「已通过/直接放行」名单中的用户（仅删除，绝不触碰 kitten4 真实协作房间）=====
app.post('/api/kitten4/recruitment/remove-user', async (req, res) => {
    const { postId, userId, authorId } = req.body || {};
    if (!safeFile(postId)) return res.status(400).json({ success: false, msg: '无效 postId' });
    if (!postId || !userId || !authorId) return res.status(400).json({ success: false, msg: '缺少参数' });
    // ★ 2026-09-14 安全：必须作者本人（cookie 身份 === authorId）
    if (!_reqSelf(req, authorId)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
    const fp = path.join(RECRUIT_DIR, postId + '.json');
    try {
        if (!fs.existsSync(fp)) return res.json({ success: false, msg: '招募帖不存在' });
        const post = JSON.parse(fs.readFileSync(fp, 'utf-8'));
        if (!_ccUidEq(authorId, post.authorId)) return res.json({ success: false, msg: '只有作者才能操作' });
        const uid = String(userId);
        if (!post.recruitedUsers) post.recruitedUsers = [];
        if (!post.everJoinedUsers) post.everJoinedUsers = [];
        if (!post.removedUsers) post.removedUsers = [];
        if (!post.applications) post.applications = [];
        // 从「直接放行」名单移除
        post.recruitedUsers = post.recruitedUsers.filter(x => String(x) !== uid);
        post.everJoinedUsers = post.everJoinedUsers.filter(x => String(x) !== uid);
        // 撤销其已批准申请（直接删除，不留历史记录）
        post.applications = post.applications.filter(function(a) {
            return !(String(a.applicantId) === uid && a.status === 'approved');
        });
        // 加入移除名单：后续禁止免申请直连，必须重新申请（记录移除时间用于冷却）
        if (post.removedUsers.indexOf(uid) === -1) post.removedUsers.push(uid);
        if (!post.removedAt) post.removedAt = {};
        post.removedAt[uid] = Date.now(); // 记录移除时间戳（用于 3 天重新申请冷却）
        fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf-8');
        console.log('[REC] 作者移除直接放行用户: post=' + postId + ' uid=' + uid);
        res.json({ success: true });
    } catch (e) {
        res.json({ success: false, msg: e.message });
    }
});

// 获取某作品通过招募加入的用户
app.get('/api/kitten4/recruitment/recruited-users/:workId', (req, res) => {
    const workId = req.params.workId;
    try {
        const hit = recruitPostLatestByWorkId(workId);
        res.json({ success: true, userIds: (hit && Array.isArray(hit.post.recruitedUsers)) ? hit.post.recruitedUsers : [] });
    } catch(e) {
        res.json({ success: false, userIds: [], msg: e.message });
    }
});

// 刷新用户所有招募帖的邀请码（作者上线时自动调用）
// 刷新邀请码：浏览器直接调编程猫API(自动带HttpOnly cookie)，只把结果(workId+newCode)发过来存储
app.post('/api/kitten4/recruitment/update-invite-code', async (req, res) => {
    const { workId, newCode } = req.body || {};
    if (!workId || !newCode) return res.status(400).json({ success: false, msg: '缺少参数' });
    // ★ 2026-09-14 安全：只有该作品的招募帖作者本人能回写邀请码（否则任何人可以把任意帖的邀请码改成自己的）
    var _iicPost = recruitPostLatestByWorkId(workId);
    if (!_iicPost || !_reqSelf(req, _iicPost.post.authorId)) {
        return res.status(403).json({ success: false, msg: '无权操作：只有作者本人可同步邀请码' });
    }
    // ★ 2026-09-13 安全：邀请码会被写进过渡页 HTML/JS，必须限制字符集
    if (!/^[A-Za-z0-9_-]{1,64}$/.test(String(newCode))) {
        return res.status(400).json({ success: false, msg: '邀请码格式非法' });
    }

    try {
        // ★ 2026-09-13：同一 workId 可能有多张帖（重复发布）→ 全部同步新邀请码，避免旧帖拿旧码
        const files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
        let found = false;
        for (const f of files) {
            const fp = path.join(RECRUIT_DIR, f);
            const post = JSON.parse(fs.readFileSync(fp, 'utf-8'));
            if (post.workId === workId) {
                post.inviteCode = newCode;
                post.inviteCodeCreatedAt = Date.now();
                post.updatedAt = Date.now();
                fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf-8');
                // ★ 2026-09-13：同步该帖已有分享链接的邀请码快照（避免链接列表/校验拿旧码）
                try {
                    var _slist = readData('share_joins');
                    var _ch = 0;
                    _slist.forEach(function(r) { if (String(r.postId) === String(post.id) && r.inviteCode !== newCode) { r.inviteCode = newCode; _ch++; } });
                    if (_ch) writeData('share_joins', _slist);
                } catch (e) {}
                found = true;
                console.log(`[REC] ✅ 邀请码更新(浏览器直推): workId=${workId} name="${post.workName}" code=${newCode}`);
            }
        }
        if (found) return res.json({ success: true });
        if (!found) return res.json({ success: false, msg: '未找到对应招募帖' });
    } catch(e) {
        console.log(`[REC] ❌ update-invite-code异常: ${e.message}`);
        return res.status(500).json({ success: false, msg: e.message });
    }
});

app.post('/api/kitten4/recruitment/refresh-invite-codes', async (req, res) => {
    const { cookie } = req.body || {};
    if (!cookie) return res.status(400).json({ error: 'need cookie' });
    
    const hdrs = { 'Cookie': cookie, 'User-Agent': 'Mozilla/5.0', 'Referer': 'https://kitten4.codemao.cn/' };
    const results = { refreshed: 0, failed: 0, total: 0, details: [] };

    try {
        // 获取当前用户信息
        let currentUserId = '';
        try {
            const ur = await fetch('https://api.codemao.cn/web/users/details', { headers: hdrs });
            const uj = await ur.json();
            if (uj && uj.id) currentUserId = String(uj.id);
        } catch(e) {
            return res.json({ success: false, msg: '获取用户信息失败' });
        }
        if (!currentUserId) return res.json({ success: false, msg: '未登录' });

        const files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
        results.total = files.length;

        for (const f of files) {
            try {
                const fp = path.join(RECRUIT_DIR, f);
                const post = JSON.parse(fs.readFileSync(fp, 'utf-8'));
                /* ★ dev369：归一化比较，否则作者在自己的「我的招募」里看不到自己的帖子 */
                if (!_ccUidEq(post.authorId, currentUserId)) continue;
                if (!post.workId) continue;

                // 获取新邀请码
                const cr = await fetch(`https://socketcoll.codemao.cn/coll/kitten/collaborator/code/${post.workId}`, {
                    headers: { 'Cookie': cookie, 'User-Agent': 'Mozilla/5.0', 'Referer': 'https://kitten4.codemao.cn/', 'Accept': 'application/json' }
                });
                const ctxt = await cr.text();
                let cj;
                try { cj = JSON.parse(ctxt); } catch(e) { cj = { raw: ctxt }; }
                const newCode = cj.data && cj.data.invite_code;

                if (newCode) {
                    // 只更新邀请码，不存储任何cookie
                    post.inviteCode = newCode;
                    post.updatedAt = Date.now();
                    fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf-8');
                    // ★ 2026-09-13：同步该帖分享链接的邀请码快照
                    try {
                        var _slist2 = readData('share_joins');
                        var _ch2 = 0;
                        _slist2.forEach(function(r) { if (String(r.postId) === String(post.id) && r.inviteCode !== newCode) { r.inviteCode = newCode; _ch2++; } });
                        if (_ch2) writeData('share_joins', _slist2);
                    } catch (e) {}
                    console.log(`[REC] ✅ 邀请码刷新成功: workId=${post.workId} name="${post.workName}"`);
                    results.refreshed++;
                    results.details.push({ workId: post.workId, workName: post.workName, status: 'ok' });
                } else {
                    console.log(`[REC] ⚠️ 获取新邀请码失败 workId=${post.workId}: ${ctxt.substring(0, 200)}`);
                    try { fs.appendFileSync(path.join(DATA_DIR, 'refresh_invite_log.txt'), `[${new Date().toISOString()}] 获取新码失败 workId=${post.workId} 原始响应=${ctxt.substring(0, 300)}\n`); } catch (e) {}
                    results.failed++;
                    results.details.push({ workId: post.workId, workName: post.workName, status: 'code_failed' });
                }
            } catch(e) {
                console.log(`[REC] ❌ 处理文件异常 ${f}: ${e.message}`);
                results.failed++;
            }
        }

        console.log(`[REC] 📊 邀请码刷新汇总: 总数=${results.total}, 已刷新=${results.refreshed}, 失败=${results.failed}`);
        // 落盘日志（stdout 在手动启动时丢失，便于事后诊断 socketcoll 是否返回新码）
        try {
            const logLine = `[${new Date().toISOString()}] 汇总: 总数=${results.total} 已刷新=${results.refreshed} 失败=${results.failed} | details=` + JSON.stringify(results.details) + '\n';
            fs.appendFileSync(path.join(DATA_DIR, 'refresh_invite_log.txt'), logLine);
        } catch (e) {}
        res.json({ success: true, data: results });
    } catch(e) {
        console.error(`[REC] ❌ 刷新邀请码异常:`, e.message);
        res.json({ success: false, msg: e.message });
    }
});

// ===== 协作者招聘 API =====
const RECRUIT_DIR = path.join(DATA_DIR, 'k4_recruit');
const RECRUIT_IMG_DIR = path.join(DATA_DIR, 'k4_recruit_images');
// 协作者名单：按作品 workId 维度存储（同一作品多次上报覆盖更新）
const RECRUIT_COLLAB_DIR = path.join(DATA_DIR, 'k4_recruit_collab');
if (!fs.existsSync(RECRUIT_DIR)) fs.mkdirSync(RECRUIT_DIR, { recursive: true });
if (!fs.existsSync(RECRUIT_IMG_DIR)) fs.mkdirSync(RECRUIT_IMG_DIR, { recursive: true });
if (!fs.existsSync(RECRUIT_COLLAB_DIR)) fs.mkdirSync(RECRUIT_COLLAB_DIR, { recursive: true });

// ★ 2026-09-13 安全修复：同一 workId 可能存在多张招募帖（重复发布 / 删除失败残留）。
// 之前按 readdirSync 顺序取「第一个」匹配帖 → 常取到旧的 direct 帖，导致 whitelist/apply 形同虚设
// （非白名单用户也能加入）。现在一律以「最新创建（createdAt 最大）」的帖子为准。
function _listRecruitPosts() {
    var out = [];
    try {
        fs.readdirSync(RECRUIT_DIR).forEach(function(f) {
            if (!f.endsWith('.json') || f.startsWith('_')) return;
            try {
                var p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf-8'));
                if (p && p.id) out.push({ f: f, fp: path.join(RECRUIT_DIR, f), post: p });
            } catch(e) {}
        });
    } catch(e) {}
    return out;
}
// 按 workId 找帖子（内部版）：多张时返回 createdAt 最大的一张（最新发布）
function recruitPostLatestByWorkId(wid) {
    var all = _listRecruitPosts().filter(function(x) { return String(x.post.workId) === String(wid); });
    if (!all.length) return null;
    all.sort(function(a, b) { return (b.post.createdAt || 0) - (a.post.createdAt || 0); });
    return all[0];
}
// 按 postId 精确找帖子（最可靠，用于加入时锁定用户点击的那一张帖）
function findRecruitPostById(pid) {
    if (!pid || !safeFile(pid)) return null;
    var fp = path.join(RECRUIT_DIR, pid + '.json');
    try {
        if (!fs.existsSync(fp)) return null;
        return { f: pid + '.json', fp: fp, post: JSON.parse(fs.readFileSync(fp, 'utf-8')) };
    } catch(e) { return null; }
}

// 读取某作品的协作者名单（返回 [{id,nickname,avatar}]）
function readRecruitCollaborators(workId) {
    const _wid = safeFile(workId);
    if (!_wid) return [];
    const fp = path.join(RECRUIT_COLLAB_DIR, _wid + '.json');
    if (!fs.existsSync(fp)) return [];
    try {
        const d = JSON.parse(fs.readFileSync(fp, 'utf-8'));
        return Array.isArray(d.collaborators) ? d.collaborators : [];
    } catch (e) { return []; }
}
// ★ 2026-11-04 修复（用户实拍「协作者怎么都重复了」）：
//   协作者名单里同一个人可能同时以「编程猫 uid」和「ccUid」存在（K4 平台抓的是旧 uid，
//   CodeChat 名单是 ccUid）→ 出口层按 ccUid 归一去重，优先保留资料更全的那条。
function _ccDedupeCollabs(list) {
    if (!Array.isArray(list)) return list;
    const byCanon = new Map();
    const out = [];
    list.forEach(function (c) {
        if (!c) return;
        const id = String(c.id != null ? c.id : (typeof c === 'string' ? c : ''));
        if (!id) { out.push(c); return; }
        const canon = _ccNormalizeUid(id);
        const prev = byCanon.get(canon);
        if (!prev) {
            const item = (typeof c === 'object') ? c : { id: id };
            byCanon.set(canon, item);
            out.push(item);
            return;
        }
        // 已有同人：资料补全 + 把 id 统一成 ccUid（有 ccUid 形态优先）
        if (/^9\d{9}$/.test(id)) prev.id = id;
        ['nickname', 'avatar'].forEach(function (f) {
            if ((!prev[f] || String(prev[f]).indexOf('用户') === 0) && c[f]) prev[f] = c[f];
        });
    });
    return out;
}
/* ★ 2026-11-04：纯 ID 字符串数组的 ccUid 归一去重（recruitedUsers/removedUsers 等）。
   同一个人可能同时有「编程猫 uid」和「ccUid」两个元素 → 统一成 ccUid 并去重。 */
function _ccDedupeIds(arr) {
    if (!Array.isArray(arr)) return arr;
    const seen = new Set();
    const out = [];
    arr.forEach(function (x) {
        const id = String(x == null ? '' : x);
        if (!id) return;
        const canon = _ccNormalizeUid(id) || id;
        if (seen.has(canon)) return;
        seen.add(canon);
        out.push(canon);
    });
    return out;
}
// 保存/覆盖某作品的协作者名单
// ⚠️ 2026-11-04 重要：这份名单存的是【K4 平台原始 uid】，K4 的 diff/离开检测依赖它，
//   绝不能在写入时归一成 ccUid（会破坏 K4 校验）。同人去重只在【读取出口层】做。
function saveRecruitCollaborators(workId, collaborators) {
    const _wid = safeFile(workId);
    if (!_wid) return;
    const fp = path.join(RECRUIT_COLLAB_DIR, _wid + '.json');
    const data = {
        workId: String(workId),
        collaborators: Array.isArray(collaborators) ? collaborators : [],
        updatedAt: Date.now()
    };
    fs.writeFileSync(fp, JSON.stringify(data, null, 2), 'utf-8');
}

// 补全 recruitedUsers/applications 中用户 ID 的昵称和头像（从 users.json 查找）
// 返回 { id: { nickname, avatar } } 映射表
function enrichUserInfos(userIds) {
    if (!userIds || !userIds.length) return {};
    const users = readData('users');
    const map = {};
    (Array.isArray(userIds) ? userIds : []).forEach(function(uid) {
        const u = users.find(function(x) { return _ccUidEq(x.id, uid); });
        if (u) map[String(uid)] = { nickname: u.nickname || '', avatar: u.avatar || '' };
    });
    return map;
}

const multer = require('multer');
const recruitUpload = multer({
    storage: multer.diskStorage({
        destination: RECRUIT_IMG_DIR,
        filename: function(req, file, cb) {
            const ext = path.extname(file.originalname) || '.jpg';
            const name = Date.now() + '_' + Math.random().toString(36).substr(2, 8) + ext;
            cb(null, name);
        }
    }),
    limits: { fileSize: 3 * 1024 * 1024 },
    fileFilter: function(req, file, cb) {
        if (!file.mimetype.startsWith('image/')) {
            cb(new Error('只允许上传图片'));
            return;
        }
        cb(null, true);
    }
});

// 上传招募图片（非base64，直接用multipart）
app.post('/api/kitten4/recruitment/upload', recruitUpload.single('file'), (req, res) => {
    if (!req.file) return res.status(400).json({ error: 'need file' });
    // ★ 2026-09-14 安全：上传必须带 CodeChat 登录 cookie（未同步身份的匿名请求直接拒），并限流
    var _upUid = _reqUid(req);
    if (!_upUid) { try { fs.unlinkSync(req.file.path); } catch(e){} return res.status(403).json({ success: false, error: 'unauthorized', msg: '请先同步 CodeChat 登录态' }); }
    if (!rateLimit('rec_up_' + _upUid, 30, 60 * 60 * 1000)) { try { fs.unlinkSync(req.file.path); } catch(e){} return res.status(429).json({ success: false, msg: '上传太频繁，请稍后再试' }); }
    // ★ 只看真实字节：非图片（哪怕谎报 Content-Type: image/png）一律删档拒绝，扩展名也按魔数纠正
    var _fn = verifyUploadedImage(req.file.path);
    if (!_fn) return res.status(400).json({ success: false, error: 'bad_type', msg: '只能上传真实图片文件（jpg/png/gif/webp/bmp）' });
    const url = 'https://64mowan.top/api/kitten4/recruitment/images/' + _fn;
    console.log(`[REC] 📷 招募图片已上传: ${_fn} (${(req.file.size/1024).toFixed(1)}KB)`);
    res.json({ success: true, filename: _fn, url });
});

// 从URL代理下载封面图并保存到本地（避免前端跨域+cookie问题）
// ★ 2026-09-13 安全加固（防 SSRF）：仅允许 http/https；解析后的目标 IP 必须是公网地址
//   （封回环/内网/link-local/元数据 169.254.169.254/ULA）；禁跨站自动跳转（手动跟随且逐跳重校）；
//   强制 Content-Type 为 image/* + 后缀白名单 + 大小上限。
//   修复前：可传 http://127.0.0.1:3003/... 把内网接口响应存成图片并公开下载。
const _IMG_EXT_OK = { '.jpg': 1, '.jpeg': 1, '.png': 1, '.gif': 1, '.webp': 1, '.bmp': 1 };
const _CT_EXT = { 'image/jpeg': '.jpg', 'image/jpg': '.jpg', 'image/png': '.png', 'image/gif': '.gif', 'image/webp': '.webp', 'image/bmp': '.bmp' };
function _isPrivateIp(ip) {
    if (!ip) return true;
    const s = String(ip).trim().toLowerCase();
    if (s.indexOf(':') >= 0) { // IPv6
        if (s === '::1' || s === '::') return true;
        if (/^f[cd][0-9a-f]{2}:/.test(s)) return true;   // fc00::/7 ULA
        if (/^fe80:/.test(s)) return true;                // link-local
        if (/^::ffff:/.test(s)) return _isPrivateIp(s.replace(/^::ffff:/, ''));
        return false;
    }
    const p = s.split('.').map(Number);
    if (p.length !== 4 || p.some(function(n) { return isNaN(n) || n < 0 || n > 255; })) return true;
    const a = p[0], b = p[1];
    if (a === 0 || a === 10 || a === 127) return true;
    if (a === 169 && b === 254) return true;              // link-local / 云元数据
    if (a === 172 && b >= 16 && b <= 31) return true;
    if (a === 192 && b === 168) return true;
    if (a === 100 && b >= 64 && b <= 127) return true;    // CGNAT
    if (a === 192 && b === 0 && p[2] === 0) return true;
    if (a >= 224) return true;                            // 组播/保留
    return false;
}
async function _assertPublicHost(hostname) {
    const h = String(hostname || '').replace(/^\[|\]$/g, '');
    if (!h) return false;
    if (/^[0-9.]+$/.test(h) || h.indexOf(':') >= 0) return !_isPrivateIp(h);
    try {
        const addrs = await require('dns').promises.lookup(h, { all: true });
        if (!addrs || !addrs.length) return false;
        return addrs.every(function(a) { return !_isPrivateIp(a.address); });
    } catch (e) { return false; }
}
async function _safeFetchImage(startUrl) {
    let cur = String(startUrl);
    for (let hop = 0; hop < 3; hop++) {
        const u = new URL(cur);
        if (u.protocol !== 'http:' && u.protocol !== 'https:') throw new Error('仅支持 http/https 图片地址');
        if (!(await _assertPublicHost(u.hostname))) throw new Error('不允许的目标地址');
        const r = await fetch(u.toString(), {
            headers: { 'User-Agent': 'Mozilla/5.0' },
            redirect: 'manual',
            signal: AbortSignal.timeout(10000)
        });
        if (r.status >= 300 && r.status < 400) {
            const loc = r.headers.get('location');
            if (!loc) throw new Error('重定向缺少 Location');
            cur = new URL(loc, u).toString();
            continue;
        }
        return { resp: r, url: u };
    }
    throw new Error('重定向次数过多');
}
app.post('/api/kitten4/recruitment/fetch-cover', async (req, res) => {
    try {
        const { imageUrl } = req.body || {};
        const _wid = String((req.body && req.body.workId) || '').replace(/[^0-9]/g, '').slice(0, 30);
        if (!imageUrl) return res.status(400).json({ success: false, msg: '缺少图片URL' });

        const _got = await _safeFetchImage(imageUrl);
        const response = _got.resp;
        if (!response.ok) throw new Error('HTTP ' + response.status);

        const _ct = String(response.headers.get('content-type') || '').split(';')[0].trim().toLowerCase();
        let ext = '';
        if (_ct) {
            if (_ct.indexOf('image/') !== 0) throw new Error('目标不是图片');
            ext = _CT_EXT[_ct] || '';
            if (!ext) throw new Error('不支持的图片类型: ' + _ct);
        } else {
            const _ext0 = path.extname(_got.url.pathname).toLowerCase();
            if (!_IMG_EXT_OK[_ext0]) throw new Error('无法识别图片类型');
            ext = _ext0;
        }

        const MAX = 8 * 1024 * 1024;
        const buffer = Buffer.from(await response.arrayBuffer());
        if (!buffer.length || buffer.length > MAX) throw new Error('图片为空或过大');

        const filename = 'cover_' + (_wid || Date.now()) + '_' + Math.random().toString(36).substr(2, 6) + ext;
        const fp = safeJoin(RECRUIT_IMG_DIR, filename);
        if (!fp) throw new Error('文件名非法');
        fs.writeFileSync(fp, buffer);
        console.log(`[REC] 📷 封面已下载保存: ${filename} (${(buffer.length/1024).toFixed(1)}KB) from ${String(imageUrl).substring(0, 80)}`);

        res.json({ success: true, filename: filename, url: 'https://64mowan.top/api/kitten4/recruitment/images/' + filename });
    } catch(e) {
        console.error('[REC] fetch-cover 失败:', e.message);
        res.json({ success: false, msg: '封面下载失败: ' + e.message });
    }
});

// 获取招募图片
app.get('/api/kitten4/recruitment/images/:filename', (req, res) => {
    const _fn = safeFile(req.params.filename);
    const fp = _fn ? safeJoin(RECRUIT_IMG_DIR, _fn) : null;
    if (!fp || !fs.existsSync(fp)) return res.status(404).json({ error: 'not found' });
    // ★ 2026-09-14 安全：非白名单图片扩展名一律当附件下载（防上传 .html/.svg 在本域执行 = 存储型 XSS）
    const _ext = path.extname(_fn).toLowerCase();
    /* ★ 2026-11-08：补上一直缺失的白名单定义（历史遗留 ReferenceError → 接口 500） */
    if (!_IMG_EXT_ALLOW) { var _IMG_EXT_ALLOW = { '.png': 1, '.jpg': 1, '.jpeg': 1, '.gif': 1, '.webp': 1 }; }
    if (!_IMG_EXT_ALLOW[_ext]) {
        res.set('Content-Disposition', 'attachment; filename="' + String(_fn).replace(/["\\\r\n]/g, '_') + '"');
    }
    setImageHeaders(res);
    res.set('Cache-Control', 'public, max-age=31536000, immutable');
    res.sendFile(fp);
});

// 清理孤立招募图片：未被任何招募帖引用、且超过 1 小时的封面/介绍图（发布前预览上传但未发布会产生孤儿文件）
function cleanupOrphanRecruitImages() {
    try {
        if (!fs.existsSync(RECRUIT_IMG_DIR)) return;
        // 收集所有被引用的文件名
        const referenced = new Set();
        try {
            const files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
            files.forEach(f => {
                try {
                    const p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf-8'));
                    if (p.coverImage) referenced.add(p.coverImage);
                    if (Array.isArray(p.introImages)) p.introImages.forEach(i => referenced.add(i));
                } catch (e) {}
            });
        } catch (e) {}
        const now = Date.now();
        const AGE = 60 * 60 * 1000; // 1 小时
        const imgs = fs.readdirSync(RECRUIT_IMG_DIR);
        let removed = 0;
        imgs.forEach(fn => {
            if (referenced.has(fn)) return;
            const fp = path.join(RECRUIT_IMG_DIR, fn);
            try {
                const st = fs.statSync(fp);
                if (now - st.mtimeMs > AGE) {
                    fs.unlinkSync(fp);
                    removed++;
                }
            } catch (e) {}
        });
        if (removed > 0) console.log('[REC][cleanup] 删除 ' + removed + ' 个孤立招募图片');
    } catch (e) {
        console.log('[REC][cleanup] err:', e.message);
    }
}
// 启动即清理一次，之后每 30 分钟一次
cleanupOrphanRecruitImages();
setInterval(cleanupOrphanRecruitImages, 30 * 60 * 1000);

// ===== 聊天图片上传 API =====
const chatUpload = multer({
    storage: multer.diskStorage({
        destination: CHAT_IMG_DIR,
        filename: function(req, file, cb) {
            const ext = path.extname(file.originalname) || '.jpg';
            const name = 'chat_' + Date.now() + '_' + Math.random().toString(36).substr(2, 8) + ext;
            cb(null, name);
        }
    }),
    limits: { fileSize: 8 * 1024 * 1024 },
    fileFilter: function(req, file, cb) {
        if (!file.mimetype.startsWith('image/')) {
            cb(new Error('只允许上传图片'));
            return;
        }
        cb(null, true);
    }
});

// 上传聊天图片（multipart，<8MB）
app.post('/api/codemao/chat/upload', chatUpload.single('file'), (req, res) => {
    if (!req.file) return res.status(400).json({ success: false, error: 'need file', msg: '未收到文件' });
    // ★ 2026-09-14 安全：必须带 CodeChat 登录 cookie + 真实图片字节 + 限流
    var _chUid = _reqUid(req);
    if (!_chUid) { try { fs.unlinkSync(req.file.path); } catch(e){} return res.status(403).json({ success: false, error: 'unauthorized', msg: '请先同步 CodeChat 登录态' }); }
    if (!rateLimit('chat_up_' + _chUid, 60, 60 * 60 * 1000)) { try { fs.unlinkSync(req.file.path); } catch(e){} return res.status(429).json({ success: false, msg: '上传太频繁，请稍后再试' }); }
    // ★ 2026-10-07：账号存储空间闸门
    if (!_usGuard(_chUid, req.file.path, res)) return;
    var _cfn = verifyUploadedImage(req.file.path);
    if (!_cfn) return res.status(400).json({ success: false, error: 'bad_type', msg: '只能上传真实图片文件' });
    _usAdd(_chUid, path.join(CHAT_IMG_DIR, _cfn), '聊天图片');
    const url = 'https://64mowan.top/api/codemao/chat/images/' + _cfn;
    console.log(`[CHAT_IMG] 📷 聊天图片已上传: ${_cfn} (${(req.file.size/1024).toFixed(1)}KB)`);
    res.json({ success: true, filename: _cfn, url });
});

// ===== 用户主页背景上传 API（<3MB 图片，存 public/chatcrx/user_bg/）=====
const bgUpload = multer({
    storage: multer.diskStorage({
        destination: USER_BG_DIR,
        filename: function(req, file, cb) {
            // multer 解析 multipart 时 req.body.uid 可能还未就绪（file 在 uid 之前），
            // 先存临时名，handler 里再按 body.uid 重命名（此时 body 已完整）
            cb(null, 'bg_tmp_' + Date.now() + '_' + Math.random().toString(36).substr(2, 6) + '.jpg');
        }
    }),
    limits: { fileSize: 3 * 1024 * 1024 },
    fileFilter: function(req, file, cb) {
        if (!file.mimetype.startsWith('image/')) {
            cb(new Error('只允许上传图片'));
            return;
        }
        cb(null, true);
    }
});

app.post('/api/codemao/user/bg-upload', bgUpload.single('file'), (req, res) => {
    if (!req.file) return res.status(400).json({ success: false, msg: '未收到文件' });
    const uid = String(req.body.uid || '').replace(/[^0-9]/g, '');
    if (!uid) { try { fs.unlinkSync(req.file.path); } catch(e){} return res.status(400).json({ success: false, msg: '缺少用户ID' }); }
    // ★ 2026-09-14 安全：只能传自己的背景（cookie 身份匹配）+ 真实图片字节
    if (!_reqSelf(req, uid)) { try { fs.unlinkSync(req.file.path); } catch(e){} return res.status(403).json({ success: false, msg: '无权操作：只能修改自己的主页背景' }); }
    // ★ 2026-10-07：账号存储空间闸门
    if (!_usGuard(uid, req.file.path, res)) return;
    if (!verifyUploadedImage(req.file.path)) return res.status(400).json({ success: false, msg: '只能上传真实图片文件' });
    // ★ 按 uid 重命名（覆盖旧图）
    const finalPath = path.join(USER_BG_DIR, 'bg_' + uid + '.jpg');
    try { fs.renameSync(req.file.path, finalPath); } catch(e) {
        // 跨设备失败则先删后写
        try { fs.unlinkSync(finalPath); } catch(e2){}
        try { fs.renameSync(req.file.path, finalPath); } catch(e3) { return res.status(500).json({ success: false, msg: '文件保存失败' }); }
    }
    // ★ 清除该用户的主页缓存（60s 缓存会导致上传后刷新仍看到旧 banner_url）
    delete _userCache[uid];
    _usAdd(uid, finalPath, '主页背景');
    /* ★ 2026-11-04：上传成功即把背景来源切回「自己上传」，
       否则用户之前选了「从 PICKCAT 获取」，传了新图却还是不显示（用户实拍「完全没反应」）。 */
    try {
        var _bu = _readUsersCached();
        if (Array.isArray(_bu)) {
            var _bi = _bu.findIndex(function (x) { return _ccUidEq(x.id, uid); });
            if (_bi >= 0) { _bu[_bi].backgroundSource = 'upload'; _bu[_bi].showBackground = true; _writeUsersDeferred(_bu); }
        }
        delete _userCache[_ccNormalizeUid(uid)];
    } catch (e) {}
    const url = '/user_bg/bg_' + uid + '.jpg';
    console.log('[BG] 用户背景已上传: ' + uid + ' (' + (req.file.size/1024).toFixed(1) + 'KB)');
    res.json({ success: true, uid: uid, url: url });
});

// ★ 2026-10-06：删除主页背景图（资料编辑页用）
app.post('/api/codemao/user/bg-delete', (req, res) => {
    const uid = String((req.body && req.body.uid) || '').replace(/[^0-9]/g, '');
    if (!uid) return res.status(400).json({ success: false, msg: '缺少用户ID' });
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作' });
    const p = path.join(USER_BG_DIR, 'bg_' + uid + '.jpg');
    let removed = false;
    try { if (fs.existsSync(p)) { fs.unlinkSync(p); removed = true; } } catch (e) { }
    // 同时把 users 里的引用字段清掉（showBackground 关闭）
    try {
        var users = _readUsersCached();
        if (Array.isArray(users)) {
            const i = users.findIndex(x => String(x.id) === uid);
            // ★ 2026-11-04：删除上传图后，背景来源回落到「有 pickcat 用 pickcat，否则 upload」，
            //   否则选了 pickcat 背景的人删掉上传图会被强制关掉背景显示。
            if (i >= 0) {
                users[i].backgroundFromCodemao = '';
                if (users[i].pickcatBackground) { users[i].backgroundSource = 'pickcat'; users[i].showBackground = true; }
                else { users[i].showBackground = false; users[i].backgroundSource = 'upload'; }
                _writeUsersDeferred(users);
            }
        }
        delete _userCache[uid];
    } catch (e) { }
    console.log('[BG] 用户背景已删除: ' + uid + ' (存在=' + removed + ')');
    res.json({ success: true, uid: uid, removed: removed });
});

// multer 错误处理：把文件过大等 multer 异常转成 4xx + 友好提示，避免吞 500
app.use((err, req, res, next) => {
    if (err && (err.code === 'LIMIT_FILE_SIZE' || /file too large/i.test(err.message || ''))) {
        return res.status(413).json({ success: false, error: 'file_too_large', msg: '图片大小不能超过 8MB' });
    }
    if (err && /只允许上传图片|image\/|mimetype/i.test(err.message || '')) {
        return res.status(400).json({ success: false, error: 'bad_type', msg: err.message || '文件类型不被支持' });
    }
    next(err);
});

// 获取聊天图片
app.get('/api/codemao/chat/images/:filename', (req, res) => {
    const _fn = safeFile(req.params.filename);
    const fp = _fn ? safeJoin(CHAT_IMG_DIR, _fn) : null;
    if (!fp || !fs.existsSync(fp)) return res.status(404).json({ error: 'not found' });
    // 强制下载：让 <a download> 和直接访问都触发下载（而不是浏览器渲染图片）
    const fname = String(_fn).replace(/["\\r\n]/g, '_');
    res.set('Content-Disposition', 'attachment; filename="' + fname + '"');
    setImageHeaders(res);
    res.set('Cache-Control', 'public, max-age=31536000, immutable');
    res.sendFile(fp);
});

// 创建招募帖
// 说明：邀请码/作者信息由浏览器（扩展 content script）用本人登录态直接调编程猫接口获取后传入，
// 服务端不再需要、也不再接收任何 cookie（隐私安全，符合"服务器零 cookie"原则）。
app.post('/api/kitten4/recruitment/create', async (req, res) => {
    const { workId, description, targetAudience, coverImage, introImages,
            workName: inputWorkName, authorId, authorName, authorNickname, authorAvatar,
            inviteCode, workAuthorId,
            joinMode, allowedUserIds, existingCollaborators, keywords: reqKeywords, category } = req.body || {};
    console.log('[CREATE] workId=' + workId + ' authorId=' + authorId + ' workAuthorId=' + workAuthorId + ' ip=' + (req.ip || req.connection?.remoteAddress));
    // inviteCode 允许为空：未发布/未开启协作的作品无可邀请码，仍以无邀请码发布（开启协作后可在帖子刷新）
    if (!workId || !description || !authorId) {
        return res.status(400).json({ success: false, msg: '缺少必要参数（workId/description/authorId）' });
    }
    // ★ 2026-09-14 安全：发布招募必须本人（cookie 身份 === authorId），否则传别人 uid 就能以别人名义发帖
    if (!_reqSelf(req, authorId)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境发布招募' });
    if (!rateLimit('rec_create_' + authorId, 20, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '发布太频繁，请稍后再试' });
    // ★ 2026-09-13 安全：workId / inviteCode 会被写进过渡页（HTML+<script>）与文件名，先做白名单校验
    if (!/^[0-9]{1,20}$/.test(String(workId))) {
        return res.status(400).json({ success: false, msg: 'workId 非法' });
    }
    if (inviteCode && !/^[A-Za-z0-9_-]{1,64}$/.test(String(inviteCode))) {
        return res.status(400).json({ success: false, msg: '邀请码格式非法' });
    }

    // 敏感词打码（仅描述文本；targetAudience 为枚举值 all/apply/whitelist，无需打码）
    const mod = checkModeration(description, '招募帖文本');
    const cleanDesc = mod.masked;

    const userProvidedName = inputWorkName ? inputWorkName.trim() : '';

    try {
        // ===== 服务端权威校验：只有作品真实作者才能发布招募 =====
        // 用 workId 直连编程猫作品接口（无 cookie，返回的是作品真实作者，不受当前登录态干扰），
        // 彻底堵住「前端带登录态的 works API 把 user_info.id 返回成当前登录用户 / workAuthorId 取空被短路」导致的漏洞。
        // 优化：超时从 10s 降到 2.5s，避免慢请求拖慢整个发布流程（issue：发布慢导致用户误以为要刷新）
        let realAuthorId = '';
        try {
            const controller = new AbortController();
            const tid = setTimeout(() => controller.abort(), 2500);
            const wr = await fetch('https://api.codemao.cn/creation-tools/v1/works/' + encodeURIComponent(workId), {
                headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
                signal: controller.signal
            });
            clearTimeout(tid);
            const wt = await wr.text();
            let wj; try { wj = JSON.parse(wt); } catch (e) { wj = null; }
            const wd = (wj && wj.data) ? wj.data : wj;
            if (wd) {
                if (wd.user_info && wd.user_info.id) realAuthorId = String(wd.user_info.id);
                else if (wd.author && wd.author.id) realAuthorId = String(wd.author.id);
                else if (wd.author_id) realAuthorId = String(wd.author_id);
            }
        } catch (e) { realAuthorId = ''; }

        if (realAuthorId) {
            // 已拿到作品真实作者：必须一致，否则拒绝（核心拦截：别人的作品一律发不出去）
            /* ★ dev369：归一化比较（作品作者 uid 与请求 uid 可能是新旧两种形态） */
            if (!_ccUidEq(realAuthorId, authorId)) {
                console.log('[CREATE] ❌ 拒绝: realAuthorId=' + realAuthorId + ' != authorId=' + authorId);
                return res.json({ success: false, msg: '你不是该作品的作者，无法发布招募' });
            }
            console.log('[CREATE] ✅ 校验通过(权威): realAuthorId=' + realAuthorId + ' == authorId=' + authorId);
        } else if (workAuthorId) {
            // 服务端查不到作品（未发布/网络异常）：降级信任浏览器直连拿到的作者 id 再防一手
            /* ★ dev369：归一化比较 */
            if (!_ccUidEq(workAuthorId, authorId)) {
                console.log('[CREATE] ❌ 拒绝(降级): workAuthorId=' + workAuthorId + ' != authorId=' + authorId);
                return res.json({ success: false, msg: '你不是该作品的作者，无法发布招募' });
            }
            console.log('[CREATE] ✅ 校验通过(降级): workAuthorId=' + workAuthorId + ' == authorId=' + authorId);
        } else {
            // 既查不到作品、浏览器也没传作者校验，无法确认归属，拒绝以防冒用
            console.log('[CREATE] ❌ 拒绝: 无法验证归属 (realAuthorId=空 workAuthorId=空)');
            return res.json({ success: false, msg: '无法验证作品归属，请在编程猫社区打开该作品后重试' });
        }

        const post = {
            id: _uniqShortPostId(function (s) { try { return fs.existsSync(path.join(RECRUIT_DIR, s + '.json')); } catch (e) { return false; } }),
            workId: String(workId),
            workName: userProvidedName || ('作品#' + workId),
            authorId: String(authorId),
            authorName: authorName || ('用户' + authorId),
            authorNickname: (authorNickname || '').toString().slice(0, 60),
            authorAvatar: (authorAvatar || '').toString().slice(0, 500),
            description: cleanDesc,
            targetAudience: targetAudience || 'all',
            coverImage: safeCoverImage(coverImage),
            introImages: Array.isArray(introImages) ? introImages.map(safeImgName).filter(Boolean) : [],
            inviteCode: inviteCode,
            inviteCodeCreatedAt: Date.now(),
            joinMode: (joinMode === 'apply' || joinMode === 'whitelist') ? joinMode : 'direct',
            allowedUserIds: Array.isArray(allowedUserIds) ? allowedUserIds.map(String) : [],
            applications: [],
            // ★ wr33k：按板块白名单过滤（招募用 recruit 的词，不再混进「神作推荐」）
            keywords: (function () {
                var _kw = Array.isArray(reqKeywords) ? reqKeywords.map(String) : [];
                try { var _m = checkModeration(_kw.join(' '), 'kw'); if (_m.moderated) _kw = _m.masked.split(' ').filter(Boolean); } catch (e) {}
                return filterPickKeywords('recruit', _kw);
            })(),
            /* ★ 2026-11-11 主题分类 */
            category: _postCat('recruit', category),
            createdAt: Date.now()
        };

        // 申请模式：将现有协作者自动加入已同意名单（扩展端通过 cookie 从 Kitten4 API 获取后传入）
        if (post.joinMode === 'apply' && Array.isArray(existingCollaborators) && existingCollaborators.length > 0) {
            // ★ 2026-11-04：K4 传来的协作者是「编程猫 uid」，CodeChat 体系是 ccUid →
            //   落库前归一 + 去重，否则同一个人两种 id 并存 → 协作者显示重复。
            post.recruitedUsers = _ccDedupeIds(existingCollaborators.map(String));
            // 补全用户信息
            post.recruitedUserInfo = enrichUserInfos(post.recruitedUsers);
            console.log(`[CREATE] 申请模式：自动加入 ${post.recruitedUsers.length} 名现有协作者到已同意名单`);
        } else {
            post.recruitedUsers = [];
        }

        const fp = path.join(RECRUIT_DIR, post.id + '.json');
        fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf-8');
        // ★ 2026-09-13：初始化协作者名单，至少包含作者本人（作者也是协作者）
        try {
            if (!readRecruitCollaborators(post.workId).length) {
                saveRecruitCollaborators(post.workId, [{
                    id: String(post.authorId),
                    nickname: post.authorNickname || post.authorName || '',
                    avatar: post.authorAvatar || ''
                }]);
            }
        } catch (e) {}
        console.log(`[REC] 📋 招募帖已创建: ${post.workName} (${post.id}) author=${post.authorId} code=${post.inviteCode}`);
        /* ★ wr33i：带「首页投稿」关键词 ⇒ 自动进「精选协作者招募」的待审批队列 */
        if ((post.keywords || []).indexOf(HOME_PICK_APPLY_KW) !== -1) {
            enqueueHomePickReq('recruit', post.id, post.authorId, post.authorNickname || post.authorName, post.authorAvatar, post.keywords);
        }
        res.json({ success: true, data: post });
    } catch(e) {
        console.error('[REC] 创建招募帖失败:', e.message);
        res.json({ success: false, msg: e.message });
    }
});

// 作品信息代理：前端发布招募时用来快速获取作品名称+封面。
// 服务端直连编程猫（机房网络优于浏览器），并做 5 分钟内存缓存，避免重复慢请求。
const _worksInfoCache = new Map();
const _worksInfoCacheTTL = 5 * 60 * 1000;
app.get('/api/kitten4/works/info/:workId', async (req, res) => {
    const workId = req.params.workId;
    if (!workId) return res.json({ success: false, msg: '缺少 workId' });
    const now = Date.now();
    const cached = _worksInfoCache.get(workId);
    if (cached && (now - cached.t) < _worksInfoCacheTTL) {
        return res.json({ success: true, cached: true, data: cached.d });
    }
    try {
        const controller = new AbortController();
        const tid = setTimeout(() => controller.abort(), 9000);
        const wr = await fetch('https://api.codemao.cn/creation-tools/v1/works/' + encodeURIComponent(workId), {
            headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
            signal: controller.signal
        });
        clearTimeout(tid);
        const wt = await wr.text();
        let wj; try { wj = JSON.parse(wt); } catch (e) { wj = null; }
        const wd = (wj && wj.data) ? wj.data : wj;
        if (!wd) return res.json({ success: false, msg: '未找到作品' });
        if (wd.error_code) return res.json({ success: false, msg: wd.error_message || '作品未发布' });
        const d = {
            work_name: wd.work_name || wd.name || '',
            preview: wd.preview || '',
            screenshot_cover_url: wd.screenshot_cover_url || '',
            user_info: wd.user_info || null
        };
        _worksInfoCache.set(workId, { t: now, d });
        res.json({ success: true, cached: false, data: d });
    } catch (e) {
        res.json({ success: false, msg: '获取失败' });
    }
});

// ★ 2026-09-19：作品「是否已发布」批量查询（招募帖「查看作品」按钮用）
//   编程猫作品接口对未发布/不存在的作品返回 422 + error_code（作品未发布 / 作品不存在）；
//   这里统一转成 { workId: true|false }，5 分钟内存缓存，避免逐个请求拖慢列表渲染。
const _workPubCache = new Map();
const _workPubTTL = 5 * 60 * 1000;
app.get('/api/kitten4/works/published', async (req, res) => {
    const raw = String(req.query.ids || '');
    const ids = raw.split(',').map(function (x) { return x.trim(); })
        .filter(function (x) { return /^\d{4,20}$/.test(x); }).slice(0, 30);
    if (!ids.length) return res.json({ success: true, map: {} });
    const now = Date.now();
    const map = {};
    const todo = [];
    ids.forEach(function (id) {
        const c = _workPubCache.get(id);
        if (c && (now - c.t) < _workPubTTL) map[id] = c.ok;
        else todo.push(id);
    });
    await Promise.all(todo.map(async function (id) {
        // ★ 2026-09-19 修：上游查询失败 ≠ 作品未发布。
        //   原实现把「超时 / 网络错误 / 非 200」一律当 false，再缓存 5 分钟 ——
        //   结果已发布的作品被误判成「作品未发布」置灰（用户投诉 297795250）。
        //   现在三态：true=已发布 / false=确实未发布 / null=查不到（放行，不置灰，不缓存）。
        let verdict = null;
        for (let attempt = 0; attempt < 2 && verdict === null; attempt++) {
            try {
                const controller = new AbortController();
                const tid = setTimeout(function () { controller.abort(); }, 10000);
                const r = await fetch('https://api.codemao.cn/creation-tools/v1/works/' + encodeURIComponent(id), {
                    headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
                    signal: controller.signal
                });
                clearTimeout(tid);
                const txt = await r.text();
                let j = null; try { j = JSON.parse(txt); } catch (e) { j = null; }
                if (r.status === 200 && !(j && j.error_code)) verdict = true;
                else if (r.status === 422 || (j && j.error_code)) verdict = false;
                else verdict = null; // 5xx / 403 / 429：查不到，不能当成「未发布」
            } catch (e) { verdict = null; }
        }
        if (verdict === null) {
            console.log('[workPub] 上游查不到，放行不置灰 id=' + id);
            map[id] = true; // 查不到就当已发布，宁可不灰也不误灰
        } else {
            _workPubCache.set(id, { t: Date.now(), ok: verdict });
            map[id] = verdict;
        }
    }));
    if (_workPubCache.size > 3000) {
        const cutoff = Date.now() - _workPubTTL;
        _workPubCache.forEach(function (v, k) { if (v.t < cutoff) _workPubCache.delete(k); });
    }
    res.set('Cache-Control', 'no-store');
    res.json({ success: true, map: map });
});

// 协作者名单上报：由扩展在「作者发布时」或「协作者/作者进入作品」时用 cookie/DOM 抓取后上报。
// 服务器零 cookie：扩展把真实名单作为 collaborators 数组传入，服务器只负责存储/返回。
app.post('/api/kitten4/recruitment/collaborators/:workId', async (req, res) => {
    const workId = req.params.workId;
    const { collaborators } = req.body || {};
    if (!workId) return res.status(400).json({ success: false, msg: '缺少 workId' });
    if (!Array.isArray(collaborators)) return res.status(400).json({ success: false, msg: 'collaborators 必须为数组' });
    // ★ 2026-09-14 安全：上报协作者名单也必须带身份（cookie uid 存在），且只能是作者上传，或上传的名单里包含自己
    const _cuUid = _reqUid(req);
    if (!_cuUid) return res.status(403).json({ success: false, msg: '无权操作：请先同步 CodeChat 登录态' });
    {
        const _cuPost = recruitPostLatestByWorkId(workId);
        const _inList = collaborators.some(function(c) { return c && _ccUidEq(c.id || c.user_id, _cuUid); });   // ★ CC 层 v2
        const _isAuthor = _cuPost && _ccUidEq(_cuPost.post.authorId, _cuUid);   // ★ CC 层 v2：新旧 uid 都认
        if (!_isAuthor && !_inList) return res.status(403).json({ success: false, msg: '无权上报该作品的协作者名单' });
    }
    // 规整字段，仅保留 id / nickname / avatar
    const clean = collaborators
        .filter(c => c && (c.id || c.user_id))
        .map(c => ({
            id: String(c.id || c.user_id),
            nickname: (c.nickname || '').toString().slice(0, 40),
            avatar: (c.avatar || '').toString().slice(0, 500)
        }));
    try {
        // ★ 2026-09-13：名单必须包含作品作者（作者本身就是协作者）。
        //   扩展上报（DOM / socketcoll）通常只有“协作者”，缺作者 → 招募贴“当前协作者”人数少 1。
        const _postForCollab = findRecruitPostByWorkId(workId);
        const _authorId = _postForCollab ? String(_postForCollab.authorId) : ((req.body && req.body.authorId) ? String(req.body.authorId) : '');
        if (_authorId && !clean.some(c => c.id === _authorId)) {
            let _an = (_postForCollab && _postForCollab.authorNickname) || '';
            let _aa = (_postForCollab && _postForCollab.authorAvatar) || '';
            if (!_an || !_aa) { const _ai = enrichUserInfos([_authorId])[_authorId]; if (_ai) { if (!_an) _an = _ai.nickname || ''; if (!_aa) _aa = _ai.avatar || ''; } }
            clean.unshift({ id: _authorId, nickname: _an || ((_postForCollab && _postForCollab.authorName) || ''), avatar: _aa || '' });
        }
        const oldList = readRecruitCollaborators(workId); // diff 前先读旧名单
        // ★ 2026-09-17：防「面板/接口没拿到完整名单就上报」——
        //   旧名单多人、新名单突然只剩 1 人（通常只有作者）时，几乎一定是客户端没加载完，
        //   直接拒收：既不覆盖旧名单，也不发「协作者离开」邮件/站内通知（之前误发过）。
        // ★ 2026-09-19：分情况 —— 「面板没渲染全」和「真的只剩作者一人」要区别对待。
        //   客户端只有在「同一收缩状态持续 >=20s 且面板行数已渲染」时才带 confirmed:true，
        //   旧客户端不带该标记 → 继续被拦（防误报「协作者离开」邮件/站内信）。
        const _shrinkConfirmed = !!(req.body && req.body.confirmed);
        if (oldList.length >= 2 && clean.length <= 1 && !_shrinkConfirmed) {
            console.log('[REC] ⚠️ 拒绝残缺名单上报: workId=' + workId + ' 旧=' + oldList.length + ' 新=' + clean.length);
            return res.status(409).json({ success: false, msg: '名单疑似未加载完整（旧 ' + oldList.length + ' 人 → 新 ' + clean.length + ' 人），已忽略本次上报' });
        }
        saveRecruitCollaborators(workId, clean);

        console.log(`[REC] 👥 协作者名单已更新: workId=${workId} 人数=${clean.length}`);
        // 计算离开者：旧有 → 新无（且非作者本人）。首次上报(oldList 为空)不告警，避免误报。
        if (oldList.length > 0) {
            const newIds = clean.map(c => c.id);
            const post = findRecruitPostByWorkId(workId);
            const targetAuthor = post ? String(post.authorId) : ((req.body && req.body.authorId) ? String(req.body.authorId) : null);
            const workName = post ? (post.workName || '作品') : '作品';
            const leavers = oldList.filter(function(c) {
                return newIds.indexOf(c.id) === -1 && c.id !== targetAuthor;
            });
            if (leavers.length > 0 && targetAuthor) {
                const base = _siteBase();
                const postLink = base + '/recruit/' + (post ? post.id : '');
                sendEmailToUser(targetAuthor,
                    '【CodeChat】协作者离开通知：《' + workName + '》',
                    function(r, s) {
                        return renderCollabLeaveEmailHtml({ name: r.name, projectTitle: workName, projectLink: postLink, siteUrl: s, leavers: leavers });
                    }, 'notify'
                ).then(function(){ console.log('[REC] 协作者离开邮件已发送 author=' + targetAuthor); })
                 .catch(function(e){ console.log('[REC] 协作者离开邮件失败:', e.message); });
                try {
                    addNotification({
                        toUserId: targetAuthor,
                        type: 'collab_leave',
                        workId: String(workId),
                        title: '协作者离开《' + workName + '》',
                        body: leavers.map(l => l.nickname || '协作者').join('、') + ' 已离开协作',
                        postLink: postLink,
                        createdAt: Date.now()
                    });
                } catch (e) {}
            }
        }
        res.json({ success: true, collaborators: clean });
    } catch (e) {
        console.error('[REC] 保存协作者失败:', e.message);
        res.json({ success: false, msg: e.message });
    }
});

// 读取某作品的协作者名单
app.get('/api/kitten4/recruitment/collaborators/:workId', (req, res) => {
    const workId = req.params.workId;
    // ★ 2026-11-05：出口层补第二身份头像（内部存储仍是 K4 原始 uid，不动）
    res.json({ success: true, collaborators: _ccAttachCollabFaces(readRecruitCollaborators(workId)) });
});

// ===== 官网作品推荐榜单 =====
const WORKS_RECOMMEND_FILE = path.join(DATA_DIR, 'works_recommendations.json');
const VALID_RECOMMEND_SECTIONS = ['hot', 'new', 'author'];

function canonicalWorkUrl(workId) {
    return 'https://shequ.codemao.cn/work/' + workId;
}

function readRecommendations() {
    try {
        const list = JSON.parse(fs.readFileSync(WORKS_RECOMMEND_FILE, 'utf-8'));
        if (!Array.isArray(list)) return [];
        let changed = false;
        list.forEach(function(item) {
            if (!item || !item.workId) return;
            const expected = canonicalWorkUrl(item.workId);
            if (item.workUrl !== expected) {
                item.workUrl = expected;
                changed = true;
            }
        });
        if (changed) writeRecommendations(list);
        return list;
    } catch(e) { return []; }
}
function writeRecommendations(list) {
    fs.writeFileSync(WORKS_RECOMMEND_FILE, JSON.stringify(list, null, 2), 'utf-8');
}

/* ★ wr54：把评作品帖对应的社区作品加进「推荐作品」栏（用户拍板：都来评的精选就上这一栏）。
 *   统一供三处调用：/api/home/picks/add（kind=work）、add-by-link（work 链接）、审批通过（kind=work）。
 *   src 可传 { workId } 或完整的 pickWorkById 卡片（用来补 workName/封面/作者）。 */
function _recAddWork(src, section, note) {
    try {
        const workId = String((src && (src.workId || src.id)) || '').trim();
        if (!/^\d{1,20}$/.test(workId)) return { ok: false, msg: '拿不到有效的社区作品 ID' };
        const sec = VALID_RECOMMEND_SECTIONS.includes(section) ? section : 'hot';
        const list = readRecommendations();
        if (list.some(x => x.section === sec && x.workId === workId)) return { ok: false, msg: '「' + (sec === 'hot' ? '热门推荐' : sec === 'new' ? '新作展示' : '作者推荐') + '」里已有这个作品' };
        list.push({
            id: Date.now() + '_' + Math.random().toString(36).substr(2, 6),
            section: sec,
            workId: workId,
            workUrl: canonicalWorkUrl(workId),
            workName: String((src && (src.workName || (src.work && src.work.work_name))) || '').slice(0, 120),
            preview: String((src && (src.coverImage || src.preview)) || '').slice(0, 500),
            authorName: String((src && (src.authorName || src.authorNickname)) || '').slice(0, 60),
            authorAvatar: String((src && src.authorAvatar) || '').slice(0, 500),
            viewTimes: null, praiseTimes: null,
            description: String((src && src.intro) || '').slice(0, 500),
            note: String(note || '').slice(0, 200),
            addedBy: 'auto:home-picks',
            createdAt: Date.now()
        });
        writeRecommendations(list);
        return { ok: true, workId: workId };
    } catch (e) { return { ok: false, msg: e.message }; }
}

function parseWorkIdFromUrl(url) {
    if (!url || typeof url !== 'string') return null;
    url = url.trim();
    // 直接是数字ID
    if (/^\d+$/.test(url)) return url;
    // 匹配 /work/play/{id} 或 /work/{id}
    const m = url.match(/\/work(?:\/play)?\/(\d+)(?:\?|#|$)/);
    if (m) return m[1];
    // 兜底：最后一段纯数字
    const m2 = url.match(/(\d+)(?:\?|#|$)/);
    if (m2) return m2[1];
    return null;
}

// 公开：获取推荐列表
app.get('/api/works/recommendations/list', (req, res) => {
    const list = readRecommendations();
    /* ★ 2026-11-04 用户要求「无论哪里都要显示双重头像」：
       首页推荐卡（热门/新作/作者）的记录本身不带 authorId，
       这里按 workId 反查「大家都来评」帖子拿到作者身份，再补第二身份头像。 */
    let _wr = [];
    try { _wr = readWorkReviews(); } catch (e) {}
    const out = list.map(function (x) {
        const o = Object.assign({}, x);
        let aid = o.authorId || '';
        if (!aid && o.workId) {
            const hit = _wr.find(function (p) { return String(p.workId || '') === String(o.workId) && p.authorId; });
            if (hit) aid = hit.authorId;
        }
        if (aid) { o.authorId = String(aid); _ccAttachFaces(o, aid); }
        return o;
    });
    res.json({ success: true, list: out });
});

// 管理员：添加推荐
app.post('/api/works/recommendations/create', (req, res) => {
    const { userId, section, workUrl, note, work } = req.body || {};
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    if (!VALID_RECOMMEND_SECTIONS.includes(section)) {
        return res.status(400).json({ success: false, msg: '板块必须是 hot / new / author 之一' });
    }
    const workId = parseWorkIdFromUrl(workUrl);
    if (!workId) {
        return res.status(400).json({ success: false, msg: '无法从链接解析作品ID，请检查链接格式' });
    }
    const list = readRecommendations();
    // 同板块同作品去重
    if (list.some(x => x.section === section && x.workId === workId)) {
        return res.json({ success: false, msg: '该板块已存在此作品' });
    }
    const w = work || {};
    const userInfo = w.user_info || {};
    const item = {
        id: Date.now() + '_' + Math.random().toString(36).substr(2, 6),
        section,
        workId,
        workUrl: canonicalWorkUrl(workId),
        workName: String(w.work_name || w.name || '').slice(0, 120),
        preview: String(w.preview || w.screenshot_cover_url || '').slice(0, 500),
        authorName: String(userInfo.nickname || w.author_name || '').slice(0, 60),
        authorAvatar: String(userInfo.avatar_url || w.author_avatar || '').slice(0, 500),
        viewTimes: (typeof w.view_times === 'number') ? w.view_times : null,
        praiseTimes: (typeof w.praise_times === 'number') ? w.praise_times : null,
        description: String(w.description || '').slice(0, 500),
        note: (note || '').trim().slice(0, 200),
        addedBy: String(userId),
        createdAt: Date.now()
    };
    list.push(item);
    writeRecommendations(list);
    console.log(`[WORKS_REC] 添加推荐: section=${section} workId=${workId} name="${item.workName || ''}"`);
    res.json({ success: true, data: item });
});

// 管理员：删除推荐
app.post('/api/works/recommendations/delete/:id', (req, res) => {
    const { userId } = req.body || {};
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const id = req.params.id;
    let list = readRecommendations();
    const before = list.length;
    list = list.filter(x => x.id !== id);
    if (list.length === before) return res.json({ success: false, msg: '未找到该推荐' });
    writeRecommendations(list);
    console.log(`[WORKS_REC] 删除推荐: ${id}`);
    res.json({ success: true });
});

/* ══════════════════════════════════════════════════════════════════════
 * wr33（2026-10-07）首页 Hero 轮播图
 * ─ 管理员在 /admin -> 首页轮播图 里维护：图片地址 / 文案 / 跳转链接 / 排序
 * ─ 公开读：未登录也能看；管理员能看到停用的（enabled === false）
 * ─ 安全：所有写操作都要 verifyAdmin；link 只允许 http(s) 与站内相对路径，
 *       挡掉 javascript: 之类的注入（管理员账号也可能被盗用，不能假设可信）
 * ══════════════════════════════════════════════════════════════════════ */
const HOME_SLIDES_FILE = path.join(DATA_DIR, 'home_slides.json');

function readHomeSlides() {
    try {
        const list = JSON.parse(fs.readFileSync(HOME_SLIDES_FILE, 'utf-8'));
        return Array.isArray(list) ? list : [];
    } catch (e) { return []; }
}
function writeHomeSlides(list) {
    fs.writeFileSync(HOME_SLIDES_FILE, JSON.stringify(list, null, 2), 'utf-8');
}
function normalizeSlide(s, i) {
    s = s || {};
    return {
        id: String(s.id || ('hs_' + Date.now() + '_' + Math.random().toString(36).substring(2, 8))),
        image: String(s.image || '').slice(0, 500),
        kicker: String(s.kicker || '').slice(0, 24),
        title: String(s.title || '').slice(0, 120),
        subtitle: String(s.subtitle || '').slice(0, 300),
        cta: String(s.cta || '').slice(0, 24),
        link: String(s.link || '').slice(0, 500),
        order: Number.isFinite(Number(s.order)) ? Number(s.order) : (i + 1) * 10,
        enabled: s.enabled === false ? false : true,
        createdAt: Number(s.createdAt) || Date.now(),
        updatedAt: Date.now()
    };
}
// 只放行 http(s) 与站内相对路径；其它一律退化成 '#'
function safeSlideLink(u) {
    const s = String(u || '').trim();
    if (/^https?:\/\//i.test(s)) return s;
    if (/^(\/|#)/.test(s) && !/^\/\//.test(s)) return s;   // 挡 //evil.com 协议相对地址
    return '#';
}

app.get('/api/home/slides', (req, res) => {
    const admin = !!verifyAdmin(req);
    let list = readHomeSlides().map(normalizeSlide);
    if (!admin) list = list.filter(s => s.enabled !== false);
    list.sort((a, b) => a.order - b.order);
    list = list.map(s => Object.assign({}, s, { link: safeSlideLink(s.link) }));
    res.json({ success: true, list: list });
});

app.post('/api/home/slides/create', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const b = req.body || {};
    const image = String(b.image || '').trim();
    const link = String(b.link || '').trim();
    if (!image) return res.json({ success: false, msg: '请填写图片地址' });
    if (!link) return res.json({ success: false, msg: '请填写跳转链接' });
    if (!/^https?:\/\//i.test(image) && !/^\//.test(image)) {
        return res.json({ success: false, msg: '图片地址需为 http(s) 链接或站内路径' });
    }
    const list = readHomeSlides().map(normalizeSlide);
    if (list.length >= 12) return res.json({ success: false, msg: '最多 12 张轮播图' });
    const item = normalizeSlide({
        image: image,
        kicker: b.kicker, title: b.title, subtitle: b.subtitle, cta: b.cta || '了解更多',
        link: safeSlideLink(link),
        order: (list.reduce((m, x) => Math.max(m, x.order), 0) || 0) + 10
    });
    list.push(item);
    writeHomeSlides(list);
    console.log(`[HOME_SLIDES] 新增 ${item.id} -> ${item.link}`);
    res.json({ success: true, data: item });
});

app.post('/api/home/slides/update/:id', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const id = String(req.params.id || '');
    const list = readHomeSlides().map(normalizeSlide);
    const idx = list.findIndex(x => x.id === id);
    if (idx < 0) return res.json({ success: false, msg: '未找到该轮播图' });
    const b = req.body || {};
    const _oldImage = String(list[idx].image || '');       // ★ 换图后要删旧文件
    // 白名单：只认这几个字段，其余一律忽略（防字段注入）
    ['image', 'title', 'subtitle', 'link', 'kicker', 'cta', 'order', 'enabled'].forEach(k => {
        if (Object.prototype.hasOwnProperty.call(b, k)) {
            if (k === 'link') list[idx].link = safeSlideLink(b.link);
            else if (k === 'order') list[idx].order = Number(b.order) || 0;
            else if (k === 'enabled') list[idx].enabled = !!b.enabled;
            else list[idx][k] = String(b[k] || '');
        }
    });
    if (Object.prototype.hasOwnProperty.call(b, 'image')) {
        const img = String(list[idx].image || '').trim();
        if (!/^https?:\/\//i.test(img) && !/^\//.test(img)) {
            return res.json({ success: false, msg: '图片地址需为 http(s) 链接或站内路径' });
        }
    }
    list[idx].updatedAt = Date.now();
    writeHomeSlides(list);
    // ★ 换了图就把旧的上传图删掉（外链图 / 站内非图床路径不动）
    if (Object.prototype.hasOwnProperty.call(b, 'image')) {
        const _oldN = _homeImgName(_oldImage);
        const _newN = _homeImgName(list[idx].image);
        if (_oldN && _oldN !== _newN) {
            const _del = _homeDeleteImages([_oldN], _homeSlideImageRefs(list));
            if (_del) console.log(`[HOME_SLIDES] 换图删除旧图 ${_oldN}`);
        }
    }
    console.log(`[HOME_SLIDES] 更新 ${id}`);
    res.json({ success: true, data: list[idx] });
});

app.post('/api/home/slides/delete/:id', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const id = String(req.params.id || '');
    const list = readHomeSlides().map(normalizeSlide);
    const removed = list.find(x => x.id === id);
    const next = list.filter(x => x.id !== id);
    if (next.length === list.length) return res.json({ success: false, msg: '未找到该轮播图' });
    writeHomeSlides(next);
    // ★ 顺手把这张轮播图的上传图删掉（还被其它轮播图引用的不删）
    let _imgDel = 0;
    const _fn = _homeImgName(removed && removed.image);
    if (_fn) _imgDel = _homeDeleteImages([_fn], _homeSlideImageRefs(next));
    console.log(`[HOME_SLIDES] 删除 ${id}（清理图片 ${_imgDel}）`);
    res.json({ success: true, imagesDeleted: _imgDel });
});

app.post('/api/home/slides/sort', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const ids = (req.body && Array.isArray(req.body.ids)) ? req.body.ids.map(String) : [];
    if (!ids.length) return res.json({ success: false, msg: '排序数据为空' });
    const list = readHomeSlides().map(normalizeSlide);
    const map = {};
    list.forEach(x => { map[x.id] = x; });
    const next = [];
    // 先按传入顺序收集已存在的，再把没出现在 ids 里的追加到末尾（防止丢数据）
    ids.forEach(id => { if (map[id]) { next.push(map[id]); delete map[id]; } });
    Object.keys(map).forEach(k => next.push(map[k]));
    next.forEach((x, i) => { x.order = (i + 1) * 10; });
    writeHomeSlides(next);
    console.log(`[HOME_SLIDES] 重排序 ${next.length} 张`);
    res.json({ success: true });
});

/* ==========================================================================
 * ===== ★ dev332：管理员公告（插件顶端显示版本更新公告）=====
 * 一个全局公告对象存 codemao_data/site_notice.json：
 *   { title, text, link, enabled, type, updatedAt, updatedBy }
 * 管理员在后台「公告管理」分区增改；客户端/扩展通过公开只读 API 拉取，
 * 在插件顶端横幅展示。安全：text 截断 + link 只放行 http(s)/站内路径。
 * ========================================================================== */
const SITE_NOTICE_FILE = path.join(DATA_DIR, 'site_notice.json');
function readSiteNotice() {
    try {
        const d = JSON.parse(fs.readFileSync(SITE_NOTICE_FILE, 'utf-8'));
        return (d && typeof d === 'object') ? d : {};
    } catch (e) { return {}; }
}
function writeSiteNotice(d) {
    try { fs.mkdirSync(DATA_DIR, { recursive: true }); fs.writeFileSync(SITE_NOTICE_FILE, JSON.stringify(d, null, 2), 'utf-8'); }
    catch (e) {}
}
function safeNoticeLink(u) {
    const s = String(u || '').trim();
    if (/^https?:\/\//i.test(s)) return s;
    if (/^(\/|#)/.test(s) && !/^\/\//.test(s)) return s;   // 挡 //evil.com 协议相对地址
    return '';
}
function normalizeNotice(b, prev) {
    prev = prev || {};
    return {
        title: String(b.title != null ? b.title : (prev.title || '')).slice(0, 40),
        text: String(b.text != null ? b.text : (prev.text || '')).slice(0, 200),
        link: (b.link != null ? safeNoticeLink(b.link) : (prev.link || '')),
        type: ['info', 'update', 'warn', 'success'].indexOf(b.type) >= 0 ? b.type : (prev.type || 'update'),
        enabled: b.enabled != null ? !!b.enabled : (prev.enabled !== false),
        updatedAt: Date.now(),
        updatedBy: (prev.updatedBy || '')
    };
}
// 公开只读：插件/官网拉取当前公告（未启用返回 enabled:false）
// ★ 用 /api/home/ 前缀：nginx 已放行该前缀 → 3003，无需改 nginx（走共享盘工作流）
app.get('/api/home/notice', function (req, res) {
    const d = readSiteNotice();
    /* ★ dev336：绝不能走 normalizeNotice —— 它里面 updatedAt:Date.now() 会让
       【每次 GET 都生成新时间戳】⇒ 客户端记住的 ack 永远对不上
       ⇒ 用户点关闭后刷新页面横幅又冒出来。
       直接读文件里的固定值。 */
    res.json({
        success: true,
        enabled: d.enabled !== false && !!d.text,
        title: d.title || '',
        text: d.text || '',
        link: d.link || '',
        type: d.type || 'update',
        updatedAt: d.updatedAt || 0
    });
});
// 管理员：保存公告
app.post('/api/admin/notice/save', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const b = req.body || {};
    const text = String(b.text || '').trim();
    if (!text) return res.json({ success: false, msg: '请填写公告内容' });
    const a = getAdmin(req);
    const prev = readSiteNotice();
    const n = normalizeNotice(b, prev);
    n.updatedBy = (a && a.nickname) || '管理员';
    writeSiteNotice(n);
    /* ★ dev335：发布公告时给【所有用户】写一条站内通知（只在新公告/内容变更时发，
       避免每次点保存都刷屏）。公告横幅 + 通知中心双通道，确保用户能看到。 */
    var _changed = !prev.text || String(prev.text) !== String(n.text);
    var _notified = 0;
    if (_changed) {
        try {
            var users = readData('users') || [];
            var list = readData('notifications');
            if (!Array.isArray(list)) list = [];
            var now = Date.now();
            var link = n.link || '/index-spa.html';
            users.forEach(function (u) {
                var uid = u && u.id;
                if (!uid) return;
                list.push({
                    id: 'ntf_' + now + '_' + String(uid).slice(-6) + '_' + Math.random().toString(36).substr(2, 5),
                    toUserId: String(uid),
                    type: 'site_notice',
                    title: n.title || '站点公告',
                    body: n.text,
                    link: link,
                    read: false,
                    createdAt: now + _notified   /* 微错开，避免同毫秒排序抖动 */
                });
                _notified++;
            });
            if (list.length > 5000) list = list.slice(list.length - 5000);
            writeData('notifications', list);
        } catch (eN) { console.log('[SITE_NOTICE] 写通知失败:', eN.message); }
    }
    console.log(`[SITE_NOTICE] 公告已更新 by ${n.updatedBy}: ${text.slice(0, 30)} (通知 ${_notified} 人)`);
    res.json({ success: true, data: n, notified: _notified });
});
// 管理员：关闭/开启公告（不删内容，方便再开）
app.post('/api/admin/notice/toggle', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const d = readSiteNotice();
    d.enabled = req.body && req.body.enabled != null ? !!req.body.enabled : !d.enabled;
    d.updatedAt = Date.now();
    writeSiteNotice(d);
    res.json({ success: true, enabled: !!d.enabled });
});

// ===== 首页「精选开源积木 / 精选协作者招募」（wr33h 2026-10-07）=====
// 需求（用户原话）：首页要加这两个栏目，**由管理员手动勾选**上首页，不按热度自动排。
// 设计：只存 id + order 两样，展示字段在读取时从各自的数据源实时取，
//   这样积木/招募改了标题、封面、点赞数，首页自动跟着变，不会出现两份不一致的副本。
const HOME_PICKS_FILE = path.join(DATA_DIR, 'home_picks.json');
const HOME_PICK_KINDS = ['osb', 'recruit', 'work', 'forum'];
/* ★ wr54：forum（论坛帖）加入首页精选 —— 用户要求四个栏目（都来评/协作招募/开源积木/论坛帖）
 *   集中在同一个面板管理，论坛帖不再只靠论坛里的「加精」。
 *   首页「精选帖」优先读 picks.forum，为空时回退旧的 sort=featured（论坛加精）数据。 */
/* ★ wr33k 用户原话：「你是不管什么板块都是这几个关键词是吧？！」
 *   之前三个栏目共用一份 HOME_PICK_KEYWORDS，结果「发布开源积木」里也冒出「神作推荐/
 *   新手必玩」这种明显只适合评作品的词。改成**每个 kind 一份**，
 *   前端发布弹窗按自己的 kind 取，绝不再串。
 *   ★ 「首页投稿」三个 kind 都有 —— 它是触发审批流程的通用申请关键词，不是内容标签。 */
/* ★★★ 2026-11-11 发布【主题分类】+ 个性化推荐基础设施 */
const POST_CATEGORY_WHITELIST = {
    work: ['游戏', '音乐', '教程', '学习', '动画', '其他'],
    recruit: ['美工', '程序', '策划', '全能', '音效', '其他'],
    osb: ['效果', '动画', '逻辑', '素材', '游戏', '其他']
};
function _postCat(kind, v) {
    v = String(v == null ? '' : v).trim().slice(0, 12);
    return (POST_CATEGORY_WHITELIST[kind] || []).indexOf(v) >= 0 ? v : '';
}
/* 用户分类亲和度：浏览+1 点赞+3 评论+2 获取+5 加入协作+4；
   指数衰减（每次写入先乘 0.9995^小时，保留近期偏好） */
const AFFINITY_DIR = path.join(DATA_DIR, 'cc_affinity');
try { if (!fs.existsSync(AFFINITY_DIR)) fs.mkdirSync(AFFINITY_DIR, { recursive: true }); } catch (eMk) {}
function _affFile(uid) { return path.join(AFFINITY_DIR, String(uid).replace(/[^0-9A-Za-z_]/g, '').slice(0, 24) + '.json'); }
function _affRead(uid) {
    try { return JSON.parse(fs.readFileSync(_affFile(uid), 'utf8')) || {}; } catch (e) { return {}; }
}
function _affTrack(uid, kind, category, weight) {
    try {
        uid = String(uid || ''); category = String(category || '').trim();
        if (!uid || !/^[0-9A-Za-z_]{1,24}$/.test(uid) || !category) return;
        const doc = _affRead(uid);
        const now = Date.now();
        const hrs = Math.max(0, (now - (doc.at || now)) / 3600000);
        const decay = Math.pow(0.9995, hrs);
        const cats = doc.c || {};
        Object.keys(cats).forEach(k => { cats[k] = (Number(cats[k]) || 0) * decay; });
        const key = kind + ':' + category;
        cats[key] = (cats[key] || 0) + weight;
        fs.writeFileSync(_affFile(uid), JSON.stringify({ at: now, c: cats }));
    } catch (e) {}
}
function _affScore(uid, postKind, postCat) {
    if (!uid || !postCat) return 0;
    try {
        const doc = _affRead(uid);
        const v = (doc.c || {})[postKind + ':' + postCat];
        if (!v) return 0;
        const hrs = Math.max(0, (Date.now() - (doc.at || Date.now())) / 3600000);
        return v * Math.pow(0.9995, hrs);
    } catch (e) { return 0; }
}
/** 推荐打分：热度（对数压缩+时间衰减）× 分类亲和加权 */
function _recScore(uid, kind, post, hot) {
    var ageH = Math.max(0, (Date.now() - (post.createdAt || 0)) / 3600000);
    var base = Math.log(1 + (hot || 0)) * 10 / Math.pow(ageH + 6, 0.45);
    var aff = _affScore(uid, kind, post.category);
    return base * (1 + Math.min(1.5, aff / 30)) + (post.category ? 0.5 : 0);
}

const HOME_PICK_KEYWORDS_BY_KIND = {
    /* 大家都来评（作品） */
    work: ['首页投稿', '神作推荐', '新手必玩', '创意满分', '玩法独特', '视觉惊艳', '逻辑清奇', '声优好评'],
    /* 开源积木：积木是「拿来用」的，关键词围绕复用性/易用性/用途 */
    osb: ['首页投稿', '一键复用', '积木工厂', '新手友好', '教学神器', '效率工具', '炫酷效果', '实用素材'],
    /* 协作者招募：围绕「缺人/找队友」 */
    recruit: ['首页投稿', '急找队友', '缺人组队', '长期招新', '有经验优先', '可带新人', '项目已上线', '急需美术'],
    /* 论坛帖（wr54）：围绕内容价值；论坛发帖不弹关键词药丸，候选池直接全量列表 */
    forum: ['首页投稿', '精华教程', '干货分享', '新手必看', '资源合集', '热议中']
};
const HOME_PICK_KEYWORDS = HOME_PICK_KEYWORDS_BY_KIND.work;   // 兼容旧引用
const HOME_PICK_APPLY_KW = '首页投稿';

/** 取某板块的关键词白名单；未知 kind 退回 work（保底不会返回空数组导致前端药丸消失） */
function homePickKeywords(kind) {
    var k = String(kind || '').trim();
    return HOME_PICK_KEYWORDS_BY_KIND[k] || HOME_PICK_KEYWORDS_BY_KIND.work;
}
/** 白名单过滤（前端传来的关键词只认本板块的） */
function filterPickKeywords(kind, arr) {
    var allow = homePickKeywords(kind);
    var out = [];
    (Array.isArray(arr) ? arr : []).forEach(function (k) {
        k = String(k == null ? '' : k).trim();
        if (k && allow.indexOf(k) !== -1 && out.indexOf(k) === -1) out.push(k);
    });
    return out.slice(0, 3);
}

function readHomePicks() {
    try {
        const o = JSON.parse(fs.readFileSync(HOME_PICKS_FILE, 'utf-8'));
        if (!o || typeof o !== 'object') return { osb: [], recruit: [], work: [], forum: [] };
        // 归一化：过滤非法 kind、非法 id，补order
        const out = { osb: [], recruit: [], work: [], forum: [] };
        HOME_PICK_KINDS.forEach(function (k) {
            const arr = Array.isArray(o[k]) ? o[k] : [];
            out[k] = arr
                .map(function (it, i) {
                    const src = (it && typeof it === 'object') ? it : { id: it };
                    const id = String(src.id || '').trim();
                    if (!id) return null;
                    return { id: id, order: (typeof src.order === 'number') ? src.order : ((i + 1) * 10) };
                })
                .filter(Boolean);
        });
        return out;
    } catch (e) { return { osb: [], recruit: [], work: [], forum: [] }; }
}
function writeHomePicks(obj) {
    fs.writeFileSync(HOME_PICKS_FILE, JSON.stringify(obj, null, 2), 'utf-8');
}

// 从开源积木数据源里按 id 取卡片（listOsbPosts/_osbCard 是本文件已定义的）
function pickOsbById(id) {
    try {
        var all = listOsbPosts().map(_osbCard);
        var p = all.find(function (x) { return String(x.id) === String(id); });
        return p || null;
    } catch (e) { return null; }
}
// 从招募数据源里按 id 取卡片
function pickRecruitById(id) {
    try {
        var files = fs.readdirSync(RECRUIT_DIR).filter(function (f) { return f.endsWith('.json'); });
        for (var i = 0; i < files.length; i++) {
            var p;
            try { p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, files[i]), 'utf-8')); } catch (e) { continue; }
            if (String(p.id) !== String(id)) continue;
            var comments = Array.isArray(p.comments) ? p.comments : [];
            var aNick = p.authorNickname || p.authorName || '';
            var aAvatar = p.authorAvatar || '';
            if ((!aNick || !aAvatar) && p.authorId) {
                var ai = enrichUserInfos([p.authorId])[p.authorId];
                if (ai) { if (!aNick) aNick = ai.nickname || ''; if (!aAvatar) aAvatar = ai.avatar || ''; }
            }
            return _ccAttachFaces({
                id: String(p.id || ''),
                workId: p.workId ? String(p.workId) : '',
                workName: p.workName || '',
                intro: String(p.description || '').slice(0, 200),
                coverImage: _recruitCoverRef(p.coverImage) || p.coverImage || _recruitFirstIntro(p.introImages),
                authorName: aNick,
                authorNickname: aNick,
                authorAvatar: aAvatar,
                joinMode: p.joinMode || 'apply',
                collaboratorCount: Array.isArray(p.collaborators) ? p.collaborators.length : 0,
                commentCount: comments.length,
                likeCount: (typeof p.likes === 'number') ? p.likes : (Array.isArray(p.likedUsers) ? p.likedUsers.length : 0),
                createdAt: p.createdAt || 0
            }, p.authorId);
        }
        return null;
    } catch (e) { return null; }
}

// ★ wr33i：从「大家都来评」数据源里按 postId 取卡片
//   （首页投稿栏 = 精选的评作品帖。★ 注意 work-review/:id 的 id 是 **postId**，不是 workId）
function pickWorkById(id) {
    try {
        var all = readWorkReviews();
        var p = all.find(function (x) { return String(x.id) === String(id); });
        if (!p) return null;
        var w = p.work || {};
        return _ccAttachFaces({
            id: String(p.id || ''),
            workId: String(p.workId || ''),
            workName: w.work_name || w.name || '',
            intro: String(p.authorNote || '').slice(0, 200),
            coverImage: w.preview || w.player_url || '',
            authorName: p.authorNickname || '',
            authorNickname: p.authorNickname || '',
            authorAvatar: p.authorAvatar || '',
            likes: p.likes || 0,
            commentCount: Array.isArray(p.comments) ? p.comments.length : 0,
            keywords: Array.isArray(p.keywords) ? p.keywords : [],
            createdAt: p.createdAt || 0
        }, p.authorId);
    } catch (e) { console.log('[PICKS_DIAG] pickWorkById(' + id + ') THROW: ' + (e && e.stack || e)); return null; }
}

/* ★ wr54：从论坛数据源取精选帖卡片（复用 _fCard，字段和 /api/forum/posts 列表完全一致） */
function pickForumById(id) {
    try {
        var p = _fPosts().find(function (x) { return String(x.id) === String(id); });
        if (!p || !_fStatusOk(p)) return null;
        var c = _fCard(p, null, '');
        return _ccAttachFaces({
            id: String(c.id),
            title: c.title || '',
            intro: c.excerpt || '',
            coverImage: c.cover || '',
            sectionName: c.sectionName || '',
            authorName: c.authorName || '',
            authorNickname: c.authorName || '',
            authorAvatar: c.authorAvatar || '',
            views: c.views || 0,
            likes: c.likeCount || 0,
            commentCount: c.commentCount || 0,
            keywords: [],
            createdAt: c.createdAt || 0
        }, c.authorId);
    } catch (e) { return null; }
}

/* 公开：读取候选关键词预设。
 * ★ wr33k：支持 ?kind=osb|recruit|work 按板块返回不同的词；不带 kind 时返回
 *   { work:[...], osb:[...], recruit:[...] } 全量映射（前端可一次拿全）。
 *   仍兼容旧契约：?kind=all 或不传时额外给一份扁平 list（= work 的词）。 */
app.get('/api/home/picks/keywords', (req, res) => {
    var kind = String((req.query && req.query.kind) || '').trim();
    if (kind && kind !== 'all' && HOME_PICK_KEYWORDS_BY_KIND[kind]) {
        return res.json({
            success: true, kind: kind,
            list: HOME_PICK_KEYWORDS_BY_KIND[kind],
            apply: HOME_PICK_APPLY_KW
        });
    }
    res.json({
        success: true,
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，不再依赖推送的过期缓存） */
        byKind: HOME_PICK_KEYWORDS_BY_KIND,
        list: HOME_PICK_KEYWORDS_BY_KIND.work,   // 旧字段，别删
        apply: HOME_PICK_APPLY_KW
    });
});

// 公开：读取首页精选（osb / recruit / work / forum 四个数组，按 order 升序）
/* ★★★ 2026-11-11 首页【个性化推荐流】：三板块混合，登录用户按分类亲和度排序。
   GET /api/cc/feed?limit=24 */
app.get('/api/cc/feed', function (req, res) {
    try {
        var uid = '';
        try { uid = String(_reqUid(req) || ''); } catch (eU) {}
        var limit = Math.min(60, Math.max(6, parseInt(req.query.limit, 10) || 24));
        var items = [];
        // osb
        try {
            listOsbPosts().slice(-200).forEach(function (p) {
                var hot = (p.gets || 0) * 3 + (p.likes || 0) * 2 + ((p.comments || []).length);
                items.push({ kind: 'osb', id: p.id, title: p.title || '', category: p.category || '',
                             hot: hot, createdAt: p.createdAt || 0, score: _recScore(uid, 'osb', p, hot) });
            });
        } catch (e1) {}
        // work reviews
        try {
            readWorkReviews().slice(-200).forEach(function (p) {
                var hot = (p.viewCount || 0) + (p.likes || 0) * 3 + ((p.comments || []).length) * 2;
                items.push({ kind: 'work', id: p.id, title: (p.work && (p.work.work_name || p.work.name)) || p.title || '', category: p.category || '',
                             hot: hot, createdAt: p.createdAt || 0, score: _recScore(uid, 'work', p, hot) });
            });
        } catch (e2) {}
        // recruit
        try {
            fs.readdirSync(RECRUIT_DIR).filter(function (f) { return f.endsWith('.json'); }).slice(0, 200).forEach(function (f) {
                try {
                    var p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf8'));
                    var hot = (p.likes || 0) * 3 + ((p.comments || []).length) * 2;
                    items.push({ kind: 'recruit', id: p.id || f.replace('.json', ''), title: p.workName || p.title || '', category: p.category || '',
                                 hot: hot, createdAt: p.createdAt || 0, score: _recScore(uid, 'recruit', p, hot) });
                } catch (eP) {}
            });
        } catch (e3) {}
        // 打分排序 + 板块轮流保持多样性（同一轮不连续 3 条同板块）
        items.sort(function (a, b) { return b.score - a.score; });
        var out = [], runKind = '', runN = 0, alt = [];
        items.forEach(function (x) {
            if (out.length >= limit) return;
            if (x.kind === runKind) runN++; else { runKind = x.kind; runN = 1; }
            if (runN > 3) { alt.push(x); return; }
            out.push({ kind: x.kind, id: x.id, title: x.title, category: x.category, hot: x.hot, createdAt: x.createdAt });
        });
        for (var ai = 0; ai < alt.length && out.length < limit; ai++) {
            var x = alt[ai];
            out.push({ kind: x.kind, id: x.id, title: x.title, category: x.category, hot: x.hot, createdAt: x.createdAt });
        }
        res.json({ success: true, personalized: !!uid, list: out });
    } catch (e) {
        res.status(500).json({ success: false, msg: String((e && e.message) || e) });
    }
});

app.get('/api/home/picks', (req, res) => {
    const cfg = readHomePicks();
    const out = { success: true, osb: [], recruit: [], work: [], forum: [] };
    HOME_PICK_KINDS.forEach(function (k) {
        const ids = (cfg[k] || []).slice().sort(function (a, b) { return a.order - b.order; }).map(function (x) { return x.id; });
        const getter = (k === 'osb') ? pickOsbById : (k === 'recruit') ? pickRecruitById : (k === 'forum') ? pickForumById : pickWorkById;
        out[k] = ids.map(function (id) { return getter(id); })
            // 源数据被作者删掉了 => 这一条自动消失，不留空壳
            .filter(Boolean);
    });
    res.json(out);
});

// 公开：读取候选池（后台勾选用；前端也可只读）
app.get('/api/home/picks/candidates/:kind', (req, res) => {
    const kind = String(req.params.kind || '');
    if (!HOME_PICK_KINDS.includes(kind)) return res.status(400).json({ success: false, msg: 'kind 必须是 osb / recruit / work / forum' });
    let list = [];
    if (kind === 'osb') {
        try { list = listOsbPosts().map(_osbCard).slice(0, 100); } catch (e) { list = []; }
    } else if (kind === 'work') {
        /* ★ wr33i：首页投稿候选池 = 大家都来评的帖子（按发布时间倒序）。
           ★ pickWorkById 接的是 **postId**，不是 post 对象 —— 写成 .map(pickWorkById)
             会把整个 post 传进去，String(post)===String(postId) 永远 false，整个候选池空且不报错。 */
        try { list = readWorkReviews().slice(0, 100).map(function (p) { return pickWorkById(p.id); }).filter(Boolean); } catch (e) { list = []; }
    } else if (kind === 'forum') {
        /* ★ wr54：论坛帖候选池（最新在前，500 上限里取 100） */
        try {
            list = _fPosts().filter(_fStatusOk).slice(0, 100)
                .map(function (p) { return pickForumById(p.id); }).filter(Boolean);
        } catch (e) { list = []; }
    } else {
        try {
            const files = fs.readdirSync(RECRUIT_DIR).filter(function (f) { return f.endsWith('.json'); });
            list = files.map(function (f) { return pickRecruitById(path.basename(f, '.json')); }).filter(Boolean).slice(0, 100);
        } catch (e) { list = []; }
    }
    res.json({ success: true, list: list });
});

/* ★ wr33i：管理员贴链接添加（用户原话「你贴进去 https://.../osb/osb_xxx 就把这个放进精选」）
 *   支持完整网址、站内路径（/osb/:id）、裸 id 三种写法。
 *   ★ work-review/:id 的 id 是 postId（形如 wr_xxx），不是 workId。 */
function parsePickLink(raw) {
    let s = String(raw || '').trim();
    if (!s) return null;
    // 完整网址 => 取 pathname
    const hm = s.match(/^[a-z]+:\/\/[^/]+(\/[^?#]*)/i);
    if (hm) s = hm[1];
    else s = s.split(/[?#]/)[0];
    s = s.replace(/^\/+|\/+$/g, '');
    const parts = s.split('/').filter(Boolean);
    let kind = null, id = '';
    if (parts.length >= 2) {
        const prev = parts[parts.length - 2].toLowerCase();
        const prev2 = parts.length >= 3 ? parts[parts.length - 3].toLowerCase() : '';
        const last = parts[parts.length - 1];
        if (prev === 'osb') kind = 'osb';
        else if (prev === 'recruit') kind = 'recruit';
        else if (prev === 'work-review' || prev === 'workreview') kind = 'work';
        else if (prev === 'p') kind = 'forum';                       // /forum/p/<id>
        else if (prev === 'play' && prev2 === 'work') kind = 'work'; // shequ /work/play/<id>
        else if (prev === 'work') kind = 'work';                     // shequ /work/<id>
        id = last;
    } else if (parts.length === 1) {
        id = parts[0];
        if (/^wr[_-]/i.test(id)) kind = 'work';
        else if (/^osb[_-]/i.test(id)) kind = 'osb';
        else if (/^\d+$/.test(id)) kind = 'work';                    // 裸数字 = 社区作品ID
        else kind = 'recruit';
    } else return null;
    id = decodeURIComponent(id || '').trim();
    if (!id || !/^[A-Za-z0-9_.-]{1,80}$/.test(id)) return null;
    if (!kind) return null;
    return { kind: kind, id: id };
}
app.post('/api/home/picks/add-by-link', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const { link, kind: wantKind, section } = (req.body || {});
    const parsed = parsePickLink(link);
    if (!parsed) return res.json({ success: false, msg: '无法识别这个链接，请贴 /osb/xxx、/recruit/xxx、/forum/p/xxx、/work-review/xxx 或社区作品链接' });
    // 前端显式指定了分类就以它为准（用户可在下拉里改）
    const kind = (HOME_PICK_KINDS.includes(wantKind)) ? wantKind : parsed.kind;
    /* ★ wr54：work 类（评作品帖 / 社区作品链接）统一落到首页「推荐作品」栏，
     *   不再写无人渲染的 picks.work（用户拍板：都来评的精选就上推荐作品那一栏） */
    if (kind === 'work') {
        let src = null;
        if (/^\d+$/.test(parsed.id)) src = { workId: parsed.id };
        else { const p = pickWorkById(parsed.id); if (p) src = p; }
        if (!src) return res.json({ success: false, msg: '没找到这条内容（可能已被作者删除）' });
        const r = _recAddWork(src, section, '[首页精选·链接添加]');
        console.log(`[HOME_PICKS] 链接添加(work→推荐作品): workId=${r.workId || '?'} from=${String(link).slice(0, 120)}`);
        return res.json(r.ok ? { success: true, kind: 'work', id: r.workId } : { success: false, msg: r.msg });
    }
    const getter = (kind === 'osb') ? pickOsbById : (kind === 'recruit') ? pickRecruitById : pickForumById;
    if (!getter(parsed.id)) return res.json({ success: false, msg: '没找到这条内容（可能已被作者删除）' });
    const cfg = readHomePicks();
    if (cfg[kind].some(function (x) { return x.id === parsed.id; })) return res.json({ success: false, msg: '该条目已在首页精选里' });
    const maxOrder = cfg[kind].reduce(function (m, x) { return Math.max(m, x.order || 0); }, 0);
    cfg[kind].push({ id: parsed.id, order: maxOrder + 10 });
    writeHomePicks(cfg);
    console.log(`[HOME_PICKS] 链接添加: kind=${kind} id=${parsed.id} from=${String(link).slice(0, 120)}`);
    res.json({ success: true, kind: kind, id: parsed.id });
});

// 管理员：新增一条精选（去重同 kind 同 id）
app.post('/api/home/picks/add', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const { kind, id } = (req.body || {});
    if (!HOME_PICK_KINDS.includes(kind)) return res.status(400).json({ success: false, msg: 'kind 必须是 osb / recruit / work / forum' });
    const sid = String(id || '').trim();
    if (!sid) return res.status(400).json({ success: false, msg: '缺少 id' });
    /* ★ wr54：work（评作品帖）→ 进「推荐作品」栏（见 _recAddWork 注释） */
    if (kind === 'work') {
        const p = pickWorkById(sid);
        if (!p) return res.json({ success: false, msg: '没找到这条评作品帖（可能已被作者删除）' });
        const r = _recAddWork(p, (req.body || {}).section, '[首页精选·候选池]');
        return res.json(r.ok ? { success: true } : { success: false, msg: r.msg });
    }
    const cfg = readHomePicks();
    if (cfg[kind].some(function (x) { return x.id === sid; })) return res.json({ success: false, msg: '该条目已在首页精选里' });
    const maxOrder = cfg[kind].reduce(function (m, x) { return Math.max(m, x.order || 0); }, 0);
    cfg[kind].push({ id: sid, order: maxOrder + 10 });
    writeHomePicks(cfg);
    console.log(`[HOME_PICKS] 新增精选: kind=${kind} id=${sid}`);
    res.json({ success: true });
});

// 管理员：删除一条精选
app.post('/api/home/picks/remove', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const { kind, id } = (req.body || {});
    if (!HOME_PICK_KINDS.includes(kind)) return res.status(400).json({ success: false, msg: 'kind 必须是 osb / recruit / work' });
    const sid = String(id || '').trim();
    const cfg = readHomePicks();
    const before = cfg[kind].length;
    cfg[kind] = cfg[kind].filter(function (x) { return x.id !== sid; });
    if (cfg[kind].length === before) return res.json({ success: false, msg: '未找到该精选' });
    writeHomePicks(cfg);
    console.log(`[HOME_PICKS] 删除精选: kind=${kind} id=${sid}`);
    res.json({ success: true });
});

// 管理员：调整顺序（ids 为该 kind 的完整有序 id 数组）
app.post('/api/home/picks/sort', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const { kind, ids } = (req.body || {});
    if (!HOME_PICK_KINDS.includes(kind)) return res.status(400).json({ success: false, msg: 'kind 必须是 osb / recruit / work' });
    if (!Array.isArray(ids)) return res.json({ success: false, msg: '缺少 ids 数组' });
    const cfg = readHomePicks();
    cfg[kind] = ids.map(function (id, i) { return { id: String(id), order: (i + 1) * 10 }; })
        .filter(function (x) { return x.id; });
    writeHomePicks(cfg);
    res.json({ success: true });
});



// ── 轮播图专属图床（只有管理员能传） ─────────────────────────────────────
//   刻意与论坛图床分开：轮播图是站点门面，独立目录便于单独统计与清理。
var HOME_IMG_DIR = path.join(DATA_DIR, 'home_images');
try { if (!fs.existsSync(HOME_IMG_DIR)) fs.mkdirSync(HOME_IMG_DIR, { recursive: true }); } catch (e) {}
/* ★ 2026-10-11（用户要求）：「确保论坛上/其他地方上传的所有图片在删除帖子/未使用后把所有图片删除！」
 *   轮播图以前只删 JSON 记录，图床文件一直留在 home_images/ 里越堆越多。
 *   这里补上：换图 / 删图时，把「不再被任何一张轮播图引用」的文件真正从磁盘删掉。 */
function _homeImgName(u) {
    var m = /^\/api\/home\/images\/([A-Za-z0-9._-]+)$/.exec(String(u == null ? '' : u).trim());
    return m ? m[1] : '';
}
function _homeSlideImageRefs(list, exceptId) {
    var refs = {};
    (list || []).forEach(function (s) {
        if (exceptId !== undefined && String(s && s.id) === String(exceptId)) return;
        var n = _homeImgName(s && s.image);
        if (n) refs[n] = 1;
    });
    return refs;
}
function _homeDeleteImages(names, refs) {
    var n = 0;
    (names || []).forEach(function (fn) {
        if (!fn || (refs && refs[fn])) return;
        try {
            var fp = path.join(HOME_IMG_DIR, fn);
            if (fs.existsSync(fp)) { fs.unlinkSync(fp); n++; }
        } catch (e) {}
    });
    return n;
}
var HOME_IMG_MAX = Math.round(3 * 1024 * 1024);   // 首页大图放宽到 3MB
var homeImgUpload = multer({
    storage: multer.diskStorage({
        destination: HOME_IMG_DIR,
        filename: function (req, file, cb) { cb(null, 'h' + Date.now() + '_' + Math.random().toString(36).slice(2, 8) + (path.extname(file.originalname) || '.jpg')); }
    }),
    limits: { fileSize: HOME_IMG_MAX },
    fileFilter: function (req, file, cb) { cb(null, /^image\//i.test(file.mimetype)); }
});
app.post('/api/home/slides/upload', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    homeImgUpload.single('file')(req, res, function (err) {
        if (err) {
            var tooBig = err && (err.code === 'LIMIT_FILE_SIZE');
            return res.status(tooBig ? 413 : 400).json({ success: false, msg: tooBig ? '图片超过 3MB，请压缩后再上传' : ('上传失败：' + (err.message || 'unknown')) });
        }
        if (!req.file) return res.status(400).json({ success: false, msg: '没有收到图片文件' });
        var fn = verifyUploadedImage(req.file.path);
        if (!fn) return res.status(400).json({ success: false, msg: '只能上传真实图片（jpg/png/gif/webp/bmp）' });
        var fp = path.join(HOME_IMG_DIR, fn);
        function done(name) { res.json({ success: true, filename: name, url: '/api/home/images/' + name }); }
        // 服务端压缩到宽 1920、JPEG q84（hero 横向大图，宽度给足）
        if (_forumSharp) {
            var out = fp.replace(/\.[a-z]+$/i, '') + '.jpg';
            _forumSharp(fp).rotate().resize({ width: 1920, withoutEnlargement: true }).jpeg({ quality: 84, mozjpeg: true }).toFile(out)
                .then(function () { try { if (out !== fp) fs.unlinkSync(fp); } catch (e) {} done(path.basename(out)); })
                .catch(function () { done(fn); });
            return;
        }
        done(fn);
    });
});
app.get('/api/home/images/:filename', function (req, res) {
    var fn = path.basename(String(req.params.filename || ''));
    if (!fn || /[\\/]/.test(fn)) return res.status(400).end();
    var fp = path.join(HOME_IMG_DIR, fn);
    if (!fs.existsSync(fp)) return res.status(404).end();
    setImageHeaders(res);
    res.setHeader('Cache-Control', 'public, max-age=604800');
    res.sendFile(fp);
});

/* ══════════════ ★ wr33i：三个栏目共用的「申请上首页」审批队列 ══════════════
 * 用户原话：「能通过链接添加，也能审批申请！！！（给协作者招募、开源积木也加上一些候选关键词，
 *   包括"首页投稿"）（CSS和大家都来评要一样！）」
 * ⇒ 和「首页投稿审批」完全同一套流程，只是队列来源扩展到 osb / recruit / work 三种内容。
 *   work（大家都来评的帖子）**同时**写老的 home_submissions.json（用户侧「我的投稿状态」还读它），
 *   两边都写是因为管理面板现在只有一套审批 UI，只写老队列的话新面板的「首页投稿」tab 会永远空。 */
const HOME_PICK_REQ_FILE = path.join(DATA_DIR, 'home_pick_requests.json');
function readHomePickReqs() {
    try {
        const o = JSON.parse(fs.readFileSync(HOME_PICK_REQ_FILE, 'utf-8'));
        return (Array.isArray(o) && o.length) ? o : (Array.isArray(o && o.list) ? o.list : []);
    } catch (e) { return []; }
}
function writeHomePickReqs(list) {
    try { fs.writeFileSync(HOME_PICK_REQ_FILE, JSON.stringify(list, null, 2), 'utf-8'); } catch (e) {}
}
// 入队（幂等：同 kind 同 id 已有 pending 就不重复加）
function enqueueHomePickReq(kind, itemId, authorId, authorName, authorAvatar, keywords) {
    try {
        if (!HOME_PICK_KINDS.includes(kind)) return false;
        const sid = String(itemId || '').trim();
        if (!sid) return false;
        const list = readHomePickReqs();
        if (list.some(function (x) { return x.status === 'pending' && x.kind === kind && String(x.itemId) === sid; })) return false;
        const getter = (kind === 'osb') ? pickOsbById : (kind === 'recruit') ? pickRecruitById : pickWorkById;
        const card = getter(sid) || {};
        list.push({
            id: 'hpr_' + Date.now().toString(36) + Math.random().toString(36).substr(2, 6),
            kind: kind,
            itemId: sid,
            title: card.workName || card.title || '',
            cover: card.coverImage || '',
            submitterId: String(authorId || ''),
            submitterNickname: authorName || '',
            submitterAvatar: authorAvatar || '',
            keywords: Array.isArray(keywords) ? keywords.map(String).slice(0, 3) : [],
            status: 'pending',
            decidedBy: null, decidedAt: null, reason: '',
            createdAt: Date.now()
        });
        writeHomePickReqs(list);
        console.log('[HOME-PICK-REQ] 新申请入队:', kind, sid, 'by', authorName);
        return true;
    } catch (e) { console.log('[HOME-PICK-REQ] enqueue fail:', e.message); return false; }
}
// 管理员：读申请列表（?kind=osb&status=pending；kind=all 看全部）
app.get('/api/home/picks/requests', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const kind = String(req.query.kind || 'all');
    const status = String(req.query.status || 'pending');
    let list = readHomePickReqs().sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));
    if (kind !== 'all') list = list.filter(x => x.kind === kind);
    if (status !== 'all') list = list.filter(x => x.status === status);
    res.json({ success: true, list: list });
});
// 管理员：待审批数量（角标用）
app.get('/api/home/picks/requests/count', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const pending = readHomePickReqs().filter(x => x.status === 'pending').length;
    res.json({ success: true, pending: pending });
});
// 管理员：审批。**通过时自动写入 home_picks.json**（这才是「审批申请」的落点）
app.post('/api/home/picks/requests/:id/:action', (req, res) => {
    const a = getAdmin(req);
    if (!a) return res.status(403).json({ success: false, msg: 'unauthorized' });
    const action = String(req.params.action || '');
    if (action !== 'approve' && action !== 'reject') return res.status(400).json({ success: false, msg: 'action 必须是 approve / reject' });
    const list = readHomePickReqs();
    const rq = list.find(x => x.id === req.params.id);
    if (!rq) return res.status(404).json({ success: false, msg: '申请不存在' });
    if (rq.status !== 'pending') return res.status(400).json({ success: false, msg: '该申请已处理' });
    const reason = (req.body || {}).reason;
    if (!reason || !String(reason).trim()) return res.status(400).json({ success: false, msg: '请填写原因' });
    const approved = (action === 'approve');
    rq.status = approved ? 'approved' : 'rejected';
    rq.decidedBy = a.adminId;
    rq.decidedAt = Date.now();
    rq.reason = String(reason).trim().slice(0, 200);
    writeHomePickReqs(list);

    if (approved) {
        if (rq.kind === 'work') {
            /* ★ wr54：都来评的投稿通过 → 直接进首页「推荐作品」栏（用户拍板），
             *   不再写无人渲染的 picks.work。 */
            const _wp = pickWorkById(String(rq.itemId));
            if (_wp) {
                const _r = _recAddWork(_wp, 'hot', '[首页投稿通过] ' + (_wp.workName || ''));
                console.log('[HOME-PICK-REQ] work 通过 → 推荐作品(hot): ' + (_r.ok ? ('workId=' + _r.workId) : _r.msg));
            } else {
                console.log('[HOME-PICK-REQ] work 通过但帖子已删除: ' + rq.itemId);
            }
        } else {
            // 通过 = 直接上首页（去重 + 追加到该栏目末尾）
            const cfg = readHomePicks();
            if (!cfg[rq.kind].some(x => x.id === String(rq.itemId))) {
                const maxOrder = cfg[rq.kind].reduce(function (m, x) { return Math.max(m, x.order || 0); }, 0);
                cfg[rq.kind].push({ id: String(rq.itemId), order: maxOrder + 10 });
                writeHomePicks(cfg);
            }
        }
    }
    // 站内通知 + 邮件通知作者
    /* ★ wr33k 用户原话：「这个邮件丑不丑，之前的大家都来评上精选不是邮件都很好看嘛？？」
     *   原来这里手写内联样式（<div style="...">），QQ 邮箱渲染出来就是截图那个光秃秃的样子。
     *   正解：复用 renderHomeSubResultEmailHtml —— 它有完整固定 <style>（彩色顶条 + 圆形图标 +
     *   居中按钮 + 灰色提示块 + 页脚），「大家都来评上首页」走的就是这个模板，两边观感一致。
     *   ⚠️ 不要再手写内联 style 拼邮件。 */
    try {
        sendEmailToUser(rq.submitterId,
            '【CodeChat】首页精选申请' + (approved ? '已通过' : '未通过'),
            function (r, s) {
                const kindName = (rq.kind === 'osb') ? '精选开源积木'
                    : (rq.kind === 'recruit') ? '精选协作者招募' : '首页投稿';
                return renderHomeSubResultEmailHtml({
                    name: r.name || '同学',
                    workName: '《' + (rq.title || '（无标题）') + '》',
                    kindName: kindName,
                    approved: approved,
                    reason: rq.reason,
                    adminName: (a.adminName || a.name || '管理员'),
                    siteUrl: s
                });
            }, 'submission'
        ).then(function () { console.log('[HOME-PICK-REQ] 邮件已发', rq.submitterId); }).catch(function (e) { console.log('[MAIL] 精选申请邮件失败:', e.message); });
    } catch (e) {}
    res.json({ success: true, added: approved });
});

// ===== 用户等级显示偏好 =====
const BADGE_SETTINGS_FILE = path.join(DATA_DIR, 'badge_prefs.json');

function loadBadgePrefs() {
    try {
        if (fs.existsSync(BADGE_SETTINGS_FILE)) return JSON.parse(fs.readFileSync(BADGE_SETTINGS_FILE, 'utf-8'));
    } catch(e) {}
    return {};
}

// 获取某用户是否隐藏了等级
app.get('/api/user/badge-hidden/:userId', (req, res) => {
    const prefs = loadBadgePrefs();
    res.json({ hidden: !!prefs[req.params.userId] });
});

// 批量获取多个用户是否隐藏等级
app.post('/api/user/badge-hidden/batch', (req, res) => {
    const { userIds } = req.body || {};
    if (!Array.isArray(userIds)) return res.status(400).json({ error: 'need userIds array' });
    const prefs = loadBadgePrefs();
    const result = {};
    userIds.forEach(function(uid) {
        result[uid] = !!prefs[uid];
    });
    res.json({ hidden: result });
});

// 设置当前用户等级显示偏好
app.post('/api/user/badge-hidden/set', async (req, res) => {
    const { cookie, hidden } = req.body || {};
    if (!cookie) return res.status(400).json({ error: 'need cookie' });
    try {
        const ur = await fetch('https://api.codemao.cn/web/users/details', {
            headers: { 'Cookie': cookie, 'User-Agent': 'Mozilla/5.0' }
        });
        const uj = await ur.json();
        if (!uj || !uj.id) return res.json({ success: false, msg: '未登录' });
        const prefs = loadBadgePrefs();
        if (hidden) {
            prefs[String(uj.id)] = true;
        } else {
            delete prefs[String(uj.id)];
        }
        fs.writeFileSync(BADGE_SETTINGS_FILE, JSON.stringify(prefs, null, 2), 'utf-8');
        res.json({ success: true });
    } catch(e) {
        res.json({ success: false, msg: e.message });
    }
});

// ===== 官网「大家都来评」评价系统（服务器持久化）=====
const REVIEWS_FILE = path.join(DATA_DIR, 'reviews.json');

function readReviews() {
    try { return JSON.parse(fs.readFileSync(REVIEWS_FILE, 'utf-8')); } catch(e) { return []; }
}
function writeReviews(list) {
    // 最多保留500条
    if (list.length > 500) list = list.slice(0, 500);
    fs.writeFileSync(REVIEWS_FILE, JSON.stringify(list, null, 2), 'utf-8');
}

// 获取评价列表
app.get('/api/reviews', (req, res) => {
    const list = readReviews();
    res.json({ success: true, reviews: list, count: list.length });
});

// 发表评价
app.post('/api/reviews', (req, res) => {
    const { uid, nickname, avatar, text, rating, level, levelImage } = req.body || {};
    if (!uid || !text || !String(text).trim()) return res.status(400).json({ success: false, msg: '缺少用户或评价内容' });
    // ★ 2026-09-14 安全：发评价必须本人身份
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
    if (!rateLimit('review_' + uid, 20, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '提交太频繁' });
    const cleanText = String(text).trim().slice(0, 500);
    if (!cleanText) return res.status(400).json({ success: false, msg: '评价内容为空' });
    // 敏感词打码
    const mod = checkModeration(cleanText, '插件评价');
    const modText = mod.masked;
    const now = new Date();
    const pad2 = n => String(n).padStart(2, '0');
    const review = {
        id: Date.now().toString(36) + '_' + Math.random().toString(36).substr(2, 6),
        uid: String(uid),
        nickname: String(nickname || 'CodeChat 用户').replace(/[<>"'`]/g, '').slice(0, 30) || 'CodeChat 用户',
        avatar: safeImgUrl(avatar),
        text: modText,
        rating: (typeof rating === 'number') ? Math.max(0, Math.min(5, rating)) : 0,
        level: (typeof level === 'number' && level >= 0) ? level : 0,
        levelImage: safeImgUrl(levelImage),
        time: now.getFullYear() + '-' + pad2(now.getMonth()+1) + '-' + pad2(now.getDate()) + ' ' + pad2(now.getHours()) + ':' + pad2(now.getMinutes()),
        createdAt: now.getTime()
    };
    const list = readReviews();
    list.unshift(review);
    writeReviews(list);
    console.log(`[REVIEW] ⭐ 新评价: ${review.nickname} (${review.rating}星)`);
    res.json({ success: true, review: review, count: list.length });
});

// 删除评价
app.delete('/api/reviews/:id', (req, res) => {
    const { uid } = req.body || {};
    const list = readReviews();
    const found = list.find(r => r.id === req.params.id);
    if (!found) return res.status(404).json({ success: false, msg: '评价不存在' });
    // 只有本人可删（或管理员）。注意：uid 为空时必须拒绝，否则匿名用户可删任意评价
    if (!uid || (!_ccUidEq(uid, found.uid) && !verifyAdmin(req))) {
        return res.status(403).json({ success: false, msg: '只能删除自己的评价' });
    }
    const newList = list.filter(r => r.id !== req.params.id);
    writeReviews(newList);
    console.log(`[REVIEW] 🗑️ 删除评价 id=${req.params.id}`);
    res.json({ success: true, count: newList.length });
});

// ===== 编程猫作品代理（公开接口，无需 cookie）=====
// 获取某编程猫用户的已发布作品列表
// 机房直连（不缓存，用户刚发布即可看到，避免误报"未发布"）
app.get('/api/codemao/work-list', async (req, res) => {
    const userId = req.query.user_id || req.query.userId;
    /* ★ 2026-11-05：前端/插件现在传的是 ccUid，直接透传给编程猫社区 API 会 422「用户不存在」
       ⇒ 解析成真实编程猫 uid；pickcat-only 没有编程猫 id，返回空列表（不是报错）。 */
    const _bcmWl = _ccBcmForApi(userId);
    if (!_bcmWl) return res.json({ success: true, status: 200, data: { items: [], total: 0 }, note: 'no_codemao_identity' });
    const offset = parseInt(req.query.offset) || 0;
    const limit = Math.min(parseInt(req.query.limit) || 20, 50);
    if (!userId) return res.status(400).json({ success: false, msg: '缺少 user_id' });
    try {
        const controller = new AbortController();
        const tid = setTimeout(() => controller.abort(), 10000);
        const r = await fetch(`https://api.codemao.cn/creation-tools/v1/user/center/work-list?user_id=${encodeURIComponent(_bcmWl)}&offset=${offset}&limit=${limit}`, {
            headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
            signal: controller.signal
        });
        clearTimeout(tid);
        const txt = await r.text();
        let json; try { json = JSON.parse(txt); } catch(e) { json = { raw: txt }; }
        res.json({ success: r.status === 200, status: r.status, data: json });
    } catch(e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

// ===== 作品详情缓存（磁盘持久化，TTL 24h，避免反复拉取编程猫 / 扛接口抖动）=====
const WORK_CACHE_FILE = path.join(DATA_DIR, 'work_cache.json');
let _workCacheMap = {};
function loadWorkCache() {
    try { _workCacheMap = JSON.parse(fs.readFileSync(WORK_CACHE_FILE, 'utf-8')); } catch(e) { _workCacheMap = {}; }
}
function saveWorkCache() {
    try { fs.writeFileSync(WORK_CACHE_FILE, JSON.stringify(_workCacheMap)); } catch(e) {}
}
loadWorkCache();
const WORK_CACHE_TTL = 24 * 3600 * 1000;

// 获取某作品详情（封面/介绍/操作说明/编辑器版本等）—— 带 24h 磁盘缓存
app.get('/api/codemao/work/:id', async (req, res) => {
    const workId = req.params.id;
    // 1) 内存 + 磁盘缓存命中（未过期）
    const cached = _workCacheMap[workId];
    if (cached && (Date.now() - cached.t) < WORK_CACHE_TTL) {
        res.set('Cache-Control', 'public, max-age=3600');
        return res.json({ success: true, status: 200, data: cached.d, cached: true });
    }
    try {
        const controller = new AbortController();
        const tid = setTimeout(() => controller.abort(), 10000);
        const r = await fetch(`https://api.codemao.cn/creation-tools/v1/works/${encodeURIComponent(workId)}`, {
            headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
            signal: controller.signal
        });
        clearTimeout(tid);
        const txt = await r.text();
        let json; try { json = JSON.parse(txt); } catch(e) { json = { raw: txt }; }
        // 仅缓存成功响应（避免缓存 404 / 错误）
        if (r.status === 200) {
            _workCacheMap[workId] = { t: Date.now(), d: json };
            saveWorkCache();
        }
        res.set('Cache-Control', 'public, max-age=3600');
        res.json({ success: r.status === 200, status: r.status, data: json });
    } catch(e) {
        res.status(500).json({ success: false, msg: e.message });
    }
});

// ===== 官网「评作品」系统（服务器持久化）=====
const WORK_REVIEWS_FILE = path.join(DATA_DIR, 'work_reviews.json');

function readWorkReviews() {
    try { return JSON.parse(fs.readFileSync(WORK_REVIEWS_FILE, 'utf-8')); } catch(e) { return []; }
}
function writeWorkReviews(list) {
    if (list.length > 500) list = list.slice(0, 500);
    fs.writeFileSync(WORK_REVIEWS_FILE, JSON.stringify(list, null, 2), 'utf-8');
}

// 获取「评作品」帖子列表（按时间倒序）
app.get('/api/reviews/works', (req, res) => {
    const q = (req.query.q || '').trim().toLowerCase();
    const authorId = (req.query.authorId || '').trim();
    let list = readWorkReviews();
    if (authorId) {
        list = list.filter(function(p) { return _ccUidEq(p.authorId, authorId); });   // ★ CC 层 v2：新旧 uid 都认
    }
    if (q) {
        list = list.filter(function(p) {
            const w = p.work || {};
            const hay = [
                w.work_name || w.name || '',
                p.authorNickname || '',
                (w.user_info && w.user_info.nickname) || ''
            ].join(' ').toLowerCase();
            return hay.indexOf(q) !== -1;
        });
    }
    var _wsrt = String(req.query.sort || '');
    if (_wsrt === 'recommend') {
        /* ★★★ 2026-11-11 个性化推荐 */
        let _ruid = '';
        try { _ruid = String(_reqUid(req) || ''); } catch (eU) {}
        list.sort((a, b) => _recScore(_ruid, 'work', b, (b.viewCount || 0) + (b.likes || 0) * 3 + ((b.comments || []).length) * 2) -
                                    _recScore(_ruid, 'work', a, (a.viewCount || 0) + (a.likes || 0) * 3 + ((a.comments || []).length) * 2));
    } else if (_wsrt === 'hot') {
        /* ★ 2026-11-11 最热：浏览+点赞*3+评论*2 */
        list.sort((a, b) => ((b.viewCount || 0) + (b.likes || 0) * 3 + ((b.comments || []).length) * 2) -
                            ((a.viewCount || 0) + (a.likes || 0) * 3 + ((a.comments || []).length) * 2));
    } else {
        list.sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));
    }
    /* ★ 2026-11-04 用户要求「无论哪里都要显示双重头像」：
       评作品帖存的是发帖那一刻的头像快照，这里统一补齐第二身份头像。 */
    res.json({ success: true, posts: list.map(function (p) { return _ccAttachFaces(Object.assign({}, p), p.authorId); }), count: list.length });
});

// 发表「评作品」帖子
app.post('/api/reviews/works', (req, res) => {
    const { uid, nickname, avatar, workId, work, authorRatings, authorNote, level, levelImage, keywords, category } = req.body || {};
    if (!uid || !workId) return res.status(400).json({ success: false, msg: '缺少用户或作品' });
    /* ★ 2026-10-11 安全加固：原来是 `authorId: String(uid)` 直接入库 —— 可以冒名发帖。
     *   现在 uid 必须等于服务端会话身份（编辑内容仍按上限截断）。
     *   注：昵称/头像仍沿用前端传来的值（是用户自己的展示名，非身份）。 */
    const _wrMe = _strictUid(req, res, uid, 'reviews/works');
    if (!_wrMe) return;
    if (!rateLimit('wr_post_' + _wrMe, 10, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '发帖太频繁，请稍后再试' });

    // 敏感词打码（authorNote 与 keywords 分开处理，避免拼接后按长度分离错位）
    const modNote = checkModeration((authorNote || ''), '评作品帖备注');
    var authorNoteClean = (typeof authorNote === 'string' && authorNote) ? modNote.masked : authorNote;
    if (Array.isArray(keywords)) {
        // keywords 打码在存储段处理（避免给 const 赋值）
    }
    // 校验 authorRatings：6 维，每维 0-10 整数
    const validDims = ['gameplay','novelty','creativity','ui','completion','potential'];
    const cleanRatings = {};
    if (authorRatings && typeof authorRatings === 'object') {
        for (const d of validDims) {
            const v = Number(authorRatings[d]);
            cleanRatings[d] = (Number.isInteger(v) && v >= 0 && v <= 10) ? v : 0;
        }
    }
    const now = new Date();
    const pad2 = n => String(n).padStart(2, '0');
    const post = {
        id: _uniqShortPostId(function (s) { return readWorkReviews().some(function (x) { return String(x.id) === s; }); }),
        category: _postCat('work', category),
        workId: String(workId),
        authorId: String(uid),
        authorNickname: (nickname || 'CodeChat 用户').toString().slice(0, 30),
        authorAvatar: avatar || '',
        work: work || {},
        authorRatings: cleanRatings,
        authorNote: (typeof authorNoteClean === 'string' ? authorNoteClean.trim().slice(0, 500) : ''),
        authorLevel: (typeof level === 'number' && level >= 0) ? level : 0,
        authorLevelImage: (typeof levelImage === 'string' && levelImage) ? levelImage : '',
        keywords: (function(){ var _kw = Array.isArray(keywords) ? keywords.map(String) : []; try { var _m1 = checkModeration(_kw.join(' '), 'kw'); if (_m1.moderated) _kw = _m1.masked.split(' ').filter(Boolean); } catch(e){} return _kw.slice(0, 3); })(),
        likes: 0,
        likedUsers: [],
        comments: [],
        createdAt: now.getTime(),
        time: now.getFullYear() + '-' + pad2(now.getMonth()+1) + '-' + pad2(now.getDate()) + ' ' + pad2(now.getHours()) + ':' + pad2(now.getMinutes())
    };
    const list = readWorkReviews();
    list.unshift(post);
    writeWorkReviews(list);
        // 首页投稿：带「首页投稿」关键词 → 自动进入待审批队列（唯一投稿入口）
        if ((post.keywords || []).indexOf(HOME_PICK_APPLY_KW) !== -1) {
            enqueueHomeSubmission(post);
            /* ★ wr33i：同时进新的统一队列 home_pick_requests.json。
               管理面板「首页精选」现在只有一套审批 UI（osb/recruit/work 三个 tab 共用），
               只写老 home_submissions.json 的话新面板的「首页投稿」tab 会永远是空的。
               老队列保留 —— 用户侧「我的投稿状态」和旧审批入口还读它，不能删。 */
            enqueueHomePickReq('work', post.id, post.authorId, post.authorNickname, post.authorAvatar, post.keywords);
        }
        res.json({ success: true, post: post, count: list.length });
});

// ===== 首页投稿审批（带「首页投稿」关键词的评作品帖自动入队）=====
const HOME_SUBS_FILE = path.join(DATA_DIR, 'home_submissions.json');
function readHomeSubs() {
    try { return JSON.parse(fs.readFileSync(HOME_SUBS_FILE, 'utf-8')); } catch(e) { return []; }
}
function writeHomeSubs(list) {
    try { fs.writeFileSync(HOME_SUBS_FILE, JSON.stringify(list, null, 2), 'utf-8'); } catch(e) {}
}
function enqueueHomeSubmission(post) {
    try {
        const list = readHomeSubs();
        // 同一投稿人同一作品已有 pending 记录 → 不重复入队
        const dup = list.find(x => x.status === 'pending' && _ccUidEq(x.submitterId, post.authorId) && String(x.workId) === String(post.workId));
        if (dup) return false;
        const w = post.work || {};
        const sub = {
            id: 'hs_' + Date.now().toString(36) + Math.random().toString(36).substr(2, 6),
            postId: post.id,
            workId: String(post.workId),
            workName: w.work_name || w.name || '',
            workCover: w.preview || '',
            submitterId: String(post.authorId),
            submitterNickname: post.authorNickname || '',
            ratings: post.authorRatings || {},
            weightedScore: (calcSubmissionScore(post.authorRatings || {}) || { score: 0 }).score,
            gates: (calcSubmissionScore(post.authorRatings || {}) || { gates: null }).gates,
            source: 'review-post',
            status: 'pending',
            decidedBy: null, decidedByNickname: null, decidedAt: null, reason: '',
            createdAt: Date.now()
        };
        list.push(sub);
        writeHomeSubs(list);
        console.log('[HOME-SUB] 新投稿入队:', sub.workName, 'by', sub.submitterNickname);
        return true;
    } catch(e) { console.log('[HOME-SUB] enqueue fail:', e.message); return false; }
}
// ===== 首页投稿评分标准（2026-08-29 改版：独立投稿路由 + 六维自评 + 加权分门槛）=====
// 权重：玩法25% 完成度25% 新颖15% 创意15% UI10% 潜力10%
// 门槛：玩法≥6 完成度≥7 其余≥4 加权总分≥6.0
const SUBMIT_DIMS = ['gameplay', 'novelty', 'creativity', 'ui', 'completion', 'potential'];
const SUBMIT_WEIGHTS = { gameplay: 0.25, completion: 0.25, novelty: 0.15, creativity: 0.15, ui: 0.10, potential: 0.10 };
const SUBMIT_GATES = { gameplay: 6, completion: 7, other: 4, total: 6.0 };
function calcSubmissionScore(ratings) {
    if (!ratings || typeof ratings !== 'object') return null;
    let score = 0, has = false;
    SUBMIT_DIMS.forEach(function(d) {
        const v = Number(ratings[d]);
        if (Number.isFinite(v) && v > 0) { score += v * SUBMIT_WEIGHTS[d]; has = true; }
    });
    if (!has) return null;
    score = Math.round(score * 10) / 10;
    const othersOk = SUBMIT_DIMS.filter(function(d) { return d !== 'gameplay' && d !== 'completion'; })
        .every(function(d) { return Number(ratings[d] || 0) >= SUBMIT_GATES.other; });
    const gates = {
        gameplay: Number(ratings.gameplay || 0) >= SUBMIT_GATES.gameplay,
        completion: Number(ratings.completion || 0) >= SUBMIT_GATES.completion,
        others: othersOk,
        total: score >= SUBMIT_GATES.total
    };
    gates.pass = gates.gameplay && gates.completion && gates.others && gates.total;
    return { score: score, gates: gates };
}

// 独立投稿接口已废弃（2026-08-29）：投稿唯一入口是「大家都来评」发帖 + #首页投稿 关键词，
// /submit 页面仅作评分标准说明，不可再走表单投稿。

// 审批列表（管理员）
app.get('/api/admin/home-submissions/list', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const status = req.query.status || 'pending';
    let list = readHomeSubs().sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));
    if (status !== 'all') list = list.filter(x => x.status === status);
    res.json({ success: true, list });
});
// 待审批数量（角标）
app.get('/api/admin/home-submissions/count', (req, res) => {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    const pending = readHomeSubs().filter(x => x.status === 'pending').length;
    res.json({ success: true, pending });
});
// 审批（同意/拒绝）：自动留言到原帖 + 通知投稿人
function reviewHomeSubmission(req, res, action) {
    const a = getAdmin(req);
    if (!a) return res.status(403).json({ error: 'unauthorized' });
    const { reason } = req.body || {};
    if (!reason || !String(reason).trim()) return res.status(400).json({ success: false, msg: '请填写原因' });
    // 获取当前管理员的编程猫真实昵称和头像（background 在用户上线时上报到 readData('users')）
    // ★ 2026-11-04：admin_users 里存的可能是迁移前的编程猫 uid，users.json 已迁成 ccUid
    //   → 严格比较查不到，管理员留言会退化成后台填的昵称。改同人判定。
    const _adminUser = (readData('users') || []).find(function(u) { return _ccUidEq(u.id, a.adminId); }) || {};
    const _realNickname = _adminUser.nickname || a.nickname || '管理员';
    const _realAvatar = _adminUser.avatar || '';
    const list = readHomeSubs();
    const sub = list.find(x => x.id === req.params.id);
    if (!sub) return res.status(404).json({ success: false, msg: '投稿不存在' });
    if (sub.status !== 'pending') return res.status(400).json({ success: false, msg: '该投稿已处理' });
    const approved = (action === 'approve');
    sub.status = approved ? 'approved' : 'rejected';
    sub.decidedBy = a.adminId;
    sub.decidedByNickname = _realNickname;
    sub.decidedAt = Date.now();
    sub.reason = String(reason).trim().slice(0, 200);
    writeHomeSubs(list);

    // 1) 以管理员身份在评作品帖下自动留言（昵称/头像用编程猫真实信息）
    try {
        const wrList = readWorkReviews();
        const p = wrList.find(x => x.id === sub.postId);
        if (p) {
            const now = new Date();
            const pad2 = n => String(n).padStart(2, '0');
            const comment = {
                id: 'wc_' + Date.now().toString(36) + Math.random().toString(36).substr(2, 6),
                uid: a.adminId,
                nickname: _realNickname.toString().slice(0, 30),
                avatar: _realAvatar,
                text: '[自动回复]你的投稿' + (approved ? '已通过' : '未通过') + '，原因：' + sub.reason,
                ratings: {}, level: 0, levelImage: '',
                time: now.getFullYear() + '-' + pad2(now.getMonth()+1) + '-' + pad2(now.getDate()) + ' ' + pad2(now.getHours()) + ':' + pad2(now.getMinutes()),
                createdAt: now.getTime()
            };
            p.comments = Array.isArray(p.comments) ? p.comments : [];
            p.comments.unshift(comment);
            writeWorkReviews(wrList);
            console.log('[HOME-SUB] 自动留言已写入', sub.postId, approved ? 'approved' : 'rejected', 'as', _realNickname);
        }
    } catch(e) { console.log('[HOME-SUB] auto-comment fail:', e.message); }

    // 2) 邮件 + 站内通知 + WS 广播（用编程猫真实昵称）
    const base = _siteBase();
    try {
        sendEmailToUser(sub.submitterId,
            '【CodeChat】首页投稿' + (approved ? '已通过' : '未通过'),
            function(r, s) {
                return renderHomeSubResultEmailHtml({ name: r.name, workName: sub.workName, approved: approved, reason: sub.reason, adminName: _realNickname, siteUrl: s });
            }, 'submission'
        ).then(function(){ console.log('[MAIL] 投稿结果邮件已发送', sub.submitterId); }).catch(function(e){ console.log('[MAIL] 投稿结果邮件失败:', e.message); });
    } catch(e) { console.log('[MAIL] 投稿邮件异常:', e.message); }
    try {
        addNotification({
            toUserId: sub.submitterId,
            type: approved ? 'home_sub_approved' : 'home_sub_rejected',
            subId: sub.id,
            postId: sub.postId,
            title: (approved ? '首页投稿已通过' : '首页投稿未通过') + '：《' + (sub.workName || '作品') + '》',
            body: '原因：' + sub.reason,
            postLink: base + '/work-review/' + sub.postId,
            createdAt: Date.now()
        });
        console.log('[HOME-SUB] 站内通知已写入', sub.submitterId, approved ? 'approved' : 'rejected');
    } catch(e) { console.log('[HOME-SUB] notify fail:', e.message); }
    try {
        _broadcast(JSON.stringify({ type: 'home_submission_reviewed', toUserId: sub.submitterId, approved: approved, workName: sub.workName, reason: sub.reason }));
    } catch(e) {}

    res.json({ success: true, submission: sub, workId: sub.workId });
}
// GET /api/codemao/home-submissions/my —— 用户视角：查询「我」的首页投稿及审核状态
// 用于官网「我的投稿」页：用户能看到自己投了哪些作品、状态（审核中/已上架/未通过）
app.get('/api/codemao/home-submissions/my', (req, res) => {
    const { submitterId, status } = req.query || {};
    if (!submitterId) return res.status(400).json({ success: false, msg: '缺少 submitterId' });
    // ★ 2026-09-14 安全：只能看自己的首页投稿
    if (!_reqSelf(req, submitterId)) return res.status(403).json({ success: false, msg: '无权查看' });
    if (status && ['all', 'pending', 'approved', 'rejected'].indexOf(status) === -1) status = 'all';
    try {
        const list = readHomeSubs().filter(x => _ccUidEq(x.submitterId, submitterId));
        const filtered = (status === 'all') ? list : list.filter(x => x.status === status);
        const sorted = filtered.slice().sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));
        const mapped = sorted.map(function(x) {
            return {
                id: x.id,
                workId: x.workId,
                workName: x.workName || '作品',
                workCover: x.workCover || '',
                status: x.status || 'pending',
                submittedAt: x.createdAt || 0,
                decidedAt: x.decidedAt || 0,
                decidedByNickname: x.decidedByNickname || '',
                reason: x.reason || ''
            };
        });
        res.json({
            success: true,
            submissions: mapped,
            total: mapped.length,
            counts: {
                all: list.length,
                pending: list.filter(x => x.status === 'pending').length,
                approved: list.filter(x => x.status === 'approved').length,
                rejected: list.filter(x => x.status === 'rejected').length
            }
        });
    } catch (e) { res.status(500).json({ success: false, msg: e.message }); }
});

app.post('/api/admin/home-submissions/approve/:id', (req, res) => reviewHomeSubmission(req, res, 'approve'));
app.post('/api/admin/home-submissions/reject/:id', (req, res) => reviewHomeSubmission(req, res, 'reject'));

// ===== 站内浏览计数（2026-10-06）=====
// 需求：用户看一次帖子就记一次；**不需要鉴权**；限速 —— 同一访客 10 秒内多次请求只记一次。
// 设计：
//   p.viewCount  = 累计浏览次数（整数）
//   p.viewLast   = { [访客指纹]: 最后浏览时间戳 }，用完即删（防文件无限膨胀）
// 访客指纹：登录 uid（若前端带了）或 IP+UA 哈希，不落任何个人信息。
function _viewFingerprint(req) {
    try {
        const uid = String((req.body && req.body.uid) || req.query.uid || '').trim();
        if (uid && /^\d{4,20}$/.test(uid)) return 'u' + uid;
    } catch (e) {}
    const ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').toString().split(',')[0].trim();
    const ua = (req.headers['user-agent'] || '').slice(0, 120);
    let h = 5381;
    const s = ip + '|' + ua;
    for (let i = 0; i < s.length; i++) h = ((h * 33) ^ s.charCodeAt(i)) >>> 0;
    return 'a' + h.toString(36);
}

// ===== 收藏（2026-10-06 补齐）=====
// ★ 之前前端调了 /fav 但服务端**没实现** ⇒ 个人主页「我的收藏」永远 404。
// 说明：favUsers 是 uid 数组，favs 是其长度（与 likes/likedUsers 同构）。
app.post('/api/reviews/works/:id/fav', (req, res) => {
    const { uid } = req.body || {};
    if (!uid) return res.status(400).json({ success: false, msg: '请先登录' });
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    p.favUsers = Array.isArray(p.favUsers) ? p.favUsers : [];
    const idx = p.favUsers.findIndex(u => _ccUidEq(u, uid));   // ★ CC 层 v2
    let favorited;
    if (idx >= 0) { p.favUsers.splice(idx, 1); favorited = false; }
    else { p.favUsers.push(String(uid)); favorited = true; }
    p.favs = p.favUsers.length;
    writeWorkReviews(list);
    res.json({ success: true, favs: p.favs, favorited: favorited });
});

// 我收藏的帖子（个人主页「收藏帖子」栏）
app.get('/api/reviews/works/fav/mine', (req, res) => {
    const uid = String(req.query.uid || '').trim();
    if (!uid) return res.status(400).json({ success: false, msg: '请先登录' });
    const list = readWorkReviews();
    const posts = list.filter(p => Array.isArray(p.favUsers) && p.favUsers.some(u => String(u) === uid));
    posts.sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));
    res.json({ success: true, posts: posts, count: posts.length });
});

app.post('/api/reviews/works/:id/view', (req, res) => {
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    try { _affTrack(String(_reqUid(req) || ''), 'work', p.category, 1); } catch (eA) {}
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    const fp = _viewFingerprint(req);
    const now = Date.now();
    p.viewCount = Math.max(0, Number(p.viewCount) || 0);
    /* ★ 2026-10-07 用户要求：看过了就 +1，同一人再打开**后端直接拦截**（不再重复计数）
     *   记录存在 p.viewUids（永久），只封顶 5000 个 uid 防无限增长 */
    p.viewUids = Array.isArray(p.viewUids) ? p.viewUids : [];
    const key = String(fp);
    if (p.viewUids.indexOf(key) >= 0) {
        return res.json({ success: true, views: p.viewCount, counted: false, seen: true });
    }
    p.viewCount += 1;
    p.viewUids.push(key);
    if (p.viewUids.length > 5000) p.viewUids = p.viewUids.slice(p.viewUids.length - 5000);
    // 兼容旧字段：保留最近 60 秒的窗口记录
    p.viewLast = (p.viewLast && typeof p.viewLast === 'object') ? p.viewLast : {};
    p.viewLast[fp] = now;
    writeWorkReviews(list);
    res.json({ success: true, views: p.viewCount, counted: true });
});

// 点赞 / 取消点赞
app.post('/api/reviews/works/:id/like', (req, res) => {
    const { uid } = req.body || {};
    if (!uid) return res.status(400).json({ success: false, msg: '请先登录' });
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    try { _affTrack(String(uid || ''), 'work', p.category, 3); } catch (eA) {}
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    p.likedUsers = Array.isArray(p.likedUsers) ? p.likedUsers : [];
    const idx = p.likedUsers.findIndex(u => _ccUidEq(u, uid));   // ★ CC 层 v2
    let liked;
    if (idx >= 0) { p.likedUsers.splice(idx, 1); liked = false; }
    else { p.likedUsers.push(String(uid)); liked = true; }
    p.likes = p.likedUsers.length;
    writeWorkReviews(list);
    // ★ 2026-10-06：点赞也通知楼主（以前只来评的全部互动都不通知）
    if (liked && !_ccUidEq(p.authorId, uid)) {
        try {
            addNotification({
                toUserId: p.authorId, type: 'review_like', title: '你的作品点评被点赞了',
                body: (nicknameOf(uid) || '有人') + ' 点赞了你在《' + ((p.work && (p.work.name || p.work.work_name)) || '作品') + '》的点评',
                link: '/work-review/' + p.id, postLink: '/work-review/' + p.id,
                postTitle: (p.work && (p.work.name || p.work.work_name)) || '作品',
                fromUid: String(uid), fromNickname: nicknameOf(uid) || ''
            });
        } catch (e) {}
    }
    res.json({ success: true, likes: p.likes, liked: liked });
});

// 评论（可附带六维评分）
app.post('/api/reviews/works/:id/comment', (req, res) => {
    const { uid, nickname, avatar, text, ratings, level, levelImage, parentId, replyToUid, replyToNickname, image } = req.body || {};
    const hasText = text && String(text).trim();
    const hasImage = image && typeof image === 'string' && /^https?:\/\//.test(image);
    if (!uid || (!hasText && !hasImage)) return res.status(400).json({ success: false, msg: '缺少用户或评论内容' });
    // ★ 2026-09-14 安全：评论必须带本人身份（cookie === uid）
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境评论' });
    if (!rateLimit('wr_cmt_' + uid, 30, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '评论太频繁，请稍后再试' });
    const cleanText = hasText ? String(text).trim().slice(0, 500) : '';
    if (!cleanText) return res.status(400).json({ success: false, msg: '评论内容为空' });

    // 敏感词打码（评作品评论）
    const mod = checkModeration(cleanText, '评作品评论');
    const modText = mod.masked;

    // 校验评论评分
    const validDims = ['gameplay','novelty','creativity','ui','completion','potential'];
    const cleanRatings = {};
    if (ratings && typeof ratings === 'object') {
        for (const d of validDims) {
            const v = Number(ratings[d]);
            cleanRatings[d] = (Number.isInteger(v) && v >= 0 && v <= 10) ? v : 0;
        }
    }
    const list = readWorkReviews();
    try { { const _cp = list.find(x => x.id === req.params.id); if (_cp) _affTrack(String(uid || ''), 'work', _cp.category, 2); } } catch (eA) {}
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    const now = new Date();
    const pad2 = n => String(n).padStart(2, '0');
    const comment = {
        id: 'wc_' + Date.now().toString(36) + Math.random().toString(36).substr(2, 6),
        uid: String(uid),
        nickname: String(nickname || 'CodeChat 用户').replace(/[<>"'`]/g, '').slice(0, 30) || 'CodeChat 用户',
        avatar: safeImgUrl(avatar),
        text: modText,
        ratings: cleanRatings,
        level: (typeof level === 'number' && level >= 0) ? level : 0,
        levelImage: safeImgUrl(levelImage),
        time: now.getFullYear() + '-' + pad2(now.getMonth()+1) + '-' + pad2(now.getDate()) + ' ' + pad2(now.getHours()) + ':' + pad2(now.getMinutes()),
        createdAt: now.getTime(),
        parentId: parentId ? String(parentId).slice(0, 100) : '',
        /* ★ wr22：同时写 `replyTo`（前端建树读这个）。
         * 之前只存 parentId、前端只读 replyTo ⇒ 字段名不匹配 ⇒ 回复全部平铺。 */
        replyTo: parentId ? String(parentId).slice(0, 100) : '',
        replyToUid: replyToUid ? String(replyToUid).slice(0, 50) : '',
        replyToNickname: replyToNickname ? String(replyToNickname).replace(/[<>"'`]/g, '').slice(0, 30) : '',
        image: hasImage ? safeImgUrl(image).slice(0, 500) : ''
    };
    p.comments = Array.isArray(p.comments) ? p.comments : [];
    p.comments.unshift(comment);
    writeWorkReviews(list);
    // ★ 2026-10-06：评论通知楼主 / 被回复者
    try {
        var _wt = (replyToUid && !_ccUidEq(replyToUid, uid)) ? String(replyToUid) : (!_ccUidEq(p.authorId, uid) ? String(p.authorId) : '');
        if (_wt) addNotification({
            toUserId: _wt, type: 'review_comment',
            title: replyToUid ? '你的点评收到回复' : '你的作品点评收到新评论',
            body: comment.nickname + ' 在《' + ((p.work && (p.work.name || p.work.work_name)) || '作品') + '》' + (replyToUid ? '回复了你：' : '评论道：') + cleanText.slice(0, 60),
            link: '/work-review/' + p.id, postLink: '/work-review/' + p.id,
            postTitle: (p.work && (p.work.name || p.work.work_name)) || '作品',
            fromUid: String(uid), fromNickname: comment.nickname, replyText: cleanText.slice(0, 80)
        });
    } catch (e) {}
    console.log(`[WORK-REVIEW] 新评论: ${comment.nickname}`);
    res.json({ success: true, comment: comment, count: p.comments.length });
});

// 删除帖子（本人或管理员）
app.delete('/api/reviews/works/:id', (req, res) => {
    const { uid } = req.body || {};
    if (!uid) return res.status(401).json({ success: false, msg: '请先登录' });
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    if (!_ccUidEq(uid, p.authorId) && !verifyAdmin(req)) {
        return res.status(403).json({ success: false, msg: '只能删除自己的帖子' });
    }
    const newList = list.filter(x => x.id !== req.params.id);
    writeWorkReviews(newList);
    console.log(`[WORK-REVIEW] 删除帖子 id=${req.params.id}`);
    res.json({ success: true, count: newList.length });
});

// 删除评论（评论作者或管理员）
app.delete('/api/reviews/works/:id/comment/:cid', (req, res) => {
    const { uid } = req.body || {};
    if (!uid) return res.status(401).json({ success: false, msg: '请先登录' });
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    const c = (p.comments || []).find(x => x.id === req.params.cid);
    if (!c) return res.status(404).json({ success: false, msg: '评论不存在' });
    if (!_ccUidEq(uid, c.uid) && !verifyAdmin(req)) {
        return res.status(403).json({ success: false, msg: '只能删除自己的评论' });
    }
    p.comments = (p.comments || []).filter(x => x.id !== req.params.cid);
    writeWorkReviews(list);
    res.json({ success: true, count: p.comments.length });
});

// ===== 六维评分聚合（评作品 / 评插件共用）=====
const RATING_DIMS = ['gameplay','novelty','creativity','ui','completion','potential'];
const RATING_DIM_LABELS = { gameplay: '玩法', novelty: '新颖', creativity: '创意', ui: 'UI', completion: '完成度', potential: '潜力' };
// 校验评分：work 6 维（每项 1-10 整数）；plugin 单维 total（1-10 整数）
function cleanRatingsInput(ratings, isPlugin) {
    if (!ratings || typeof ratings !== 'object') return null;
    const out = {};
    if (isPlugin) {
        const v = Number(ratings.total);
        if (!Number.isInteger(v) || v < 1 || v > 10) return null;
        out.total = v;
        return out;
    }
    for (const d of RATING_DIMS) {
        const v = Number(ratings[d]);
        if (!Number.isInteger(v) || v < 1 || v > 10) return null;
        out[d] = v;
    }
    return out;
}
// 计算聚合：work 6 维各维平均+总平均；plugin 单维 total 平均
function computeRatingsAggregate(ratingMap, isPlugin) {
    const entries = Object.values(ratingMap || {}).filter(x => x && typeof x === 'object');
    const count = entries.length;
    if (isPlugin) {
        let s = 0, n = 0;
        entries.forEach(r => { const t = Number(r.total); if (Number.isInteger(t) && t >= 1 && t <= 10) { s += t; n++; } });
        return { count: n, total: n > 0 ? Math.round((s / n) * 10) / 10 : 0, averages: { total: n > 0 ? Math.round((s / n) * 10) / 10 : 0 }, hasOverall: n >= 5 };
    }
    const wEntries = entries.filter(x => Number(x.gameplay) > 0);
    const wCount = wEntries.length;
    const sums = {}; RATING_DIMS.forEach(d => sums[d] = 0);
    let totalSum = 0;
    wEntries.forEach(r => { RATING_DIMS.forEach(d => { const v = Number(r[d]) || 0; sums[d] += v; totalSum += v; }); });
    const averages = {};
    if (wCount > 0) RATING_DIMS.forEach(d => averages[d] = Math.round((sums[d] / wCount) * 10) / 10);
    return {
        count: wCount,
        averages,
        total: wCount > 0 ? Math.round((totalSum / (wCount * 6)) * 10) / 10 : 0,
        hasOverall: wCount >= 5
    };
}

// ===== 评作品评分（独立于评论，每用户一条可覆盖）=====
app.get('/api/reviews/works/:id/ratings', (req, res) => {
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    const agg = computeRatingsAggregate(p.ratings);
    const myUid = String(req.query.uid || '');
    const my = (myUid && p.ratings && p.ratings[myUid]) || null;
    res.json(Object.assign({ success: true }, agg, { my: my }));
});
app.post('/api/reviews/works/:id/ratings', (req, res) => {
    const { uid, ratings } = req.body || {};
    if (!uid) return res.status(401).json({ success: false, msg: '请先登录' });
    // ★ 2026-10-11：评分原来是「uid 随便填」⇒ 可以覆盖任何人的评分。现在必须本人。
    if (!_strictUid(req, res, uid, 'reviews/works/ratings')) return;
    if (!rateLimit('wr_rate_' + uid, 30, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '评分太频繁，请稍后再试' });
    const clean = cleanRatingsInput(ratings);
    if (!clean) return res.status(400).json({ success: false, msg: '评分无效：每项需 1-10 分' });
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    p.ratings = p.ratings || {};
    p.ratings[String(uid)] = Object.assign({}, clean, { time: Date.now() });
    writeWorkReviews(list);
    console.log(`[WORK-RATE] ${uid} 对 ${req.params.id} 评分 ${JSON.stringify(clean)}`);
    res.json({ success: true, saved: clean });
});
app.delete('/api/reviews/works/:id/ratings', (req, res) => {
    const { uid } = req.body || {};
    if (!uid) return res.status(401).json({ success: false, msg: '请先登录' });
    // ★ 2026-10-11：删评分同样必须本人
    if (!_strictUid(req, res, uid, 'reviews/works/ratings-del')) return;
    const list = readWorkReviews();
    const p = list.find(x => x.id === req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    if (p.ratings) delete p.ratings[String(uid)];
    writeWorkReviews(list);
    res.json({ success: true });
});

// ===== 评插件评分（对 CodeChat 插件整体的评分，独立存储）=====
const PLUGIN_RATINGS_FILE = path.join(DATA_DIR, 'plugin_ratings.json');
// 兼容旧格式：早期 plugin_ratings.json 是数组 [ {uid, ratings:{total}, time} ]，当前用对象 Map { uid: {total,time} }。
// 若读到数组，自动归一化为 Map，避免写时对数组设置非下标 expando 属性被 JSON.stringify 丢弃（评分"看似提交实则未落盘"）。
function readPluginRatings() {
    try {
        const raw = JSON.parse(fs.readFileSync(PLUGIN_RATINGS_FILE, 'utf-8'));
        if (Array.isArray(raw)) {
            const m = {};
            raw.forEach(el => {
                if (el && el.uid) m[String(el.uid)] = { total: Number((el.ratings && el.ratings.total) || 0), time: el.time || Date.now() };
            });
            return m;
        }
        return raw || {};
    } catch(e) { return {}; }
}
// 写时始终写对象 Map 格式（m[uid] = { total, time }），并顺带把旧数组数据一次性落底为新格式
function writePluginRatings(m) { try { fs.writeFileSync(PLUGIN_RATINGS_FILE, JSON.stringify(m, null, 2), 'utf-8'); } catch(e) {} }

app.get('/api/reviews/plugin/ratings', (req, res) => {
    const agg = computeRatingsAggregate(readPluginRatings(), true);
    const myUid = String(req.query.uid || '');
    const m = readPluginRatings();
    const my = (myUid && m[myUid]) || null;
    res.json(Object.assign({ success: true }, agg, { my: my }));
});
app.post('/api/reviews/plugin/ratings', (req, res) => {
    const { uid, ratings } = req.body || {};
    if (!uid) return res.status(401).json({ success: false, msg: '请先登录' });
    // ★ 2026-10-11：插件评分同样只认本人（原来可以覆盖任何人的评分）
    if (!_strictUid(req, res, uid, 'reviews/plugin/ratings')) return;
    if (!rateLimit('plugin_rate_' + uid, 30, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '评分太频繁，请稍后再试' });
    const clean = cleanRatingsInput(ratings, true);
    if (!clean) return res.status(400).json({ success: false, msg: '评分无效：每项需 1-10 分' });
    const m = readPluginRatings();
    m[String(uid)] = Object.assign({}, clean, { time: Date.now() });
    writePluginRatings(m);
    console.log(`[PLUGIN-RATE] ${uid} 评插件 ${JSON.stringify(clean)}`);
    res.json({ success: true, saved: clean });
});
app.delete('/api/reviews/plugin/ratings', (req, res) => {
    const { uid } = req.body || {};
    if (!uid) return res.status(401).json({ success: false, msg: '请先登录' });
    // ★ 2026-10-11：删插件评分必须本人
    if (!_strictUid(req, res, uid, 'reviews/plugin/ratings-del')) return;
    const m = readPluginRatings();
    delete m[String(uid)];
    writePluginRatings(m);
    res.json({ success: true });
});

// 获取招募列表
// 容错读取招募帖（旧帖可能无 comments/likedUsers/likes 字段）
function readRecruitPost(id) {
    const fp = path.join(RECRUIT_DIR, id + '.json');
    if (!fs.existsSync(fp)) return null;
    try {
        const p = JSON.parse(fs.readFileSync(fp, 'utf-8'));
        p.comments = Array.isArray(p.comments) ? p.comments : [];
        p.likedUsers = Array.isArray(p.likedUsers) ? p.likedUsers : [];
        p.likes = typeof p.likes === 'number' ? p.likes : p.likedUsers.length;
        return p;
    } catch(e) { return null; }
}
function writeRecruitPost(p) {
    const fp = path.join(RECRUIT_DIR, p.id + '.json');
    fs.writeFileSync(fp, JSON.stringify(p, null, 2), 'utf-8');
}
// 按作品 workId 查找招募帖（协作者离开通知需要由 workId 反查作者）
// ★ 2026-09-13：同一 workId 多张帖时取最新创建的那张（旧 direct 帖会让白名单/审批模式被绕过）
function findRecruitPostByWorkId(workId) {
    try {
        var all = _listRecruitPosts().filter(function(x) { return String(x.post.workId) === String(workId); });
        if (!all.length) return null;
        all.sort(function(a, b) { return (b.post.createdAt || 0) - (a.post.createdAt || 0); });
        return all[0].post;
    } catch (e) {}
    return null;
}

app.get('/api/kitten4/recruitment/list', (req, res) => {
    try {
        const q = (req.query.q || '').trim().toLowerCase();
        const files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
        let list = files.map(f => {
            try {
                const p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf-8'));
                const comments = Array.isArray(p.comments) ? p.comments : [];
                const likedUsers = Array.isArray(p.likedUsers) ? p.likedUsers : [];
                const likes = typeof p.likes === 'number' ? p.likes : likedUsers.length;
                // 列表只返回卡片所需字段，剔除评论明细以减小负载
                // 作者昵称/头像：优先用帖子存储值，缺失时从用户库补全
                let aNick = p.authorNickname || '';
                let aAvatar = p.authorAvatar || '';
                if ((!aNick || !aAvatar) && p.authorId) {
                    const ai = enrichUserInfos([p.authorId])[p.authorId];
                    if (ai) { if (!aNick) aNick = ai.nickname || ''; if (!aAvatar) aAvatar = ai.avatar || ''; }
                }
                return _ccAttachFaces({
                    id: p.id, workId: p.workId, workName: p.workName,
                    authorId: p.authorId, authorName: p.authorName,
                    authorNickname: aNick,
                    authorAvatar: aAvatar,
                    description: p.description, targetAudience: p.targetAudience,
                    coverImage: p.coverImage, introImages: p.introImages || [],
                    // ★ 2026-09-13 安全：apply / whitelist 模式不再公开邀请码（否则任何人从公开列表 API 拿到码
                    //   就能在 kitten4 直连 add-collaborator，绕过审批/白名单）；这两种模式改由服务端下发过渡页链接
                    inviteCode: (p.joinMode === 'apply' || p.joinMode === 'whitelist') ? '' : p.inviteCode, createdAt: p.createdAt,
                    // ★ 根治 joinMode:null：legacy 帖子无该字段时统一归一为 'direct'（服务端出口层修复，前端不再用 null 当 apply）
                    joinMode: p.joinMode || 'direct',
                    category: String(p.category || ''),
                    inviteCodeCreatedAt: p.inviteCodeCreatedAt || p.createdAt,
                    commentCount: comments.length, likeCount: likes,
                    // ★ 2026-09-13：出口层兜底——名单必须含作者（作者也是协作者），legacy 帖子也能立即修正显示
                    collaborators: (function() {
                        var _cl = readRecruitCollaborators(p.workId);
                        // ★ 2026-11-04：作者比对按 ccUid 归一（K4 名单里是旧编程猫 uid，p.authorId 已是 ccUid）
                        if (p.authorId && !_cl.some(function(c) { return _ccUidEq(c.id, p.authorId); })) {
                            _cl.unshift({ id: String(p.authorId), nickname: aNick || p.authorName || '', avatar: aAvatar || '' });
                        }
                        // ★ 2026-11-04 修复（用户实拍「协作者怎么都重复了」）：
                        //   K4 平台协作者=编程猫 uid，CodeChat 名单=ccUid → 同一个人两条。出口层归一去重。
                        // ★ 2026-11-05 用户要求「无论哪里都要显示双重头像」：
                        //   每个协作者再补第二身份头像（avatar2），前端画成大+小。
                        return _ccAttachCollabFaces(_ccDedupeCollabs(_cl));
                    })(),
                    recruitedUsers: _ccDedupeIds(p.recruitedUsers || []),
                    removedUsers: _ccDedupeIds(p.removedUsers || []),
                    // 补全已通过用户的昵称和头像（解决 SPA 只显示"用户ID"的问题）
                    recruitedUserInfo: enrichUserInfos(_ccDedupeIds(p.recruitedUsers || []))
                }, p.authorId);
            }
            catch(e) { return null; }
        }).filter(Boolean);
        // 排除非帖子文件（如 _deleted_recruits.json 数组），避免出现 undefined 假帖子
        list = list.filter(function(x) { return x && x.id; });
        // ★ 2026-09-13：同一 workId 只保留最新一张（重复发布的旧帖会让「加入」判定与实际不一致，
        // 例如旧 direct 帖 + 新 whitelist 帖共存 → 非白名单用户点旧卡也能进）
        (function() {
            var _best = {};
            list.forEach(function(p) {
                var k = String(p.workId || '');
                if (!k) return;
                if (!_best[k] || (p.createdAt || 0) > (_best[k].createdAt || 0)) _best[k] = p;
            });
            list = list.filter(function(p) { var k = String(p.workId || ''); return !k || _best[k] === p; });
        })();
        // 按作者过滤（用户主页动态用，别人主页不能显示你的招募帖）
        const authorId = (req.query.authorId || '').trim();
        if (authorId) {
            list = list.filter(function(p) { return _ccUidEq(p.authorId, authorId); });   // ★ CC 层 v2
        }
        if (q) {
            list = list.filter(function(p) {
                const hay = [p.workName || '', p.authorName || ''].join(' ').toLowerCase();
                return hay.indexOf(q) !== -1;
            });
        }
        if (String(req.query.sort || '') === 'recommend') {
            /* ★★★ 2026-11-11 个性化推荐 */
            let _ruid = '';
            try { _ruid = String(_reqUid(req) || ''); } catch (eU) {}
            list.sort((a, b) => _recScore(_ruid, 'recruit', b, (b.likes || 0) * 3 + (b.commentCount || 0) * 2) -
                                _recScore(_ruid, 'recruit', a, (a.likes || 0) * 3 + (a.commentCount || 0) * 2));
        } else {
            list.sort((a, b) => b.createdAt - a.createdAt);
        }
        res.json({ success: true, list });
    } catch(e) {
        res.json({ success: false, list: [], msg: e.message });
    }
});

// ===== 招募帖评论 + 点赞 =====
// 获取评论 + 点赞状态（含 likedUsers 供前端判断当前用户是否已赞）
app.get('/api/kitten4/recruitment/comments/:postId', (req, res) => {
    const p = readRecruitPost(req.params.postId);
    if (!p) return res.json({ success: false, msg: '招募帖不存在', comments: [], likes: 0, likedUsers: [] });
    res.json({ success: true, comments: p.comments, likes: p.likes, likedUsers: p.likedUsers });
});

// 发表评论
app.post('/api/kitten4/recruitment/comment/:postId', (req, res) => {
    const p = readRecruitPost(req.params.postId);
    if (!p) return res.status(404).json({ success: false, msg: '招募帖不存在' });
    const { uid, nickname, avatar, level, levelImage, text, parentId, replyToUid, replyToNickname } = req.body || {};
    const hasText = text && String(text).trim();
    if (!uid || !hasText) return res.status(400).json({ success: false, msg: '缺少用户或评论内容' });
    // ★ 2026-09-14 安全：评论必须带本人身份（cookie codechat_uid === body.uid），否则可以冒名/填别人 uid 发评论
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境评论' });
    if (!rateLimit('rec_cmt_' + uid, 30, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '评论太频繁，请稍后再试' });
    const cleanText = hasText ? String(text).trim().slice(0, 500) : '';
    if (!cleanText) return res.status(400).json({ success: false, msg: '评论内容为空' });

    // 敏感词打码
    const mod = checkModeration(cleanText, '招募帖评论');
    const modText = mod.masked;

    const now = new Date();
    const pad = function(n) { return String(n).padStart(2, '0'); };
    const comment = {
        id: 'c' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
        uid: String(uid),
        // ★ 2026-09-14 XSS：昵称去角括号/引号，头像/等级图必须过图片 URL 白名单
        nickname: String(nickname || '匿名').replace(/[<>"'`]/g, '').slice(0, 30) || '匿名',
        avatar: safeImgUrl(avatar),
        level: (typeof level === 'number') ? level : 0,
        levelImage: safeImgUrl(levelImage),
        text: modText,
        parentId: parentId ? String(parentId).slice(0, 100) : '',
        /* ★ wr22：同时写 `replyTo`（前端建树读这个）。
         * 之前只存 parentId、前端只读 replyTo ⇒ 字段名不匹配 ⇒ 回复全部平铺。 */
        replyTo: parentId ? String(parentId).slice(0, 100) : '',
        replyToUid: replyToUid ? String(replyToUid).slice(0, 50) : '',
        replyToNickname: replyToNickname ? String(replyToNickname).replace(/[<>"'`]/g, '').slice(0, 30) : '',
        createdAt: now.getTime(),
        date: now.getFullYear() + '-' + pad(now.getMonth() + 1) + '-' + pad(now.getDate()) + ' ' + pad(now.getHours()) + ':' + pad(now.getMinutes())
    };
    p.comments.push(comment);
    writeRecruitPost(p);
    // ★ 2026-10-06：评论通知帖主 / 被回复者
    try {
        var _rt = (replyToUid && !_ccUidEq(replyToUid, uid)) ? String(replyToUid) : (!_ccUidEq(p.authorId, uid) ? String(p.authorId) : '');
        if (_rt) addNotification({
            toUserId: _rt, type: 'recruit_comment',
            title: replyToUid ? '你的评论收到回复' : '你的招募帖收到新评论',
            body: comment.nickname + ' 在《' + (p.workName || '作品') + '》' + (replyToUid ? '回复了你：' : '评论道：') + cleanText.slice(0, 60),
            link: '/recruit/' + p.id, postLink: '/recruit/' + p.id, postTitle: p.workName || '作品',
            fromUid: String(uid), fromNickname: comment.nickname, replyText: cleanText.slice(0, 80)
        });
    } catch (e) {}
    console.log(`[REC] 💬 新评论 on ${p.workName}: ${comment.nickname}`);
    res.json({ success: true, comment: comment, commentCount: p.comments.length });
});

// 删除评论（评论者本人 或 帖子作者）
app.delete('/api/kitten4/recruitment/comment/:postId/:commentId', (req, res) => {
    const p = readRecruitPost(req.params.postId);
    if (!p) return res.status(404).json({ success: false, msg: '招募帖不存在' });
    const { uid } = req.body || {};
    const c = p.comments.find(x => x.id === req.params.commentId);
    if (!c) return res.status(404).json({ success: false, msg: '评论不存在' });
    // ★ 2026-09-14 安全：必须带本人身份，且旧代码“不传 uid 就放行”的洞已堵死
    if (!uid || !_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作' });
    if (!_ccUidEq(uid, c.uid) && !_ccUidEq(uid, p.authorId)) {
        return res.status(403).json({ success: false, msg: '只能删除自己的评论或该帖作者的评论' });
    }
    p.comments = p.comments.filter(x => x.id !== req.params.commentId);
    writeRecruitPost(p);
    res.json({ success: true, commentCount: p.comments.length });
});

// 点赞 / 取消点赞（每人一赞可取消）
app.post('/api/kitten4/recruitment/like/:postId', (req, res) => {
    const p = readRecruitPost(req.params.postId);
    if (!p) return res.status(404).json({ success: false, msg: '招募帖不存在' });
    const { uid } = req.body || {};
    try { _affTrack(String(uid || ''), 'recruit', p.category, 3); } catch (eA) {}
    if (!uid) return res.status(400).json({ success: false, msg: '缺少 uid' });
    // ★ 2026-09-14 安全：只能以本人身份点赞（防刷赞/冒名）
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
    const u = String(uid);
    const idx = p.likedUsers.indexOf(u);
    let liked;
    if (!Array.isArray(p.likeHistory)) p.likeHistory = [];
    if (idx >= 0) { p.likedUsers.splice(idx, 1); liked = false; }
    else { p.likedUsers.push(u); liked = true; p.likeHistory.push({ uid: u, at: Date.now() }); }
    p.likes = p.likedUsers.length;
    writeRecruitPost(p);
    // ★ 2026-10-06：点赞通知帖主
    if (liked && !_ccUidEq(p.authorId, u)) {
        try {
            addNotification({
                toUserId: p.authorId, type: 'recruit_like', title: '你的招募帖被点赞了',
                body: nicknameOf(u) + ' 点赞了你的招募帖《' + (p.workName || '作品') + '》',
                link: '/recruit/' + p.id, postLink: '/recruit/' + p.id, postTitle: p.workName || '作品',
                fromUid: String(u), fromNickname: nicknameOf(u)
            });
        } catch (e) {}
    }
    res.json({ success: true, likes: p.likes, liked: liked, likedUsers: p.likedUsers });
});

// 修改招募帖
app.post('/api/kitten4/recruitment/update/:id', async (req, res) => {
    const { cookie, description, targetAudience, coverImage, introImages, authorId: reqAuthorId,
            joinMode, allowedUserIds } = req.body || {};
    const id = req.params.id;
    const fp = path.join(RECRUIT_DIR, id + '.json');

    try {
        if (!fs.existsSync(fp)) return res.json({ success: false, msg: '招募帖不存在' });

        const post = JSON.parse(fs.readFileSync(fp, 'utf-8'));

        // 验证作者身份：优先使用浏览器传入的 authorId（免 cookie）
        if (reqAuthorId) {
            // ★ 2026-09-14 安全：光传 authorId 不算身份，必须 cookie 匹配
            if (!_reqSelf(req, reqAuthorId)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
            /* ★ dev369：归一化比较（ccUid / 旧编程猫 uid 两种形态都算同一人），避免作者本人被判成非作者 */
            if (!_ccUidEq(reqAuthorId, post.authorId)) {
                return res.json({ success: false, msg: '只有作者才能修改' });
            }
        } else if (cookie) {
            try {
                const ur = await fetch('https://api.codemao.cn/web/users/details', {
                    headers: { 'Cookie': cookie, 'User-Agent': 'Mozilla/5.0' }
                });
                const uj = await ur.json();
                if (!uj || !uj.id || !_ccUidEq(uj.id, post.authorId)) {
                    return res.json({ success: false, msg: '只有作者才能修改' });
                }
            } catch(e) {
                return res.json({ success: false, msg: '验证身份失败' });
            }
        } else {
            return res.json({ success: false, msg: '缺少身份信息' });
        }

        if (description !== undefined) post.description = description;
        if (targetAudience !== undefined) post.targetAudience = targetAudience;
        if (coverImage !== undefined && coverImage !== post.coverImage) {
            // 删除旧封面图（避免孤立占用存储）
            var _oldCover = safeImgName(post.coverImage);
            post.coverImage = safeCoverImage(coverImage);
            if (_oldCover) {
                var _oldFp = safeJoin(RECRUIT_IMG_DIR, _oldCover);
                if (_oldFp && fs.existsSync(_oldFp)) { try { fs.unlinkSync(_oldFp); console.log('[REC] 🗑️ 替换封面，删除旧图: ' + _oldCover); } catch (e) {} }
            }
        }
        if (introImages !== undefined) post.introImages = Array.isArray(introImages) ? introImages.map(safeImgName).filter(Boolean) : [];
        if (joinMode !== undefined) post.joinMode = (joinMode === 'apply' || joinMode === 'whitelist') ? joinMode : 'direct';
        if (allowedUserIds !== undefined) post.allowedUserIds = Array.isArray(allowedUserIds) ? allowedUserIds.map(String) : [];
        // 确保 applications 和 allowedUserIds 字段存在（旧帖子可能没有）
        if (!post.applications) post.applications = [];
        if (!post.allowedUserIds) post.allowedUserIds = [];
        if (!post.joinMode) post.joinMode = 'direct';
        post.updatedAt = Date.now();

        fs.writeFileSync(fp, JSON.stringify(post, null, 2), 'utf-8');
        console.log(`[REC] 📋 招募帖已更新: ${post.workName} (${id})`);
        res.json({ success: true, data: post });
    } catch(e) {
        res.json({ success: false, msg: e.message });
    }
});

// 删除招募帖
app.post('/api/kitten4/recruitment/delete/:id', async (req, res) => {
    const { cookie, authorId: reqAuthorId } = req.body || {};
    const id = req.params.id;
    const fp = path.join(RECRUIT_DIR, id + '.json');

    try {
        if (!fs.existsSync(fp)) return res.json({ success: false, msg: '招募帖不存在' });

        const post = JSON.parse(fs.readFileSync(fp, 'utf-8'));

        // 验证作者身份：优先使用浏览器直连模式传入的 authorId（免 cookie）
        // 兼容旧路径：若提供了 cookie 则用 cookie 验证
        if (reqAuthorId) {
            // ★ 2026-09-14 安全：光传 authorId 不算身份，必须 cookie 匹配
            if (!_reqSelf(req, reqAuthorId)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
            if (!_ccUidEq(reqAuthorId, post.authorId)) {
                return res.json({ success: false, msg: '只有作者才能删除' });
            }
        } else if (cookie) {
            try {
                const ur = await fetch('https://api.codemao.cn/web/users/details', {
                    headers: { 'Cookie': cookie, 'User-Agent': 'Mozilla/5.0', 'Referer': 'https://kitten4.codemao.cn/' }
                });
                const uj = await ur.json();
                if (!uj || !uj.id || !_ccUidEq(uj.id, post.authorId)) {
                    return res.json({ success: false, msg: '只有作者才能删除' });
                }
            } catch(e) {
                return res.json({ success: false, msg: '验证身份失败' });
            }
        } else {
            return res.json({ success: false, msg: '缺少身份信息' });
        }

        fs.unlinkSync(fp);
        // 删除关联的图片文件
        // 安全：只删除「安全图片名」对应的文件（防客户端塞 ../../ 让我删任意文件）
        const _coverSafe = safeImgName(post.coverImage);
        const coverFile = _coverSafe ? safeJoin(RECRUIT_IMG_DIR, _coverSafe) : null;
        if (coverFile && fs.existsSync(coverFile)) {
            fs.unlinkSync(coverFile);
            console.log(`[REC] 🗑️ 删除封面图: ${_coverSafe}`);
        }
        if (Array.isArray(post.introImages)) {
            post.introImages.forEach(function(img) {
                const _imgSafe = safeImgName(img);
                const imgPath = _imgSafe ? safeJoin(RECRUIT_IMG_DIR, _imgSafe) : null;
                if (imgPath && fs.existsSync(imgPath)) {
                    fs.unlinkSync(imgPath);
                    console.log(`[REC] 🗑️ 删除介绍图: ${_imgSafe}`);
                }
            });
        }
        console.log(`[REC] 🗑️ 招募帖已删除: ${post.workName} (${id})`);
        // ★ 记录被删除的招募帖（防止删后仍有人误点"加入协作"绕过申请）
        try {
            const drFile = path.join(RECRUIT_DIR, '_deleted_recruits.json');
            let drList = [];
            try { drList = JSON.parse(fs.readFileSync(drFile, 'utf-8')); } catch(e) {}
            drList.push({ workId: post.workId, postId: id, workName: post.workName, deletedAt: Date.now() });
            // 仅保留最近 30 天，防止文件无限膨胀
            const cutoff = Date.now() - 30 * 24 * 60 * 60 * 1000;
            drList = drList.filter(function(x) { return x.deletedAt > cutoff; });
            fs.writeFileSync(drFile, JSON.stringify(drList, null, 2));
            console.log(`[REC] 📝 已记录删除: ${post.workId}`);
        } catch(e) { console.log('[REC] ⚠️ 记录删除失败:', e.message); }
        res.json({ success: true });
    } catch(e) {
        res.json({ success: false, msg: e.message });
    }
});

// 获取协作须知
app.get('/api/kitten4/notice/:projectId', (req, res) => {
    const _pid = safeFile(req.params.projectId);
    const fp = _pid ? safeJoin(K4_DIR, 'notice_' + _pid + '.json') : null;
    if (!fp) return res.json({ content: '' });
    try {
        const data = JSON.parse(fs.readFileSync(fp, 'utf-8'));
        res.json(data);
    } catch(e) {
        res.json({ content: '' });
    }
});

// 设置协作须知
// ★ 2026-10-11 安全加固：原注释写「前端已验证作者身份，后端不重复验证」——
//   这句话本身就是漏洞说明书。现在后端必须自己验：会话 + 身份一致 + 项目归属。
app.post('/api/kitten4/notice/:projectId', (req, res) => {
    const projectId = safeFile(req.params.projectId);
    const { authorId, content } = req.body || {};
    if (!projectId || !authorId) return res.status(400).json({ error: 'missing fields' });
    if (!_k4OwnerGuard(req, res, projectId, authorId, 'k4-notice')) return;
    if (String(content || '').length > 8000) return res.status(413).json({ error: 'content_too_long', msg: '协作须知过长（上限 8000 字）' });

    // 敏感词打码（协作须知）
    const mod = checkModeration(content || '', '协作须知');
    const cleanContent = mod.masked;

    const data = { projectId, authorId, content: cleanContent, updatedAt: Date.now() };
    const fp = safeJoin(K4_DIR, 'notice_' + projectId + '.json');
    if (!fp) return res.status(400).json({ error: 'invalid projectId' });
    fs.writeFileSync(fp, JSON.stringify(data, null, 2), 'utf-8');
    console.log(`[K4] ✏️ 用户 ${authorId} 更新了项目 ${projectId} 的协作须知`);
    // 广播通知所有订阅者，其他人可实时刷新
    k4Broadcast(projectId, { type: 'k4_notice_updated', projectId, content: data.content, updatedBy: authorId, updatedByName: (req.body && req.body.authorName) || '' });
    res.json({ success: true });
});

// 获取项目设置
app.get('/api/kitten4/settings/:projectId', (req, res) => {
    const _pid = safeFile(req.params.projectId);
    const fp = _pid ? safeJoin(K4_DIR, 'settings_' + _pid + '.json') : null;
    if (!fp) return res.json({ projectId: '', allowCollaboratorTodos: false, autoShowNoticeBanner: true, noticeExpanded: false, updatedAt: 0 });
    try {
        const data = JSON.parse(fs.readFileSync(fp, 'utf-8'));
        res.json(data);
    } catch(e) {
        res.json({ projectId: req.params.projectId, allowCollaboratorTodos: false, autoShowNoticeBanner: true, noticeExpanded: false, updatedAt: 0 });
    }
});

// 保存项目设置
// ★ 2026-10-11 安全加固：同 notice —— 任何人都能改任意项目设置的问题已封。
app.post('/api/kitten4/settings/:projectId', (req, res) => {
    const projectId = safeFile(req.params.projectId);
    const { authorId, allowCollaboratorTodos, autoShowNoticeBanner, noticeExpanded } = req.body || {};
    if (!projectId || !authorId) return res.status(400).json({ error: 'missing fields' });
    if (!_k4OwnerGuard(req, res, projectId, authorId, 'k4-settings')) return;
    const data = {
        projectId,
        authorId,
        allowCollaboratorTodos: !!allowCollaboratorTodos,
        autoShowNoticeBanner: autoShowNoticeBanner !== false,
        noticeExpanded: !!noticeExpanded,
        updatedAt: Date.now()
    };
    const fp = safeJoin(K4_DIR, 'settings_' + projectId + '.json');
    if (!fp) return res.status(400).json({ error: 'invalid projectId' });
    fs.writeFileSync(fp, JSON.stringify(data, null, 2), 'utf-8');
    console.log(`[K4] ⚙️ 用户 ${authorId} 更新了项目 ${projectId} 的设置`);
    k4Broadcast(projectId, { type: 'k4_settings_updated', projectId, settings: data, updatedBy: authorId, updatedByName: (req.body && req.body.authorName) || '' });
    res.json({ success: true, settings: data });
});

// 通过服务器代理获取协作者列表（避免extension cookie问题）
app.post('/api/kitten4/collaborators-proxy', async (req, res) => {
    const { cookie, projectId } = req.body || {};
    if (!cookie || !projectId) return res.status(400).json({ error: 'need cookie and projectId' });
    try {
        const r = await fetch(`https://socketcoll.codemao.cn/coll/kitten/collaborator/${projectId}?current_page=1&page_size=100`, {
            method: 'GET',
            headers: {
                'Cookie': cookie,
                'User-Agent': 'Mozilla/5.0',
                'Referer': 'https://kitten4.codemao.cn/',
                'Accept': 'application/json'
            }
        });
        const txt = await r.text();
        let json;
        try { json = JSON.parse(txt); } catch(e) { json = { raw: txt, code: r.status }; }
        console.log(`[K4] 协作者列表代理(${r.status}):`, JSON.stringify(json).substring(0, 300));
        if (json.code === 200 && json.data && json.data.list) {
            var map = {};
            json.data.list.forEach(function(c) { map[c.user_id] = { id: String(c.user_id), nickname: c.nickname || '用户'+c.user_id, avatar: c.avatar || '' }; });
            return res.json({ collaborators: Object.values(map) });
        }
        res.json({ collaborators: [], msg: json.msg || '获取失败' });
    } catch(e) {
        console.error(`[K4] 协作者列表代理异常:`, e.message);
        res.json({ collaborators: [] });
    }
});

// ===== Kitten4 协作私聊 (DM) API =====
// 获取项目协作者列表（从消息记录和私信中提取所有发送者）
app.get('/api/kitten4/collaborators/:projectId', (req, res) => {
    const msgs = k4Read(req.params.projectId, 'messages');
    const map = {};
    // 公共消息中的发送者
    msgs.forEach(m => {
        if (!m.recalled && m.expiresAt > Date.now() && m.senderId && !map[m.senderId]) {
            map[m.senderId] = { id: m.senderId, nickname: m.senderName || '用户' + m.senderId, avatar: m.senderAvatar || '' };
        }
    });
    // 扫描所有DM文件，提取参与者
    try {
        const files = fs.readdirSync(K4_DIR);
        files.forEach(f => {
            // DM文件名格式: dm_USER1_USER2_projectId.json
            const match = f.match(/^dm_(\d+)_(\d+)_(\d+)\.json$/);
            if (!match || match[3] !== req.params.projectId) return;
            const uid1 = match[1], uid2 = match[2];
            try {
                const dms = JSON.parse(fs.readFileSync(path.join(K4_DIR, f), 'utf-8'));
                dms.forEach(m => {
                    if (!m.recalled && m.expiresAt > Date.now()) {
                        [uid1, uid2].forEach(uid => {
                            if (!map[uid]) {
                                const name = (String(m.fromId) === uid ? m.fromName : m.toId === uid ? (m.toName || '用户' + uid) : '用户' + uid);
                                const avatar = String(m.fromId) === uid ? m.fromAvatar : '';
                                map[uid] = { id: uid, nickname: name, avatar: avatar };
                            }
                        });
                    }
                });
            } catch(e) {}
        });
    } catch(e) {}
    // 如果通知中有作者信息，加入
    try {
        const _pidc = safeFile(req.params.projectId);
        const _nfp = _pidc ? safeJoin(K4_DIR, 'notice_' + _pidc + '.json') : null;
        const notice = _nfp ? JSON.parse(fs.readFileSync(_nfp, 'utf-8')) : null;
        if (notice && notice.authorId && !map[notice.authorId]) {
            map[notice.authorId] = { id: notice.authorId, nickname: '作者(点我私聊)', avatar: '' };
        }
    } catch(e) {}
    // 用用户注册数据填充缺失的头像/昵称
    try {
        const users = readData('users');
        const userMap = {};
        users.forEach(u => { userMap[String(u.id)] = u; });
        Object.keys(map).forEach(k => {
            const u = userMap[String(map[k].id)];
            if (u) {
                if (!map[k].avatar && u.avatar) map[k].avatar = u.avatar;
                if ((!map[k].nickname || map[k].nickname.indexOf('用户') === 0 || map[k].nickname === '?' || map[k].nickname === '作者(点我私聊)') && u.nickname) map[k].nickname = u.nickname;
            }
        });
    } catch(e) {}
    res.json({ collaborators: Object.values(map) });
});

// 获取某个用户的未读私信数
app.get('/api/kitten4/dm/unread/:projectId/:userId', (req, res) => {
    const projectId = req.params.projectId, userId = req.params.userId;
    const result = {}; // otherUserId -> count
    try {
        const files = fs.readdirSync(K4_DIR);
        files.forEach(f => {
            const match = f.match(/^dm_(\d+)_(\d+)_(\d+)\.json$/);
            if (!match || match[3] !== projectId) return;
            const uid1 = match[1], uid2 = match[2];
            // 只关注包含当前用户的对话
            if (uid1 !== userId && uid2 !== userId) return;
            const otherId = uid1 === userId ? uid2 : uid1;
            try {
                const dms = JSON.parse(fs.readFileSync(path.join(K4_DIR, f), 'utf-8'));
                const now = Date.now();
                // 找最近一条非自己发的、未撤回、未过期的消息
                let unread = 0;
                dms.forEach(m => {
                    if (!m.recalled && m.expiresAt > now && String(m.fromId) !== userId) {
                        unread++;
                    }
                });
                if (unread > 0) result[otherId] = unread;
            } catch(e) {}
        });
    } catch(e) {}
    res.json({ unread: result });
});

// 发送私信
app.post('/api/kitten4/dm/:projectId', (req, res) => {
    const _db = req.body || {};
    let { projectId, fromId, fromName, fromAvatar, toId, text, image } = _db;
    /* ★★★ dev325 修「私聊送开源积木显示失败」：与协作消息同一个漏洞 ——
       旧校验不认 block ⇒ 纯积木私信一律 400 missing fields；
       而且下面的 msg 对象根本没写 block 字段（就算放行也丢积木）。
       现在：先清洗出 _blkD，校验放行，并真正入库。 */
    const _blkD = blockSanitize.cleanBlock(_db.block);
    if (!projectId || !fromId || !toId || (!text && !image && !_blkD)) return res.status(400).json({ error: 'missing fields' });
    /* ★ 2026-10-11 安全加固：私聊同样只认服务端会话身份 —— 否则可以冒充任何人给任何人发私聊。 */
    const _dmMe = _strictUid(req, res, fromId, 'k4-dm', true);
    if (!_dmMe) return;
    fromId = _dmMe;
    if (!rateLimit('k4dm_' + _dmMe, 40, 60 * 1000)) return res.status(429).json({ error: 'too_fast', msg: '发送太快，请稍后再试' });
    if (typeof text === 'string' && text.length > 2000) text = text.slice(0, 2000);   /* ★ dev331：消息上限 2000 字（K4 DM，与客户端同步放宽） */
    const _punGateDm = _activePunishment(fromId);
    if (_punGateDm) return res.status(403).json({ error: 'muted', ptype: _punGateDm.type, until: _punGateDm.until, reason: _punGateDm.reason });

    // 敏感词打码
    const t = text || '';
    const mod = checkModeration(t, 'kitten4私聊DM');
    const cleanText = mod.masked;

    // conversation key: 两个用户ID排序后拼接
    const ids = [fromId, toId].sort();
    const convKey = ids.join('_');
    const now = Date.now();
    const msg = {
        id: now + '_' + Math.random().toString(36).substr(2, 6),
        projectId, convKey, fromId, fromName: fromName || '未知', fromAvatar: fromAvatar || '', toId,
        text: cleanText, origText: t, image: image || '',
        block: _blkD,   /* ★ dev325：积木私信真正入库（原实现完全丢弃 block） */
        time: now, expiresAt: now + 24 * 60 * 60 * 1000, recalled: false
    };
    let dms = k4Read(projectId, 'dm_' + convKey);
    dms.push(msg);
    if (dms.length > 500) {
        const removed = dms.splice(0, dms.length - 500);
        removed.forEach(m => { if (m.image) deleteChatImage(m.image); });
    }
    k4Write(projectId, 'dm_' + convKey, dms);
    console.log(`[K4] 💌 ${fromName} 发送了私信给 ${toId} 在项目 ${projectId}`);
    k4Broadcast(projectId, { type: 'k4_new_dm', projectId, message: msg });
    res.json({ success: true, message: msg, moderated: mod.moderated });
});

// 获取私信
app.get('/api/kitten4/dm/:projectId/:user1/:user2', (req, res) => {
    const ids = [req.params.user1, req.params.user2].sort();
    const convKey = ids.join('_');
    const since = parseInt(req.query.since) || 0;
    let dms = k4Read(req.params.projectId, 'dm_' + convKey);
    const now = Date.now();
    dms = dms.filter(m => !m.recalled && m.expiresAt > now);
    if (since > 0) dms = dms.filter(m => m.time > since);
    res.json({ messages: dms });
});

// ===== Kitten4 待办清单 (ToDo) API =====
app.get('/api/kitten4/todos/:projectId', (req, res) => {
    res.json({ todos: k4Read(req.params.projectId, 'todos') });
});

app.post('/api/kitten4/todos/:projectId', (req, res) => {
    const { projectId, text, category, assignee, createdBy } = req.body || {};
    if (!projectId || !text || !createdBy) return res.status(400).json({ error: 'missing fields' });
    const now = Date.now();
    const todo = {
        id: now + '_' + Math.random().toString(36).substr(2, 6),
        projectId, text, category: category || '', assignee: assignee || null,
        createdBy, completedBy: null, completedAt: null, createdAt: now, done: false
    };
    let todos = k4Read(projectId, 'todos');
    todos.push(todo);
    k4Write(projectId, 'todos', todos);
    k4Broadcast(projectId, { type: 'k4_todo_created', projectId, todo });
    console.log(`[K4] 📋 ${createdBy} 创建了待办: ${text}`);
    res.json({ success: true, todo });
});

app.put('/api/kitten4/todos/:projectId/:todoId', (req, res) => {
    const { text, category, assignee, done, completedBy, updatedBy } = req.body || {};
    let todos = k4Read(req.params.projectId, 'todos');
    let found = -1;
    todos.forEach((t, i) => { if (t.id === req.params.todoId) found = i; });
    if (found === -1) return res.status(404).json({ error: 'not found' });
    const todo = todos[found];
    // ★ 2026-09-20：先把改动前的值存下来，用来判断这一次到底是「完成 / 改回未完成 / 改文本 / 改负责人 / 改分类」
    const _before = { text: todo.text, category: todo.category, assignee: todo.assignee, done: !!todo.done };
    if (text !== undefined) todo.text = text;
    if (category !== undefined) todo.category = category;
    if (assignee !== undefined) todo.assignee = assignee || null;
    if (done !== undefined && done === true && !todo.done) {
        todo.done = true; todo.completedBy = completedBy || null; todo.completedAt = Date.now();
    } else if (done !== undefined && done === false) {
        todo.done = false; todo.completedBy = null; todo.completedAt = null;
    }
    let _actType = 'k4_todo_updated';
    if (_before.done !== !!todo.done) _actType = todo.done ? 'k4_todo_done' : 'k4_todo_undone';
    else if (String(_before.text || '') !== String(todo.text || '')) _actType = 'k4_todo_updated';
    else if (String(_before.assignee || '') !== String(todo.assignee || '')) _actType = 'k4_todo_assigned';
    else if (String(_before.category || '') !== String(todo.category || '')) _actType = 'k4_todo_recat';
    k4Write(req.params.projectId, 'todos', todos);
    k4Broadcast(req.params.projectId, { type: _actType, projectId: req.params.projectId, todo, updatedBy: updatedBy || completedBy || todo.createdBy });
    res.json({ success: true, todo });
});

app.delete('/api/kitten4/todos/:projectId/:todoId', (req, res) => {
    let todos = k4Read(req.params.projectId, 'todos');
    const before = todos.length;
    const gone = todos.find(t => t.id === req.params.todoId) || null;   // ★ 删之前留一份，日志里要显示内容
    todos = todos.filter(t => t.id !== req.params.todoId);
    if (todos.length === before) return res.status(404).json({ error: 'not found' });
    k4Write(req.params.projectId, 'todos', todos);
    k4Broadcast(req.params.projectId, {
        type: 'k4_todo_deleted', projectId: req.params.projectId, todoId: req.params.todoId,
        todo: gone, by: (req.body && req.body.by) || (req.query && req.query.by) || '',
        byName: (req.body && req.body.byName) || (req.query && req.query.byName) || ''
    });
    res.json({ success: true });
});

// 24小时自动清理（每10分钟）
setInterval(() => {
    const now = Date.now();
    try {
        const files = fs.readdirSync(K4_DIR);
        files.forEach(f => {
            if (!f.startsWith('messages_') && !f.startsWith('dm_')) return;
            const fp = path.join(K4_DIR, f);
            try {
                let msgs = JSON.parse(fs.readFileSync(fp, 'utf-8'));
                const before = msgs.length;
                const expiredImages = [];
                msgs = msgs.filter(m => {
                    if (m.expiresAt > now) return true;
                    if (m.image) expiredImages.push(m.image);
                    return false;
                });
                expiredImages.forEach(img => deleteChatImage(img));
                if (msgs.length !== before) {
                    if (msgs.length === 0) {
                        fs.unlinkSync(fp);
                        console.log(`[K4] 🧹 已清空过期消息: ${f}`);
                    } else {
                        fs.writeFileSync(fp, JSON.stringify(msgs, null, 2), 'utf-8');
                        console.log(`[K4] 🧹 已清理 ${before - msgs.length} 条过期消息: ${f}`);
                    }
                }
            } catch(e) {}
        });
    } catch(e) {}
}, 600000); // 10分钟
const server = http.createServer(app);
const wss = new WebSocketServer({ server, path: '/codemao-ws' });

const clients = new Map(); // userId -> ws
/* ★ dev341：发送幂等缓存 —— clientMessageId -> {messageId,seq,at}，
   同一 clientMessageId 在 5 分钟内重发只落一条，直接回 ack（不重复广播）。 */
const _ccSendDedupe = new Map();
function _ccDedupeGet(key) {
    if (!key) return null;
    var r = _ccSendDedupe.get(String(key));
    if (!r) return null;
    if (Date.now() - r.at > 300000) { _ccSendDedupe.delete(String(key)); return null; }
    return r;
}
function _ccDedupeSet(key, messageId, seq) {
    if (!key) return;
    _ccSendDedupe.set(String(key), { messageId: messageId, seq: seq, at: Date.now() });
    if (_ccSendDedupe.size > 5000) {
        var cut = Date.now() - 300000;
        for (var k of _ccSendDedupe.keys()) { if ((_ccSendDedupe.get(k) || {}).at < cut) _ccSendDedupe.delete(k); }
    }
}
const k4Subs = new Map();  // projectId -> Set<ws>  (Kitten4项目订阅)
const _seenMap = new Map(); // userId -> 最后可见时间戳（仅内存，避免心跳写盘阻塞事件循环）
// ===== 消息卡片增强（2026-08-30）：作品/帖子/招募帖/大家都来评 链接 → 自动附加卡片 =====
const _workCardCache = {};
function _detectCardType(text) {
    if (!text || typeof text !== 'string') return null;
    // 作品：shequ work / player new / nemo workid
    var m = text.match(/shequ\.codemao\.cn\/work(?:\/play)?\/(\d+)/) || text.match(/player\.codemao\.cn\/new\/(\d+)/) || text.match(/nemo\.codemao\.cn\/[^"']*workid=(\d+)/i);
    if (m) return { type: 'work', id: m[1] };
    // 编程猫社区帖子：shequ /p/{id} 或 wiki/forum/{id}
    m = text.match(/shequ\.codemao\.cn\/community\/(\d+)/) || text.match(/shequ\.codemao\.cn\/p\/(\d+)/) || text.match(/shequ\.codemao\.cn\/wiki\/(?:forum\/)?(\d+)/);
    if (m) return { type: 'post', id: m[1] };
    // 招募帖：codechat/64mowan /recruit/{id}（客户端还可能带 /recruit/msgcenter 等，取纯数字）
    m = text.match(/\/recruit\/([0-9A-Za-z_]+)(?:\/|\?|#|$)/);
    if (m) return { type: 'recruit', id: m[1] };
    // 大家都来评：/work-review/{postId}
    m = text.match(/\/work-review\/([A-Za-z0-9_]+)/);
    if (m) return { type: 'review', id: m[1] };
    /* ★★ 2026-11-08 新增 5 种链接卡片：
       ① 开源积木：/osb/{id}（开源积木详情）
       ② codechat 论坛：/forum/{id}、/forum/post/{id}、?t={id}
       ③ pickcat 帖子：pickcat.dao3.fun/topics/{uuid} 或 /post/{uuid}
       ④ codechat 个人主页：/u/{uid}、/profile/{uid}、/users/{uid} */
    m = text.match(/codechat\.codemao\.64mowan\.top\/osb\/([A-Za-z0-9_]+)/) || text.match(/\/osb\/([A-Za-z0-9_]+)(?:[/?#]|$)/);
    if (m) return { type: 'osb', id: m[1] };
    m = text.match(/\/forum\/p\/([A-Za-z0-9_]+)(?:[/?#]|$)/) || text.match(/\/forum\/(?:post|thread)\/([A-Za-z0-9_]+)(?:[/?#]|$)/);
    if (m) return { type: 'forum', id: m[1] };
    m = text.match(/pickcat\.dao3\.fun\/(?:topics|post)\/?([0-9a-fA-F-]{16,})/);
    if (m) return { type: 'pickcatTopic', id: m[1] };
    m = text.match(/codechat\.codemao\.64mowan\.top\/user\/([0-9]{1,20})/) ||
        text.match(/codechat\.codemao\.64mowan\.top\/(?:u|profile|users)\/([0-9]{1,20})/);
    if (m) return { type: 'ccProfile', id: m[1] };
    return null;
}
async function buildCardFromText(text) {
    var det = _detectCardType(text);
    if (!det) return null;
    try {
        if (det.type === 'work') {
            var key = 'wc_w_' + det.id;
            var hit = _workCardCache[key];
            if (hit && (Date.now() - hit.t) < 3600000) return hit.d;
            var ctl = new AbortController(); var tid = setTimeout(function(){ ctl.abort(); }, 8000);
            var r = await fetch('https://api.codemao.cn/creation-tools/v1/works/' + encodeURIComponent(det.id), {
                headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
                signal: ctl.signal
            });
            clearTimeout(tid);
            var j = await r.json();
            var w = (j && j.data && j.data.id) ? j.data : (j && j.id ? j : null);
            if (!w) return null;
            var wu = (w.user_info || {});
            var card = {
                type: 'workCard',
                id: String(w.id || det.id),
                title: String(w.work_name || w.name || '作品').slice(0, 80),
                cover: String(w.preview || w.screenshot_cover_url || '').slice(0, 500),
                authorName: String(wu.nickname || '').slice(0, 40),
                authorAvatar: String(wu.avatar_url || wu.avatar || '').slice(0, 300),
                url: 'https://shequ.codemao.cn/work/' + (w.id || det.id)
            };
            _workCardCache[key] = { t: Date.now(), d: card };
            return card;
        }
        if (det.type === 'post') {
            var key2 = 'wc_pc_' + det.id;
            var hit2 = _workCardCache[key2];
            if (hit2 && (Date.now() - hit2.t) < 3600000) return hit2.d;
            var ctl2 = new AbortController(); var tid2 = setTimeout(function(){ ctl2.abort(); }, 8000);
            var r2 = await fetch('https://api.codemao.cn/web/forums/posts/' + encodeURIComponent(det.id) + '/details', {
                headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://shequ.codemao.cn/' },
                signal: ctl2.signal
            });
            clearTimeout(tid2);
            var j2 = await r2.json();
            if (!j2 || !j2.id) return null;
            var pu = j2.user || {};
            // 封面取帖子正文第一张图（content 为 HTML）
            var cover = '';
            try { var mm = String(j2.content || '').match(/<img[^>]+src=['"]([^'"]+)['"]/i); if (mm) cover = mm[1]; } catch(e) {}
            var card2 = {
                type: 'postCard',
                id: String(j2.id || det.id),
                title: String(j2.title || '帖子').slice(0, 100),
                cover: String(cover || '').slice(0, 500),
                authorName: String(pu.nickname || '').slice(0, 40),
                authorAvatar: String(pu.avatar_url || '').slice(0, 300),
                url: 'https://shequ.codemao.cn/community/' + (j2.id || det.id)
            };
            _workCardCache['wc_pc_' + det.id] = { t: Date.now(), d: card2 };
            return card2;
        }
        if (det.type === 'recruit') {
            var fp = path.join(RECRUIT_DIR, String(det.id) + '.json');
            if (!fs.existsSync(fp)) return null;
            var post = JSON.parse(fs.readFileSync(fp, 'utf8'));
            var _base = _siteBase() || 'https://codechat.codemao.64mowan.top';
            var coverImg = post.coverImage ? (post.coverImage.indexOf('http') === 0 ? post.coverImage : _base + '/api/kitten4/recruitment/images/' + post.coverImage) : '';
            var card3 = {
                type: 'recruitCard',
                id: String(post.id || det.id),
                title: String(post.workName || '招募帖').slice(0, 100),
                cover: String(coverImg).slice(0, 500),
                desc: String(post.description || post.intro || '').slice(0, 120),
                authorName: String(post.authorNickname || post.authorName || '').slice(0, 40),
                authorAvatar: String(post.authorAvatar || '').slice(0, 300),
                logo: 'recruit',
                url: _base + '/recruit/' + (post.id || det.id),
                actions: [{ label: '立即加入', href: _base + '/recruit/' + (post.id || det.id) }, { label: '前往查看', href: _base + '/recruit/' + (post.id || det.id) }]
            };
            return card3;
        }
        /* ★★ 2026-11-08 开源积木卡片（含「采进背包 / 前往查看」按钮） */
        if (det.type === 'osb') {
            var _osbP = null;
            try { _osbP = readOsbPost(det.id); } catch (e) {}
            if (!_osbP) return null;
            var _osbBase = _siteBase() || 'https://codechat.codemao.64mowan.top';
            var _osbCover = '';
            try {
                if (_osbP.pv) { var _pv = _mybPvGet(_osbP.pv); if (_pv && _pv.url) _osbCover = _pv.url; }
                /* ★★ 2026-11-08：多选帖整帖 pv 为空 → 封面兜底用第一个有 pv 的段 */
                if (!_osbCover && Array.isArray(_osbP.parts)) {
                    for (var _pci = 0; _pci < _osbP.parts.length; _pci++) {
                        var _psg = _osbP.parts[_pci];
                        if (_psg && _psg.pv) {
                            var _ppv2 = _mybPvGet(_psg.pv);
                            if (_ppv2 && _ppv2.url) { _osbCover = _ppv2.url; break; }
                        }
                    }
                }
            } catch (e) {}
            if (!_osbCover && _osbP.source && _osbP.source.previewUrl) _osbCover = String(_osbP.source.previewUrl);
            var _pArr = Array.isArray(_osbP.parts) ? _osbP.parts : [];
            return {
                type: 'osbCard', id: String(_osbP.id || det.id),
                title: String(_osbP.title || '开源积木').slice(0, 100),
                cover: String(_osbCover || '').slice(0, 500),
                desc: String(_osbP.intro || '').slice(0, 120),
                partCount: _pArr.length,
                authorName: String(_osbP.authorNickname || _osbP.authorName || '').slice(0, 40),
                authorAvatar: String(_osbP.authorAvatar || '').slice(0, 300),
                sourceType: String(_osbP.sourceType || ''),
                logo: 'osb',
                url: _osbBase + '/osb/' + (_osbP.id || det.id),
                actions: [{ label: '采进背包', href: _osbBase + '/osb/' + (_osbP.id || det.id) }, { label: '前往查看', href: _osbBase + '/osb/' + (_osbP.id || det.id) }]
            };
        }
        /* ★★ 2026-11-08 codechat 论坛卡片（图片 + 标题 + 简介 + 右上角 logo） */
        if (det.type === 'forum') {
            var _fp = null;
            try { var _fpAll = readData('forum_posts'); _fp = _fpAll.find(function (x) { return String(x.id) === String(det.id); }); } catch (e) {}
            if (!_fp) return null;
            var _fBase = _siteBase() || 'https://codechat.codemao.64mowan.top';
            var _fCover = String(_fp.cover || '').slice(0, 500);
            if (!_fCover) { try { var _fm = String(_fp.content || '').match(/<img[^>]+src=['"]([^'"]+)['"]/i); if (_fm) _fCover = _fm[1]; } catch (e) {} }
            var _fDesc = String(_fp.content || '').replace(/<[^>]+>/g, ' ').replace(/\s+/g, ' ').trim().slice(0, 120);
            return {
                type: 'forumCard', id: String(_fp.id || det.id),
                title: String(_fp.title || '论坛帖子').slice(0, 100),
                cover: _fCover,
                desc: _fDesc,
                authorName: String(_fp.authorName || '').slice(0, 40),
                authorAvatar: String(_fp.authorAvatar || '').slice(0, 300),
                logo: 'forum',
                url: _fBase + '/forum/p/' + (_fp.id || det.id),
                actions: [{ label: '前往查看', href: _fBase + '/forum/p/' + (_fp.id || det.id) }]
            };
        }
        /* ★★ 2026-11-08 pickcat 帖子卡片（标题 + 简介 + 右上角 favicon） */
        if (det.type === 'pickcatTopic') {
            var _ptCtl = new AbortController(); var _ptTid = setTimeout(function () { _ptCtl.abort(); }, 8000);
            var _ptR = await fetch('https://pickcat.dao3.fun/api/v1/topics/' + encodeURIComponent(det.id), {
                headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json' }, signal: _ptCtl.signal
            });
            clearTimeout(_ptTid);
            if (!_ptR.ok) return null;
            var _pt = await _ptR.json();
            var _t = (_pt && _pt.topic) ? _pt.topic : _pt;
            if (!_t || !_t.id) return null;
            var _tAu = _t.author || _t.user || {};
            return {
                type: 'pickcatTopicCard', id: String(_t.id),
                title: String(_t.title || 'PICKCAT 帖子').slice(0, 100),
                cover: '', desc: String(_t.excerpt || _t.summary || _t.content || '').replace(/<[^>]+>/g, ' ').trim().slice(0, 120),
                authorName: String(_tAu.username || _tAu.nickname || '').slice(0, 40),
                authorAvatar: String(_tAu.avatar && _tAu.avatar.url ? _tAu.avatar.url : '').slice(0, 300),
                logo: 'pickcat',
                url: 'https://pickcat.dao3.fun/topics/' + _t.id
            };
        }
        /* ★★ 2026-11-08 codechat 个人主页卡片（头像+昵称+3个ID+两个等级+工作室） */
        if (det.type === 'ccProfile') {
            var _pu2 = null;
            try { _pu2 = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, det.id); }); } catch (e) {}
            if (!_pu2) return null;
            var _pBase = _siteBase() || 'https://codechat.codemao.64mowan.top';
            var _legacy = '';
            try { _legacy = _ccLegacyOf(_pu2.id) || ''; } catch (e) {}
            var _pcInfo = _pu2.pc || {};
            return {
                type: 'ccProfileCard', id: String(_pu2.id),
                title: String(_pu2.nickname || '用户').slice(0, 40),
                cover: '', avatar: String(_pu2.avatar || '').slice(0, 300),
                desc: String(_pu2.signature || _pu2.status_text || '').slice(0, 80),
                authorName: String(_pu2.nickname || '').slice(0, 40),
                authorAvatar: String(_pu2.avatar || '').slice(0, 300),
                ccUid: String(_pu2.id || ''),
                sqId: String(_legacy || ''),
                pcId: String(_pcInfo.uuid || ''),
                sqLevel: Number(_pu2.level || 0),
                pcLevel: Number(_pcInfo.level || 0),
                studio: String((_pu2.contact && (_pu2.contact.studio || _pu2.contact.company)) || _pu2.studio || '').slice(0, 40),
                logo: 'profile',
                url: _pBase + '/user/' + _pu2.id
            };
        }
        if (det.type === 'review') {
            var wrList = readWorkReviews();
            var p2 = wrList.find(function(x) { return x.id === det.id; });
            if (!p2) return null;
            var w2 = p2.work || {};
            var wu2 = w2.user_info || {};
            var card4 = {
                type: 'reviewCard',
                id: String(p2.id),
                title: String(w2.work_name || w2.name || '评作品帖').slice(0, 100),
                cover: String(w2.preview || '').slice(0, 500),
                authorName: String(p2.authorNickname || wu2.nickname || '').slice(0, 40),
                authorAvatar: String(p2.authorAvatar || '').slice(0, 300),
                url: (_siteBase() || 'https://codechat.codemao.64mowan.top') + '/work-review/' + p2.id
            };
            return card4;
        }
    } catch(e) { return null; }
}
// 兼容旧名：作品链接（attachWorkCard 调用）
function buildWorkCardFromText(text) { return buildCardFromText(text); }

// 消息发出后异步补卡片：更新磁盘 + 广播 workcard_update（各端按 msgId 渲染）
function attachWorkCard(message, scope) {
    buildWorkCardFromText(message.origText || message.text || '').then(function(card) {
        if (!card) return;
        message.workCard = card;
        try {
            if (scope === 'chat') {
                var msgs = readData('messages');
                var m2 = msgs.find(function(x) { return x.id === message.id; });
                if (m2) { m2.workCard = card; writeData('messages', msgs); }
            } else if (scope === 'k4' && message.projectId) {
                var msgs2 = k4Read(message.projectId, 'messages');
                var m3 = msgs2.find(function(x) { return x.id === message.id; });
                if (m3) { m3.workCard = card; k4Write(message.projectId, 'messages', msgs2); }
            } else if (scope === 'dm' && message.projectId && message.convKey) {
                var msgs3 = k4Read(message.projectId, 'dm_' + message.convKey);
                var m4 = msgs3.find(function(x) { return x.id === message.id; });
                if (m4) { m4.workCard = card; k4Write(message.projectId, 'dm_' + message.convKey, msgs3); }
            }
        } catch(e) {}
        _broadcast(JSON.stringify({ type: 'workcard_update', msgId: message.id, card: card, scope: scope }));
    }).catch(function(){});
}

function _touchSeen(uid) { if (uid) _seenMap.set(uid, Date.now()); }
const _offlineTimers = {}; // userId -> setTimeout  (离线延迟确认)
const _k4RecentJoins = {}; // projectId_userId -> timestamp  (最近广播加入的时间，防重复刷屏)
// ★ 2026-09-20：延迟广播「离开协作」用的计时器 / 最近离开时间
//   刷新页面、SW 重连、网络抖动都会断开 WS —— 如果断开就立刻记一条「离开协作」，日志会被刷爆。
//   所以：断开 → 30 秒后才广播离开；这期间他重新订阅同一个项目（=刷新回来了）就取消这条离开。
const _k4LeaveTimers = {}; // projectId_userId -> setTimeout
const _k4RecentLeaves = {}; // projectId_userId -> timestamp（防止重复记同一次离开）
const _k4RecentSaves = {}; // projectId_userId -> timestamp（一次保存会打好几个请求，8 秒内只记一条）

// ===== WebSocket 连接数限制（防止单 IP 刷连接 / 总连接耗尽把服务器搞垮）=====
const WS_MAX_CONNECTIONS = Number(process.env.WS_MAX_CONNECTIONS) || 1500; // 总连接上限
const WS_MAX_PER_IP = Number(process.env.WS_MAX_PER_IP) || 300;            // 单 IP 连接上限（仍允许单台压测机跑较高并发）
const ipConns = new Map(); // ip -> 当前连接数
function _ipOf(req) {
    const xff = req.headers && req.headers['x-forwarded-for'];
    if (xff) return String(xff).split(',')[0].trim();
    return (req.socket && req.socket.remoteAddress) || 'unknown';
}
function _incIp(ip) { ipConns.set(ip, (ipConns.get(ip) || 0) + 1); }
function _decIp(ip) { const n = (ipConns.get(ip) || 0) - 1; if (n <= 0) ipConns.delete(ip); else ipConns.set(ip, n); }
// 定期打印连接统计，便于发现异常
setInterval(() => {
    let peakIp = 0; ipConns.forEach(n => { if (n > peakIp) peakIp = n; });
    console.log(`[CM_WS] 连接统计: 总=${wss.clients.size} / 上限${WS_MAX_CONNECTIONS}, 单IP峰值=${peakIp} / 上限${WS_MAX_PER_IP}, 活跃IP数=${ipConns.size}`);
}, 60000);

// ===== 服务端存活探测：每 30 秒 ping 一次，未回 pong 的死连接直接 terminate =====
const _wsHeartbeat = setInterval(() => {
    wss.clients.forEach((ws) => {
        if (ws.isAlive === false) {
            try { ws.terminate(); } catch(e) {}
            console.warn(`[CM_WS] ⚠️ ping 超时 terminate: ${ws._ip || '?'} (code=1006)`);
            return;
        }
        ws.isAlive = false;
        try { ws.ping(); } catch(e) {}
    });
}, 30000);
wss.on('close', () => { clearInterval(_wsHeartbeat); });

function k4Broadcast(projectId, data, excludeWs) {
    // ★ 2026-09-19：所有协作广播顺手落一条操作日志
    try { k4AppendLog(projectId, data); } catch (e) {}
    const subs = k4Subs.get(projectId);
    if (!subs) return;
    subs.forEach(ws => {
        if (ws === excludeWs) return;
        if (ws.readyState !== 1) return; // WebSocket.OPEN === 1
        // ★★★ 2026-11-12 按连接视角标注「这条是不是我自己发的」
        // 根治：自己的消息被当成别人的（气泡方向错）+ 发送者收到自己的 toast
        let out = data;
        try {
            const _sm = data && data.message;
            if (_sm && _sm.senderId && ws._uid && String(_sm.senderId) === String(ws._uid)) {
                out = Object.assign({}, data, { message: Object.assign({}, _sm, { isSelf: true }) });
            }
        } catch (e) {}
        ws.send(JSON.stringify(out));
    });
}

let _connSeq = 0; // ★ 诊断：连接自增编号（日志里能区分“两个浏览器/连接同账号”的互搏）
/* ★ 2026-11-01 安全（P0-1 兼容版，自 10-24 线移植）：WS 握手身份预绑定 + CC 层 v2 旧 uid 自动升级。
 * 握手时能从签名会话验出身份就缓存到 ws._uid；后续 user_online 只认 ws._uid，
 * 客户端自报的 userId 仅在无会话的旧包路径下使用。票据里还是旧 uid（shequ 数字 / cc_xxx）→ 升级到 9 号段 ccUid。 */
function _wsUidFromReq(req) {
    try {
        const t = _readAuthToken({ headers: { cookie: req && req.headers ? req.headers.cookie : '' } });
        if (t) {
            const s = _verifySession(t);
            if (s) {
                let uid = String(s.uid);
                if (/^\d+$/.test(uid) && !_ccIsNewUid(uid)) {
                    const nu = _ccGetOrCreate('sq:' + uid);
                    _ccLegacyUpgradeIfNeeded(uid, nu);
                    uid = nu;
                } else if (/^cc_/.test(uid)) {
                    const nu = _ccGetOrCreate('pc:' + uid.slice(3));
                    _ccLegacyUpgradeIfNeeded(uid, nu);
                    uid = nu;
                }
                return uid;
            }
        }
    } catch (e) {}
    return '';
}
wss.on('connection', (ws, req) => {
    const ip = _ipOf(req);
    ws._uid = _wsUidFromReq(req); // ★ 会话身份（可能为空=旧包/未登录）；为空不拒绝（兼容商店旧包）
    // ===== 连接数保护：总上限 / 单 IP 上限 =====
    if (wss.clients.size >= WS_MAX_CONNECTIONS) {
        console.warn(`[CM_WS] ⚠️ 总连接数达上限(${WS_MAX_CONNECTIONS})，拒绝 ${ip} 连接`);
        try { ws.close(1008, 'server connection limit reached'); } catch(e) {}
        return;
    }
    const ipCount = ipConns.get(ip) || 0;
    if (ipCount >= WS_MAX_PER_IP) {
        console.warn(`[CM_WS] ⚠️ 单IP(${ip})连接数达上限(${WS_MAX_PER_IP})，拒绝`);
        try { ws.close(1008, 'too many connections from this IP'); } catch(e) {}
        return;
    }
    _incIp(ip);
    ws._ip = ip;
    console.log(`[CM_WS] ${new Date().toISOString().slice(11,19)} 客户端已连接: ${ip} (总=${wss.clients.size}, 该IP=${ipConns.get(ip)}) conn#${ws._connId = ++_connSeq}`, '');
    let currentUserId = null;

    // ===== 服务端存活探测（ws 协议级 ping/pong）=====
    // 客户端网络异常断开时 TCP 不一定立即关闭，靠 ping/pong 及时清理死连接
    ws.isAlive = true;
    ws.on('pong', () => { ws.isAlive = true; });
    ws.on('close', () => {
        _decIp(ip);
        if (currentUserId) { _seenMap.delete(currentUserId); _setOffline(currentUserId); }
    });

    ws.on('message', (data) => {
        try {
            const msg = JSON.parse(data.toString());
            if (currentUserId) _touchSeen(currentUserId); // 任意消息都刷新在线可见时间（仅内存，不写盘）

            if (msg.type === 'user_online') {
                if (!msg.userId) {
                    console.warn('[CM_WS] 收到缺少 userId 的 user_online 消息，已忽略');
                    return;
                }
                const _origClaim = String(msg.userId);   // ★ CC 层 v2：原始自报 uid（msg.userId 随后会被会话覆盖）
                // ★ 2026-10-18（P0-1 兼容版，自 10-24 线移植）：有会话 → 身份一律以 ws._uid 为准；
                //   无会话（商店旧包）→ 过渡期沿用自述身份，记 SEC 日志统计存量，不打断。
                if (ws._uid) {
                    if (msg.userId !== ws._uid) {
                        console.log('[SEC][ws] uid_mismatch 会话=' + ws._uid + ' 自述=' + msg.userId + ' ip=' + ip + ' conn#' + ws._connId + ' → 以会话为准');
                    }
                    msg.userId = ws._uid;
                } else {
                    /* ★★★ 2026-11-29【安全·严重】无会话时不得采信自报身份：
                       旧逻辑直接放行 → currentUserId = 自报 uid → chat_message 以该身份发出
                       ⇒ 任何人可冒充他人发言/上线。
                       实测：日志中 17841 条 no_session 全部来自 127.0.0.1，无真实用户走此路径
                       ⇒ 对外部 IP 一律拒绝；本机保留（本地服务/健康检查不受影响）。 */
                    const _isLocalIp = (ip === '127.0.0.1' || ip === '::1' || ip === '::ffff:127.0.0.1');
                    if (!_isLocalIp) {
                        console.log('[SEC][ws] 拒绝无会话的自述身份 uid=' + msg.userId + ' ip=' + ip + ' conn#' + ws._connId);
                        try { ws.send(JSON.stringify({ type: 'cc_caps_denied', reason: 'no_session', msg: '登录态无效，请重新登录 CodeChat' })); } catch (e) {}
                        try { ws.close(4001, 'no_session'); } catch (e) {}
                        return;
                    }
                    console.log('[SEC][ws] no_session 自述身份过渡放行（本机）uid=' + msg.userId + ' ip=' + ip + ' conn#' + ws._connId);                    // ★ 2026-11-01 CC 层 v2：旧包自报 shequ 数字 uid → 映射/迁移到新号段 ccUid
                    if (/^\d+$/.test(String(msg.userId)) && !_ccIsNewUid(msg.userId)) {
                        const _nu = _ccGetOrCreate('sq:' + msg.userId);
                        _ccLegacyUpgradeIfNeeded(msg.userId, _nu);
                        msg.userId = _nu;
                    } else if (/^cc_/.test(String(msg.userId))) {
                        const _nu2 = _ccGetOrCreate('pc:' + String(msg.userId).slice(3));
                        _ccLegacyUpgradeIfNeeded(msg.userId, _nu2);
                        msg.userId = _nu2;
                    }
                }
                // ★ 诊断：带 v 标记的上报都记一行（即使状态没变，也能看到是谁发的、触发源是什么）
                if (msg.v) console.log('[STAT] ' + msg.userId + ' up v=' + msg.v + ' dbg=' + (msg.dbg || '-') + ' status=' + (msg.status || 'online') + ' pid=' + (msg.projectId || '-') + ' conn#' + ws._connId);
                // ★ CC 层 v2：该连接的「客户端视角 uid」锚点（旧客户端=它自报的 shequ uid）。
                //   自报 ≠ 会话 ccUid → 设锚点；相等 → 清锚点；每次 user_online 幂等重算。
                /* ★★★★★ dev299 根治「公共频道消息全变私聊」的后端根因：
                   旧代码【无条件信任】客户端自报的 clientUid：
                     if (msg.clientUid && /^\d+$/ && clientUid !== userId) ws._clientViewUid = clientUid;
                   而这个锚点会在【每一条消息】广播时用来改写视角：
                     to: (message.to && message.to === _legCc) ? _leg : message.to
                   ⇒ 只要 clientUid 被污染成【我的 uid】，
                      所有「发给我的」私聊都会被改写成 to=我的编程猫 uid，
                      客户端一看 to 有值就判成私聊 ⇒ 公共频道消息全进私聊。

                   修法：clientUid 必须【确实属于本连接的身份】才认。
                   校验方式：把 clientUid 归一成 ccUid，必须等于本连接的会话 uid
                   （或等于服务端已知的该身份别名）。对不上 ⇒ 一律不认。 */
                let _clientUidOk = false;
                if (msg.clientUid && /^\d+$/.test(String(msg.clientUid))) {
                    try {
                        const _cuCc = _ccNormalizeUid(String(msg.clientUid));
                        const _selfCc = ws._uid ? String(ws._uid) : String(msg.userId);
                        _clientUidOk = !!(_cuCc && _cuCc === _selfCc);
                        if (!_clientUidOk) {
                            console.log('[CC][viewuid-reject] clientUid=' + msg.clientUid +
                                ' (→' + _cuCc + ') ≠ 会话 uid=' + _selfCc + ' ⇒ 忽略该视角锚点');
                        }
                    } catch (eCU) { _clientUidOk = false; }
                }
                if (_clientUidOk && String(msg.clientUid) !== String(msg.userId)) {
                    ws._clientViewUid = String(msg.clientUid);
                } else if (ws._uid) {
                    if (String(_origClaim) !== String(ws._uid) && /^\d+$/.test(_origClaim)) ws._clientViewUid = _origClaim;
                    else ws._clientViewUid = null;
                } else {
                    if (/^\d+$/.test(_origClaim) && !_ccIsNewUid(_origClaim)) ws._clientViewUid = _origClaim;
                    else ws._clientViewUid = null;
                }
                const wasOnline = clients.has(msg.userId) && (_seenMap.get(msg.userId) || 0) > Date.now() - 60000;
                currentUserId = msg.userId;
                /* ★★★ 2026-11-08 修 L2-L4：旧代码只在「状态未变的去重分支」里推 caps，
                   状态有变化的主路径完全不推 → 前端门禁/身份卡片拿不到权威数据。
                   现在统一在 currentUserId 赋值后立即推一次（两条分支都覆盖）。 */
                try { ws.send(JSON.stringify({ type: 'cc_caps', caps: _ccCapsOf(currentUserId, null), providers: _ccProvidersOf(currentUserId) })); } catch (e) {}
                /* ★ 2026-11-05 用户要求「权限跟随当前登录状态」：
                   user_online 只在有编程猫身份时发出 → sqAlive=true 表示 shequ 登录态有效。
                   必须放在「心跳提前返回」之前，否则 60s 内的重复上报不会刷新该标记，
                   用户重新登录编程猫后能力仍停留在降级状态。 */
                /* ★ 2026-11-08：退登标记存在时，本连接的 user_online 不得再把 presence 刷活 */
                /* ★★ 2026-11-08 账号级闸门：任一连接收到退登信号 → 该账号全部连接都不得刷活 presence */
                var _acctOut = ws._sqLoggedOut || _ccAcctLoggedOut(msg.userId);
                if (msg.sqAlive && !_acctOut) _ccSetSqPresence(msg.userId, true);
                else if (msg.sqAlive && _acctOut) ws._sqAlive = false;
                /* ★★ 2026-11-07 根治 B：记录「本连接」的 shequ 证据。
                   旧插件不带 sqAlive → null（保守，行为不变）；
                   新插件 pickcat 页会明确带 sqAlive:false → 本连接永远不能再用 shequ 脸发。 */
                ws._sqAlive = (msg.sqAlive === undefined || msg.sqAlive === null) ? null : !!msg.sqAlive;
                /* ★ 2026-11-05：pickcat 登录态同理跟随（用户实拍「退出 pickcat 还显示关联」） */
                if (msg.pcAlive === true) _ccSetPcPresence(msg.userId, true);
                else if (msg.pcAlive === false) _ccSetPcPresence(msg.userId, false);
                // ★ 2026-11-01 CC 层：随 online 上报的 pickcat 断言令牌 → 验签挂载该连接的 pickcat 身份
                ws._pcAssert = null;
                if (msg.pcAssertion) {
                    const pa = _ccVerifyPAssert(msg.pcAssertion);
                    if (pa && String(pa.ccUid) === String(currentUserId)) {
                        ws._pcAssert = pa;
                        try { ws.send(JSON.stringify({ type: 'pc_ack', ok: true, pid: pa.pid })); } catch(e) {}
                    } else {
                        try { ws.send(JSON.stringify({ type: 'pc_ack', ok: false })); } catch(e) {}
                    }
                }
                // 取消待处理的离线计时器
                if (_offlineTimers[currentUserId]) {
                    clearTimeout(_offlineTimers[currentUserId]);
                    delete _offlineTimers[currentUserId];
                }
                const users = _readUsersCached();
                let u = users.find(x => x.id === currentUserId);
                if (!u) {
                    u = { id: currentUserId, nickname: '', avatar: '', level: 0 };
                    users.push(u);
                }
                // ★ 2026-09-12 诊断：记录状态变化前值（用于定位“状态延迟”在发送侧还是接收侧）
                const _prevStat = u.status || '', _prevPid = u.projectId || '';
                // 防广播风暴：用户本就在线且 60s 内活跃过、状态/项目未变 → 仅刷新心跳时间，不写盘不广播
                clients.set(currentUserId, ws); // 始终更新连接映射（换连接后私信/心跳要发到新连接）
                if (wasOnline && u.online && u.status === (msg.status || 'online') && u.projectId === (msg.projectId || u.projectId || '')) {
                    _touchSeen(currentUserId);
                    return;
                }
                // 始终用消息中的最新昵称/头像刷新（防御服务端存量空值/默认值被广播出去）
                /* ★ 2026-11-04：pickcat 页上报的是 pickcat 头像 → 绝不能写进 u.avatar（社区头像位），
                   否则双身份用户主/次头像撞成同一张图，小头像消失。
                   判据用显式 fromPickcat 标记；另有一层保险：_ccApplyReportedProfile 内部
                   会识别「头像 URL 本身就是 pickcat 域」——不能用 ws._pcAssert 判断，
                   因为 shequ 页的连接也会带 pickcat 断言（那样会把社区头像误判成 pickcat）。 */
                const _fromPc = !!(msg && msg.fromPickcat);
                _ccApplyReportedProfile(u, msg.nickname, msg.avatar, typeof msg.level === 'number' ? msg.level : undefined, _fromPc);
                u.online = true;
                u.lastActive = Date.now();
                _touchSeen(currentUserId);
                u.status = msg.status || 'online';
                if (msg.projectId !== undefined) u.projectId = msg.projectId;
                if (typeof msg.level === 'number') u.level = msg.level;
                if (_prevStat !== u.status || _prevPid !== (u.projectId || '')) {
                    console.log(`[STAT] ${currentUserId} ${_prevStat || '-'}(${_prevPid || '-'}) -> ${u.status}(${u.projectId || '-'}) @${new Date().toISOString().slice(11, 23)} dbg=${msg.dbg || '-'} v=${msg.v || '-'} conn#${ws._connId}`);
                }
                _writeUsersDeferred(users);
                _broadcastOnline();
                console.log(`[CM_WS] 🟢 ${currentUserId} 上线 level=${u.level || 0}`);
            }

            if (msg.type === 'user_offline' && currentUserId) {
                _setOffline(currentUserId);
            }

            /* ★ 2026-11-05：shequ 登录态实时信号（见 _ccSqPresence 说明）。
               插件在「用户主动退出编程猫」时额外发一条 cc_sq_logout，
               服务端据此把权限降级为「仅 pickcat 能力」，官网与 WS 同时生效。 */
            /* ★ 2026-11-05：pickcat 登录态实时信号。
               currentUserId 只有发过 user_online 才有值（pickcat-only 连接没有），
               所以回退到 ws._uid（握手时从签名会话 codechat_token 验出）。 */
            if (msg.type === 'cc_pc_logout' || msg.type === 'cc_pc_login') {
                const _pcUid = currentUserId || ws._uid || '';
                if (_pcUid) {
                    const _on = msg.type === 'cc_pc_login';
                    _ccSetPcPresence(_pcUid, _on);
                    if (!_on) ws._pcAssert = null;   /* ★ 2026-11-07：退出同时撤掉该连接的断言挂载 */
                    console.log('[CC] ' + (_on ? 'pc_login' : 'pc_logout') + ' uid=' + _pcUid + ' → pickcat 能力已' + (_on ? '恢复' : '降级'));
                    try { ws.send(JSON.stringify({ type: 'cc_caps', caps: _ccCapsOf(String(_pcUid), null) })); } catch (e) {}
                }
            }

            /* ★★ 2026-11-07：插件异步实测登录态后主动推送（不只靠 user_online 瞬间值）。
               alive:true → 刷新 presence/锚点；alive:false → 等同登出，秒级降级。 */
            if (msg.type === 'cc_sq_state') {
                const _su = currentUserId || ws._uid || '';
                if (_su) {
                    const _on = !!msg.alive;
                    /* ★ 2026-11-07：只接受 true（刷新在线证据）；false 一律忽略——
                       降级必须走 cc_sq_logout（页面侧权威信号），防止 SW 误报把人秒刷下线。 */
                    /* ★★★ 2026-11-08 根治 R2 泄漏：退登标记存在时，cc_sq_state:true 也不得刷活 presence。
                       （客户端探测在「社区 UI 退登但 API cookie 仍有效」时会推 true → 退登人仍可发消息） */
                    var _acctOut2 = ws._sqLoggedOut || _ccAcctLoggedOut(_su);
                    if (_on && !_acctOut2) _ccSetSqPresence(_su, true);
                    else if (_on && _acctOut2) ws._sqAlive = false;
                    ws._sqAlive = _on && !_acctOut2;
                    if (!_on) { try { ws.send(JSON.stringify({ type: 'cc_caps', caps: _ccCapsOf(String(_su), null) })); } catch (e) {} }
                }
                return;
            }

            /* ★★★ 2026-11-08 修「重新登录后仍不能发消息」：
               用户真正重新登录编程猫（页面侧 user_login / cc_sq_verified 验证通过）→
               提交该信号，解除本连接的退登标记并刷新 presence。
               不影响「退登后不得自行复活」的保护。 */
            if (msg.type === 'cc_sq_relogin' && currentUserId) {
                /* ★★★ 2026-11-08：已被标记退登的账号，不允许被 relogin 风暴解除。
                   解除条件（任一）：
                     ① 页面侧真实登录信号 cc_sq_verified 带 probeState=ok（新增参数）
                     ② 页面侧实测到已登录且服务端能核对时长
                   否则忽略本次 relogin（保留退登状态）。 */
                var _rst = String(msg.probeState || '');
                var _unlock = false;
                if (!_ccAcctLoggedOut(currentUserId)) _unlock = true;                 // 本来就没被标记
                else if (_rst === 'ok') _unlock = true;                               // 页面侧实测到已登录
                if (_unlock) {
                    ws._sqLoggedOut = false;
                    ws._sqAlive = true;
                    _ccSetAcctLoggedOut(currentUserId, false);
                    _ccSetSqPresence(currentUserId, true);
                    console.log('[CC] cc_sq_relogin uid=' + currentUserId + ' probe=' + (_rst || '-') + ' → 退登标记已解除，presence 已恢复');
                } else {
                    console.log('[CC] cc_sq_relogin uid=' + currentUserId + ' probe=' + (_rst || '-') + ' → 忽略（账号仍备记退登）');
                }
                try { ws.send(JSON.stringify({ type: 'cc_caps', caps: _ccCapsOf(currentUserId, null) })); } catch (e) {}
                return;
            }

            if (msg.type === 'cc_sq_logout') {
                console.log('[CC][DBG] cc_sq_logout 收到 currentUserId=' + currentUserId + ' ws._uid=' + ws._uid + ' conn#' + ws._connId);
            }
            if (msg.type === 'cc_sq_logout' && currentUserId) {
                _ccSetSqPresence(currentUserId, false);
                /* ★★★ 2026-11-08 根治 R2 泄漏（退登后仍能发消息）：
                   同一条连接里，退登信号到达后，后续的 user_online/heartbeat 仍带 sqAlive:true
                   → _ccSetSqPresence(uid,true) 把 presence 刷活 → 保护失效，退登人仍可发消息。
                   解法：连接级 sticky 标记 ——该连接收到退登后，不再允许自己把 presence 刷活。
                   真正的重新登录 = 新连接（新的 WS）→ 自然不带这个标记。 */
                ws._sqLoggedOut = true;
                /* ★★★ 2026-11-08 终结 relogin 风暴：退登是否真实，由客户端同时上报的
                   「刚刚实测的编程猫 API 结果」probeState 决定（服务端不相信「我退登了」）：
                     nologin → 官方接口明确未登录 → 真退登 → 落账号级标记
                     ok/net → 会话仍在用   → 不落标记（仅本连接暂时抑制） */
                var _pst = String(msg.probeState || 'net');
                var _realOut = (_pst === 'nologin');
                if (_realOut) _ccSetAcctLoggedOut(currentUserId, true);   /* ★ 账号级：所有连接共用 */
                console.log('[CC] sq_logout uid=' + currentUserId + ' probe=' + _pst + ' → ' + (_realOut ? 'shequ 能力已降级（账号级退登标记）' : '会话仍在用，未落退登标记'));
                try { ws.send(JSON.stringify({ type: 'cc_caps', caps: _ccCapsOf(currentUserId, null) })); } catch (e) {}
            }

            if (msg.type === 'heartbeat' && currentUserId) {
                // 仅回 ACK，不做磁盘 I/O。lastActive 精度由 30s 在线清理任务 + _seenMap 维护；
                // 否则 100+ 连接每 20s 一次同步读写 users.json 会阻塞事件循环，导致 ACK 延迟、客户端误判假死而重连风暴。
                _touchSeen(currentUserId);
                /* ★★ 2026-11-07 R1/R2 根治：心跳随身携带 pickcat 登录证据（插件每 15s 一次）。
                   pcAlive:false → 立刻降级 presence + 清掉该连接已挂载的断言（即使旧令牌未过期也发不出去）；
                   pcAlive:true → 刷新在线证据（含重新挂载新令牌）。退出登录后最迟 15s 全链路失效。 */
                if (msg.sqAlive === false) ws._sqAlive = false;
                else if (msg.sqAlive === true) {
                    ws._sqAlive = true;
                    /* ★ 2026-11-08：退登标记存在时不刷活 presence */
                    if (!ws._sqLoggedOut && !_ccAcctLoggedOut(currentUserId)) _ccSetSqPresence(currentUserId, true);
                }
                if (msg.pcAlive === true) {
                    _ccSetPcPresence(currentUserId, true);
                    if (msg.pcAssertion) {
                        const pa2 = _ccVerifyPAssert(msg.pcAssertion);
                        if (pa2 && String(pa2.ccUid) === String(currentUserId)) ws._pcAssert = pa2;
                    }
                } else if (msg.pcAlive === false) {
                    _ccSetPcPresence(currentUserId, false);
                    ws._pcAssert = null;
                }
                ws.send(JSON.stringify({ type: 'heartbeat_ack' }));
            }
            // 诊断：记录 heartbeat 是否真的到达（配合客户端 SW 休眠排查）
            if (msg.type === 'heartbeat' && !currentUserId) {
                console.warn(`[CM_WS] ${new Date().toISOString().slice(11,19)} heartbeat 到达但 currentUserId 为空（客户端未完成 user_online）`);
            }

            // ★ 2026-09-12：客户端回到前台 / 打开面板时主动要一份在线列表，立即校准状态（解决状态延迟与不匹配）
            if (msg.type === 'sync_online') {
                // 防风暴：同一连接 500ms 内只响应一次（防客户端多页面抖动 / 重连队列重放时的瞬时洪峰）
                const _syncNow = Date.now();
                if (_syncNow - (ws._lastSyncAt || 0) < 500) return;
                ws._lastSyncAt = _syncNow;
                try {
                    const _su = _readUsersCached();
                    const _snow = Date.now();
                    const _slist0 = _su.filter(u => u.online && (_snow - (_seenMap.get(u.id) || u.lastActive || 0)) < 120000)
                        .map(u => ({ id: u.id, nickname: u.nickname || '', avatar: u.avatar || '', level: u.level || 0, online: true, lastActive: u.lastActive || 0, status: u.status || 'online', projectId: u.projectId || '', pc: u.pc || null, legacyUid: _ccLegacyOf(u.id) || null }));
                    const _slist = _ccDedupeUserViews(_slist0);
                    ws.send(JSON.stringify({ type: 'online_users', users: _ccViewForClient(_slist, ws), count: _slist.length }));
                    console.log(`[STAT] sync_online <- ${currentUserId || '?'} @${new Date().toISOString().slice(11, 23)} (${_slist.length} online)`);
                } catch (e) {}
            }

            if (msg.type === 'chat_message' && currentUserId) {
                const _punGate = _activePunishment(currentUserId);
                if (_punGate) { try { ws.send(JSON.stringify(_punishGatePayload(_punGate))); } catch(e) {} return; }
                /* ★ 2026-11-05 用户要求（「我退出了编程猫社区，还能发消息！？」）：
                   以 shequ 身份发言必须有有效的编程猫登录态。
                   插件上报 cc_sq_logout 后服务端已降级 → 这里直接拒，
                   同时把当前能力回推给客户端，前端可即时更新双身份展示。 */
                /* ★★ 2026-11-07 根治「莫名说没登录」：发送守卫只看 presence
                   （其降级来源全部是页面侧可靠信号：content 实测 401 / authorization cookie 被移除）。
                   客户端瞬时声明 ws._sqAlive=false 不再单独拒发（SW 探测缺上下文，会误报）。 */
                if (msg.senderProvider !== 'pickcat' && (_ccAcctLoggedOut(currentUserId) || !_ccSqAvailable(currentUserId))) {
                    console.log('[CC][DENY-shequ] uid=' + currentUserId + ' connSq=' + ws._sqAlive + ' pres=' + _ccSqPresence(String(currentUserId)) + ' v=' + (msg.v || ''));
                    try { ws.send(JSON.stringify({ type: 'cc_caps_denied', reason: 'shequ_logout', msg: '编程猫社区已登出，无法以社区身份发言', caps: _ccCapsOf(String(currentUserId), null) })); } catch (e) {}
                    return;
                }
                // ★ 2026-11-01 CC 层：senderProvider='pickcat' → 用 pickcat 脸发（须验签 + 是 ccUid 本人）
                const _sender = { id: currentUserId, nickname: '', avatar: '' };
                let _senderProvider = 'shequ';
                if (msg.senderProvider === 'pickcat') {
                    const pa = (msg.pcAssertion ? _ccVerifyPAssert(msg.pcAssertion) : ws._pcAssert);
                    if (!pa || String(pa.ccUid) !== String(currentUserId)) {
                        try { ws.send(JSON.stringify({ type: 'pc_denied', reason: 'no_pickcat_identity' })); } catch(e) {}
                        return;
                    }
                    /* ★★ 2026-11-07 R1/R2：pickcat 身份发言守卫（与 shequ 侧对称）。
                       退出 pickcat 登录即视为取消 pickcat 关联：即使 12h 签名令牌
                       未过期也一律拒发，并回推最新 caps 供前端即时更新展示。 */
                    if (!_ccPcAvailable(String(currentUserId))) {
                        try { ws.send(JSON.stringify({ type: 'pc_denied', reason: 'pickcat_logout', msg: 'PICKCAT 已退出登录，无法以该身份发言，请重新登录 PICKCAT', caps: _ccCapsOf(String(currentUserId), null) })); } catch(e) {}
                        return;
                    }
                    const users0 = _readUsersCached();
                    const u0 = users0.find(x => _ccUidEq(x.id, currentUserId));
                    if (u0 && u0.pc) { _sender.avatar = u0.pc.avatar; }
                    /* ★★ 2026-11-07 R3 昵称规则（用户定义）：
                         · 只关联 pickcat（或 shequ 已退出登录）→ 显示 pickcat 昵称
                         · 双关联 / 只关联 shequ → 显示编程猫社区昵称
                       users.json 的 u.nickname 就是社区昵称位（2026-11-04 已硬规则
                       pickcat 上报的资料绝不写这一槽），u.pc.nickname 是 pickcat 昵称。
                       头像仍跟发言身份（pickcat 脸 = pickcat 头像，配合双头像展示）。 */
                    var _sqNickNow = (ws._sqAlive !== false && _ccSqAvailable(String(currentUserId))) ? ((u0 && u0.nickname) || '') : '';
                    var _pcNick = (u0 && u0.pc && u0.pc.nickname) || '';
                    _sender.nickname = _sqNickNow || _pcNick || ('用户' + currentUserId);
                    _senderProvider = 'pickcat';
                    /* ★ 2026-11-08：带 pickcat 权威等级 + 勋章（同步读缓存） */
                    try {
                        const _pcU0 = (u0 && u0.pc && u0.pc.uuid) || '';
                        const _pp = _pcU0 ? _ccPcProfileGet(_pcU0) : null;
                        if (_pp) { _sender.pcLevel = _pp.level; _sender.pcBadge = _pp.badge; }
                    } catch (e) {}
                } else {
                    const users = readData('users');
                    const su = users.find(x => x.id === currentUserId);
                    _sender.nickname = su ? su.nickname : '用户' + currentUserId;
                    _sender.avatar = su ? su.avatar : '';
                }
                /* ★★★★★ dev313【消息长度限制 200 字】
                   旧版完全没限制：客户端 maxlength=500 只是 HTML 软约束
                   （可被粘贴绕过/脚本绕过/老版本客户端没有），
                   10000 字也照单全收 ⇒ 刷屏/卡顿/存储膨胀。
                   ★ dev331：上限放宽到 2000 字（用户要求）——客户端同步改 2000，
                   服务端强制截断到 2000 字（发信人和收信人看到的都一致）。 */
                var _rawText = String(msg.text || '');
                if (_rawText.length > 2000) _rawText = _rawText.slice(0, 2000);
                const _cm = checkModeration(_rawText, '公共频道');
                const text = _cm.masked;
                if (_cm.moderated) { try { ws.send(JSON.stringify({ type: 'msg_moderated', scope: 'chat' })); } catch(e) {} }
                /* ★ dev341：发送幂等 —— 同一 clientMessageId 重发直接回 ack，不落库不广播 */
                const _cmid = String(msg.clientMessageId || '');
                if (_cmid) {
                    var _dup = _ccDedupeGet(_cmid);
                    if (_dup) {
                        try { ws.send(JSON.stringify({ type: 'message_ack', clientMessageId: _cmid, messageId: _dup.messageId, seq: _dup.seq, status: 'ok', duplicate: true })); } catch (e) {}
                        return;
                    }
                }
                const message = {
                    origText: _rawText,
                    clientMessageId: _cmid || undefined,
                    id: Date.now() + '_' + Math.random().toString(36).substr(2, 6),
                    senderId: currentUserId,
                    senderName: _sender.nickname,
                    senderAvatar: _sender.avatar,
                    senderProvider: _senderProvider,
                    senderPcLevel: (_senderProvider === 'pickcat' && _sender.pcLevel != null) ? _sender.pcLevel : undefined,
                    senderPcBadge: (_senderProvider === 'pickcat' && _sender.pcBadge) ? _sender.pcBadge : undefined,
                    senderAvatarAlt: _ccAltAvatar(currentUserId, _senderProvider),
                    text: text,
                    image: msg.image || '',
                    to: _ccNormalizeUid(msg.to || ''),   // ★ CC 层 v2：旧客户端报的 shequ uid → 归一 ccUid 落库
                    block: blockSanitize.cleanBlock(msg.block),   // ★ 2026-09-23 积木消息
                    quote: _cleanQuote(msg.quote),
                    time: Date.now()
                };
                /* ★ dev341：落库时即写单调递增 seq（time*1000 + 同毫秒序号），供游标/断线补齐 */
                message.seq = (message.time * 1000) + Math.floor(Math.random() * 1000);
                // ★ CC 层 v2：给旧客户端的「视角兼容」——广播前按接收方视角改写 senderId/to。
                //   落库用统一 ccUid（数据一致）；每个连接收到自己的视角（旧包=编程猫 uid，新包=ccUid）。
                const msgs = readData('messages');
                msgs.push(message);
                if (msgs.length > 200) {
                    const removed = msgs.splice(0, msgs.length - 200);
                    removed.forEach(m => { if (m.image) deleteChatImage(m.image); });
                }
                writeData('messages', msgs);
                /* ★ dev341：记幂等 + 给发送者回 message_ack（携带服务端最终 id/seq） */
                _ccDedupeSet(_cmid, message.id, message.seq);
                try { ws.send(JSON.stringify({ type: 'message_ack', clientMessageId: _cmid || '', messageId: message.id, seq: message.seq, status: 'ok' })); } catch (eAck) {}
                /* ★★ 2026-11-07 根治「发出去的消息不显示」：原先遍历 clients（Map<uid,ws>），
                   同一 uid 的新连接会顶掉旧连接 → 被顶掉的那个连接永远收不到 new_message
                   （多窗口/多设备/重连竞态全部踩，表现就是「消息发出去了但没显示」）。
                   现在遍历 wss.clients（全部活连接），视角翻译仍按各连接自己的 _clientViewUid。 */
                try {
                    wss.clients.forEach((cws) => {
                        try {
                            if (cws.readyState !== 1) return;
                            let view = message;
                            /* ★★★★★ dev302【服务端权威的归属标记 —— 终结客户端猜身份】
                               客户端判定「这条消息是不是发给我的」只能靠猜
                               （_ccIsMe：比对 ccUid / legacy / 别名表），
                               而别名表一旦有「多来源映射到同一 ccUid」的历史脏数据
                               （实测：cc_uid_map.json 里同一个人有多个 ccUid），
                               客户端就会把【别人的私聊】判成「发给我的」
                               ⇒ 公共频道消息全跑进私聊。

                               现在由【服务端】按连接的真实身份直接标：
                                 toMe   = 这条消息的收件人就是本连接的 ccUid
                                 fromMe = 这条消息的发送人就是本连接的 ccUid
                               客户端只要看这两个布尔值，不用再猜任何东西。 */
                            const _selfUid = cws._uid ? String(cws._uid) : '';
                            const _selfUidCc = _selfUid ? _ccNormalizeUid(_selfUid) : '';
                            const _toCc = message.to ? String(message.to) : '';
                            const _fromCc = String(message.senderId || '');
                            const _toMe = !!( _selfUidCc && _toCc && _toCc === _selfUidCc );
                            const _fromMe = !!( _selfUidCc && _fromCc && _fromCc === _selfUidCc );
                            if (cws._clientViewUid) {
                                const _leg = cws._clientViewUid;
                                const _legCc = _ccNormalizeUid(_leg);
                                /* 只做【身份视角】改写，绝不改变【消息归属】：
                                     · to 永远保持 ccUid（服务端权威），不改
                                     · 只把 senderId 改回该连接认识的编程猫 uid */
                                view = Object.assign({}, message, {
                                    senderId: String(message.senderId) === String(_legCc) ? _leg : message.senderId
                                });
                            }
                            view.toMe = _toMe;
                            view.fromMe = _fromMe;
                            cws.send(JSON.stringify({ type: 'new_message', message: view }));
                        } catch (e) {}
                    });
                } catch (e) {
                    clients.forEach((cws) => { try { if (cws.readyState === 1) cws.send(JSON.stringify({ type: 'new_message', message: message })); } catch (e2) {} });
                }
                attachWorkCard(message, 'chat');
            }

            if (msg.type === 'read_receipt' && currentUserId) {
                // ★ 2026-09-18：把「已读」落盘，不再只靠实时广播——
                //   否则对方离线/刷新后永远显示「未读」，要等他再发消息才刷新。
                //   只允许标记「发给我的」消息（m.to === 我），别人的私聊碰不到。
                msg.sessionWith = _ccNormalizeUid(msg.sessionWith || '');   // ★ CC 层 v2：旧客户端传 legacy uid → 归一 ccUid
                try {
                    const _rr = readData('messages');
                    let _rrChanged = 0;
                    const _rrNow = Date.now();
                    if (Array.isArray(_rr)) {
                        _rr.forEach(function (m) {
                            if (!m) return;
                            if (String(m.to || '') !== String(currentUserId)) return;
                            if (String(m.senderId || '') !== String(msg.sessionWith || '')) return;
                            if (!m.read) { m.read = true; m.readAt = _rrNow; _rrChanged++; }
                        });
                        if (_rrChanged) writeData('messages', _rr);
                    }
                    if (_rrChanged) console.log('[DM] 已读落盘 ' + currentUserId + ' <- ' + (msg.sessionWith || '') + ' (' + _rrChanged + ' 条)');
                } catch (e) {}
                // 广播已读回执给所有人，接收方会过滤
                _broadcast(JSON.stringify({
                    type: 'read_receipt',
                    from: currentUserId,
                    sessionWith: msg.sessionWith || ''
                }));
            }

            if (msg.type === 'recall_message' && currentUserId) {
                const msgs = readData('messages');
                const mid = msg.messageId;
                if (mid) {
                    let found = false;
                    let recalledImage = '';
                    for (let i = msgs.length - 1; i >= 0; i--) {
                        if (msgs[i].id === mid) {
                            recalledImage = msgs[i].image || '';
                            msgs[i].recalled = true;
                            msgs[i].recalledAt = Date.now();
                            found = true;
                            break;
                        }
                    }
                    if (found) {
                        if (recalledImage) deleteChatImage(recalledImage);
                        writeData('messages', msgs);
                        _broadcast(JSON.stringify({
                            type: 'message_recalled',
                            messageId: mid,
                            recalledAt: Date.now(),
                            recalledBy: currentUserId
                        }));
                        console.log(`[CM_WS] 🔄 ${currentUserId} 撤回了消息 ${mid}`);
                    }
                }
            }

            // ★ 2026-09-20：统一「离开协作」的记账方式。
//   —— 延迟 30 秒才广播：这期间他又订阅回来（刷新页面 / SW 重连 / 重新打开面板）就取消，不算离开。
//   —— 日志里记的是「离开那一刻」的时间，不是广播时间。
//   —— skipStillThere：用户主动点「离开」（关协作面板）时，就算后台 SW 还挂着订阅也照样算离开。
function _k4ScheduleLeave(pid, user, skipStillThere) {
    try {
        if (!pid || !user || !user.id) return;
        const lk = pid + '_' + String(user.id);
        const at = Date.now();
        if (_k4LeaveTimers[lk]) clearTimeout(_k4LeaveTimers[lk]);
        _k4LeaveTimers[lk] = setTimeout(function () {
            delete _k4LeaveTimers[lk];
            if (!skipStillThere) {
                const subsNow = k4Subs.get(pid);
                let stillThere = false;
                if (subsNow) subsNow.forEach(function (w2) { if (w2._k4User && String(w2._k4User.id) === String(user.id)) stillThere = true; });
                if (stillThere) return;                 // 人还在这个项目里 → 不记离开
            }
            if (_k4RecentLeaves[lk] && Date.now() - _k4RecentLeaves[lk] < 60000) return;
            _k4RecentLeaves[lk] = at;
            k4Broadcast(pid, { type: 'k4_user_left', projectId: pid, user: user, t: at });
            console.log('[K4] 👋 ' + (user.nickname || user.id) + ' 离开协作 ' + pid);
        }, 30000);
    } catch (e) {}
}

// ===== Kitten4 协作聊天 WebSocket =====
            if (msg.type === 'k4_join' && msg.projectId) {
                // 订阅项目频道
                var wasSubscribed = k4Subs.has(msg.projectId) && k4Subs.get(msg.projectId).has(ws);
                var isReconnect = msg.userId && _offlineTimers[msg.userId] !== undefined;
                if (!k4Subs.has(msg.projectId)) k4Subs.set(msg.projectId, new Set());
                k4Subs.get(msg.projectId).add(ws);
                if (!ws._k4Projects) ws._k4Projects = [];
                if (!ws._k4Projects.includes(msg.projectId)) ws._k4Projects.push(msg.projectId);
                ws._k4User = { id: msg.userId, nickname: msg.nickname, avatar: msg.avatar || '' };
                // ★ 2026-09-20：他回来了（刷新/重连/重新打开面板）→ 取消那条待广播的「离开协作」
                try {
                    const _lk = msg.projectId + '_' + String(msg.userId || '');
                    if (_k4LeaveTimers[_lk]) { clearTimeout(_k4LeaveTimers[_lk]); delete _k4LeaveTimers[_lk]; delete _k4RecentLeaves[_lk]; }
                } catch (e) {}
                console.log(`[K4_WS] 👤 ${msg.userId||'?'} 订阅了项目 ${msg.projectId}${isReconnect?'(续订)':'(新)'}`);
                // 首次加入或重连时才广播通知（离线计时器未超时视为重连，不再广播）
                // 去重窗口 15 秒：只挡 SW/网络的瞬时抖动（原来是 60 秒，导致刷新回来后 1 分钟内不再记「加入协作」）
                var joinKey = msg.projectId + '_' + msg.userId;
                var now = Date.now();
                var recentlyBroadcasted = _k4RecentJoins[joinKey] && (now - _k4RecentJoins[joinKey] < 10000);
                if (!wasSubscribed && !isReconnect && msg.userId && msg.nickname && !recentlyBroadcasted) {
                    _k4RecentJoins[joinKey] = now;
                    k4Broadcast(msg.projectId, {
                        type: 'k4_user_joined', projectId: msg.projectId,
                        user: { id: msg.userId, nickname: msg.nickname, avatar: msg.avatar || '' }
                    });
                }
            }

            // ★ 2026-09-20：用户在作品里点了「保存」→ 协作日志记一条「xxx 保存了作品」
            if (msg.type === 'k4_save_work' && msg.projectId) {
                const _svKey = msg.projectId + '_' + String(ws._k4User ? ws._k4User.id : '');
                const _svNow = Date.now();
                if (!_k4RecentSaves[_svKey] || _svNow - _k4RecentSaves[_svKey] > 8000) {
                    _k4RecentSaves[_svKey] = _svNow;
                    k4Broadcast(msg.projectId, {
                        type: 'k4_save_work', projectId: msg.projectId,
                        user: ws._k4User || null, t: _svNow
                    });
                    console.log('[K4] 💾 ' + ((ws._k4User && ws._k4User.nickname) || '?') + ' 保存了作品 ' + msg.projectId);
                }
            }

            if (msg.type === 'k4_leave' && msg.projectId) {
                const subs = k4Subs.get(msg.projectId);
                if (subs) { subs.delete(ws); if (subs.size === 0) k4Subs.delete(msg.projectId); }
                if (ws._k4Projects) ws._k4Projects = ws._k4Projects.filter(p => p !== msg.projectId);
                // 通知：xxx离开了协作
                // ★ 2026-09-20：这是「关掉某作品的 K4 页面」触发的离开 —— 立刻记，不再延迟等待。
                //   刷新页面不会触发这里（标签页没被关掉），所以刷新不会误记离开。
                if (ws._k4User) {
                    const _lk3 = msg.projectId + '_' + String(ws._k4User.id);
                    if (_k4LeaveTimers[_lk3]) { clearTimeout(_k4LeaveTimers[_lk3]); delete _k4LeaveTimers[_lk3]; }
                    if (!(_k4RecentLeaves[_lk3] && Date.now() - _k4RecentLeaves[_lk3] < 60000)) {
                        _k4RecentLeaves[_lk3] = Date.now();
                        k4Broadcast(msg.projectId, { type: 'k4_user_left', projectId: msg.projectId, user: ws._k4User, t: Date.now() });
                        console.log('[K4] 👋 ' + (ws._k4User.nickname || ws._k4User.id) + ' 离开协作 ' + msg.projectId + '（页面关闭）');
                    }
                }
            }

            if (msg.type === 'k4_message' && msg.projectId && currentUserId) {
                const _punGateK = _activePunishment(currentUserId);
                if (_punGateK) { try { ws.send(JSON.stringify(_punishGatePayload(_punGateK))); } catch(e) {} return; }
                /* ★★ 2026-11-07 规则1：K4 协作消息就是编程猫身份发言，
                   退出编程猫后必须拒（旧包无信号 presence=null 保守放行，不受影响）。 */
                if (!_ccSqAvailable(currentUserId)) {
                    try { ws.send(JSON.stringify({ type: 'k4_msg_denied', reason: 'shequ_logout', msg: '编程猫社区已登出，无法在协作中发言' })); } catch (e) {}
                    console.log('[CC][DENY-k4] uid=' + currentUserId + ' pres=' + _ccSqPresence(String(currentUserId)));
                    return;
                }
                // 通过WS发送Kitten4消息
                /* ★ dev331：消息长度限制 2000 字（与公共频道一致，200→2000） */
                var _k4raw = String(msg.text || '');
                if (_k4raw.length > 2000) _k4raw = _k4raw.slice(0, 2000);
                const _k4m = checkModeration(_k4raw, 'kitten4 WS消息');
                const text = _k4m.masked;
                if (_k4m.moderated) { try { ws.send(JSON.stringify({ type: 'msg_moderated', scope: 'k4' })); } catch(e) {} }
                const image = msg.image || '';
                const block = blockSanitize.cleanBlock(msg.block);   // ★ 2026-09-23 积木消息
                if (!text && !image && !block) return;
                const now = Date.now();
                /* ★★ 2026-11-07 根治 K4 协作聊天「消息变成别人视角/双张徽章」：
                   senderName/senderAvatar 不再信客户端自报（旧包拿着 pickcat 资料发 shequ 脸，
                   服务端照单全收 → 显示成另一个身份）。服务端权威覆盖。 */
                var _k4n = msg.senderName || '', _k4a = msg.senderAvatar || '';
                try {
                    const _ku = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, currentUserId); });
                    if (_ku) {
                        if (_ku.nickname) _k4n = _ku.nickname;
                        if (_ku.avatar) _k4a = _ku.avatar;
                    }
                } catch (e) {}
                const m = {
                    id: now + '_' + Math.random().toString(36).substr(2, 6),
                    projectId: msg.projectId, senderId: currentUserId,
                    senderName: _k4n || ('用户' + currentUserId),
                    senderAvatar: _k4a || '',
                    senderAvatarAlt: _ccAltAvatar(currentUserId, 'shequ'),
                    /* ★ 2026-11-08 K4 同步携带 pickcat 权威资料 */
                    senderPcLevel: undefined, senderPcBadge: undefined,
                    text, origText: msg.text || '', image, time: now,
                    block: block,   // ★ 2026-09-23 积木消息
                    quote: _cleanQuote(msg.quote),
                    expiresAt: now + 24*60*60*1000, recalled: false
                };
                let msgs = k4Read(msg.projectId, 'messages');
                msgs.push(m);
                if (msgs.length > 500) {
                    const removed = msgs.splice(0, msgs.length - 500);
                    removed.forEach(x => { if (x.image) deleteChatImage(x.image); });
                }
                k4Write(msg.projectId, 'messages', msgs);
                k4Broadcast(msg.projectId, { type: 'k4_new_message', projectId: msg.projectId, message: m });
                attachWorkCard(m, 'k4');
                console.log(`[K4_WS] 💬 ${m.senderName} 在项目 ${msg.projectId} 发送了消息`);
            }

            if (msg.type === 'k4_dm' && msg.projectId && currentUserId && msg.toId) {
                const _punGateD = _activePunishment(currentUserId);
                if (_punGateD) { try { ws.send(JSON.stringify(_punishGatePayload(_punGateD))); } catch(e) {} return; }
                /* ★ 2026-11-07 规则1：K4 私聊同样 gate */
                if (!_ccSqAvailable(currentUserId)) {
                    try { ws.send(JSON.stringify({ type: 'k4_msg_denied', reason: 'shequ_logout', msg: '编程猫社区已登出，无法发送私聊' })); } catch (e) {}
                    return;
                }
                /* ★ dev331：消息长度限制 2000 字（K4 私聊，200→2000） */
                var _k4dRaw = String(msg.text || '');
                if (_k4dRaw.length > 2000) _k4dRaw = _k4dRaw.slice(0, 2000);
                const _k4d = checkModeration(_k4dRaw, 'kitten4 WS私聊');
                const text = _k4d.masked;
                if (_k4d.moderated) { try { ws.send(JSON.stringify({ type: 'msg_moderated', scope: 'dm' })); } catch(e) {} }
                const image = msg.image || '';
                if (!text && !image && !blockSanitize.cleanBlock(msg.block)) return;
                const ids = [currentUserId, msg.toId].sort();
                const convKey = ids.join('_');
                const now = Date.now();
                // ★ 2026-11-01 CC 层：DM 也支持 pickcat 脸发送（验签同公共频道）
                let _dmName = msg.fromName || '用户'+currentUserId, _dmAvatar = msg.fromAvatar || '', _dmProvider = 'shequ';
                if (msg.senderProvider === 'pickcat') {
                    const pa = (msg.pcAssertion ? _ccVerifyPAssert(msg.pcAssertion) : ws._pcAssert);
                    if (!pa || String(pa.ccUid) !== String(currentUserId)) {
                        try { ws.send(JSON.stringify({ type: 'pc_denied', reason: 'no_pickcat_identity' })); } catch(e) {}
                        return;
                    }
                    /* ★★ 2026-11-07 R1/R2：pickcat 身份发言守卫（与 shequ 侧对称）。
                       退出 pickcat 登录即视为取消 pickcat 关联：即使 12h 签名令牌
                       未过期也一律拒发，并回推最新 caps 供前端即时更新展示。 */
                    if (!_ccPcAvailable(String(currentUserId))) {
                        try { ws.send(JSON.stringify({ type: 'pc_denied', reason: 'pickcat_logout', msg: 'PICKCAT 已退出登录，无法以该身份发言，请重新登录 PICKCAT', caps: _ccCapsOf(String(currentUserId), null) })); } catch(e) {}
                        return;
                    }
                    const users0 = _readUsersCached();
                    const u0 = users0.find(x => _ccUidEq(x.id, currentUserId));
                    if (u0 && u0.pc) { _dmAvatar = u0.pc.avatar; }
                    /* ★★ 2026-11-07 R3 昵称规则（用户定义）：
                         · 只关联 pickcat（或 shequ 已退出登录）→ 显示 pickcat 昵称
                         · 双关联 / 只关联 shequ → 显示编程猫社区昵称
                       users.json 的 u.nickname 就是社区昵称位（2026-11-04 已硬规则
                       pickcat 上报的资料绝不写这一槽），u.pc.nickname 是 pickcat 昵称。
                       头像仍跟发言身份（pickcat 脸 = pickcat 头像，配合双头像展示）。 */
                    var _sqNickNow = (ws._sqAlive !== false && _ccSqAvailable(String(currentUserId))) ? ((u0 && u0.nickname) || '') : '';
                    var _pcNick = (u0 && u0.pc && u0.pc.nickname) || '';
                    _dmName = _sqNickNow || _pcNick || ('用户' + currentUserId);
                    _dmProvider = 'pickcat';
                }
                const m = {
                    id: now + '_' + Math.random().toString(36).substr(2, 6),
                    projectId: msg.projectId, convKey,
                    fromId: currentUserId, fromName: _dmName,
                    fromAvatar: _dmAvatar, toId: msg.toId,
                    senderProvider: _dmProvider,
                    fromAvatarAlt: _ccAltAvatar(currentUserId, _dmProvider),
                    text, origText: msg.text || '', image, time: now,
                    block: blockSanitize.cleanBlock(msg.block),   // ★ 2026-09-23 积木消息（K4 私聊）
                    quote: _cleanQuote(msg.quote),
                    expiresAt: now + 24*60*60*1000, recalled: false
                };
                let dms = k4Read(msg.projectId, 'dm_' + convKey);
                dms.push(m);
                if (dms.length > 500) {
                    const removed = dms.splice(0, dms.length - 500);
                    removed.forEach(x => { if (x.image) deleteChatImage(x.image); });
                }
                k4Write(msg.projectId, 'dm_' + convKey, dms);
                const dmPayload = { type: 'k4_new_dm', projectId: msg.projectId, message: m };
                // 广播给所有订阅此项目的人（客户端按convKey过滤）
                k4Broadcast(msg.projectId, dmPayload);
                attachWorkCard(m, 'dm');
                // 直发接收者：若接收者未订阅该项目（如停在社区页/未打开协作页），广播无法触达，
                // 必须直发，否则对方"收不到"私聊。与 recall 请求/响应 直发逻辑一致。
                try {
                    const targetWs = clients.get(String(msg.toId));
                    const subs = k4Subs.get(msg.projectId);
                    if (targetWs && targetWs.readyState === 1 && (!subs || !subs.has(targetWs))) {
                        targetWs.send(JSON.stringify(dmPayload));
                    }
                } catch(e) {}
                console.log(`[K4_WS] 💌 ${m.fromName} 发了私信给 ${msg.toId}`);
            }

            if (msg.type === 'k4_recall' && msg.projectId && currentUserId && msg.msgId) {
                let msgs = k4Read(msg.projectId, 'messages');
                let found = false;
                let recalledImage = '';
                msgs.forEach(m => {
                    if (m.id === msg.msgId && m.senderId === currentUserId) {
                        recalledImage = m.image || '';
                        m.recalled = true;
                        found = true;
                    }
                });
                if (found) {
                    if (recalledImage) deleteChatImage(recalledImage);
                    k4Write(msg.projectId, 'messages', msgs);
                    k4Broadcast(msg.projectId, { type: 'k4_msg_recalled', projectId: msg.projectId, msgId: msg.msgId });
                }
            }

            // ===== 唤回协作者请求/响应（直接广播，无需持久化）=====
            if (msg.type === 'k4_recall_request' && msg.projectId) {
                const recallPayload = { type: 'k4_recall_request', projectId: msg.projectId, fromId: msg.fromId, fromName: msg.fromName, toId: msg.toId, url: msg.url, workName: msg.workName };
                // 1) 广播给项目订阅者（Kitten4 页面）
                k4Broadcast(msg.projectId, recallPayload);
                // 2) 直接发送给目标用户（即使目标在社区页面，也可能在线但未订阅项目）
                const targetWs = clients.get(String(msg.toId));
                if (targetWs && targetWs.readyState === 1) {
                    try { targetWs.send(JSON.stringify(recallPayload)); } catch(e) {}
                }
            }
            if (msg.type === 'k4_recall_response' && msg.projectId) {
                const responsePayload = { type: 'k4_recall_response', projectId: msg.projectId, fromId: msg.fromId, fromName: msg.fromName, toId: msg.toId, accepted: msg.accepted };
                k4Broadcast(msg.projectId, responsePayload);
                const targetWs2 = clients.get(String(msg.toId));
                if (targetWs2 && targetWs2.readyState === 1) {
                    try { targetWs2.send(JSON.stringify(responsePayload)); } catch(e) {}
                }
            }

        } catch(e) {
            console.error('[CM_WS] 消息处理错误:', e.message);
        }
    });

    ws.on('close', (code, reason) => {
        if (ws._ip) _decIp(ws._ip);
        console.log(`[CM_WS] ${new Date().toISOString().slice(11,19)} 客户端断开: ${ws._ip || '?'} code=${code || ''} (总=${wss.clients.size}, 该IP=${ipConns.get(ws._ip) || 0})`);
        if (currentUserId) {
            clients.delete(currentUserId);
            // 延迟 10 秒再清理所有状态，防止网络抖动 / SW 重启导致的反复横跳
            if (_offlineTimers[currentUserId]) clearTimeout(_offlineTimers[currentUserId]);
            _offlineTimers[currentUserId] = setTimeout(function() {
                _setOffline(currentUserId);
                // ★ 2026-09-20：确认真的离线之前，把他订阅过的项目逐个广播「离开协作」——
                //   原来只是悄悄取消订阅，所以协作操作日志里永远看不到「xxx 离开协作」。
                try {
                    const leftIds = [];
                    k4Subs.forEach((subs, pid) => { if (subs.has(ws)) leftIds.push(pid); });
                    if (ws._k4User && leftIds.length) {
                        const _u = ws._k4User;
                        leftIds.forEach(function (pid) { _k4ScheduleLeave(pid, _u, false); });
                    }
                } catch (e) {}
                // 同时清理 Kitten4 项目订阅
                k4Subs.forEach((subs, pid) => {
                    if (subs.has(ws)) { subs.delete(ws); if (subs.size === 0) k4Subs.delete(pid); }
                });
                delete _offlineTimers[currentUserId];
                console.log(`[CM_WS] 🔴 ${currentUserId} 离线（10秒确认，含K4取消订阅）`);
            }, 10000);
        } else {
            // 没有 userId 的 WS 断开，直接清理 K4 订阅
            k4Subs.forEach((subs, pid) => {
                if (subs.has(ws)) { subs.delete(ws); if (subs.size === 0) k4Subs.delete(pid); }
            });
        }
    });

    ws.on('error', () => {});
});

function _setOffline(userId) {
    _seenMap.delete(userId);
    const users = _readUsersCached();
    const u = users.find(x => x.id === userId);
    if (u) { u.online = false; _writeUsersDeferred(users); }
    _broadcastOnline();
}

let _onlineBroadcastTimer = null;
function _broadcastOnline() {
    if (_onlineBroadcastTimer) return;
    _onlineBroadcastTimer = setTimeout(function() {
        _onlineBroadcastTimer = null;
        _broadcastOnlineNow();
    }, 50);
}
function _broadcastOnlineNow() {
    const users = _readUsersCached();
    const now = Date.now();
    // 在线判定与 30s 清理任务保持同一数据源：_seenMap（心跳刷新）优先，回退 u.lastActive。
    // 之前用 u.lastActive 判定，但心跳不写盘、lastActive 只在连接时刷新 → 连接满2分钟的用户
    // 会从广播里消失（但清理任务认为他还活着），造成在线列表反复横跳。
    const online = users.filter(u => u.online && (now - (_seenMap.get(u.id) || u.lastActive || 0)) < 120000);
    /* ★★★★★ dev310：WS 在线广播也带上【三 id】（编程猫 uid / pickcat uuid / ccUid）。
       头像菜单的数据源是 WS 在线名单（只带 id/nickname/avatar），
       所以点开用户卡片时「编程猫」「pickcat」两行是空的，只有 CodeChat 行有值。
       现在广播里就带三 id ⇒ 菜单打开即显示正确值，不必再逐个补全。 */
    const _um = _ccReadUidMap();
    function _pcUuidOf(ccUid) {
        try {
            const pcs = _ccIdentitiesOf(ccUid);
            if (pcs && pcs.length && pcs[0].pid) return pcs[0].pid;
        } catch (e) {}
        for (const k of Object.keys(_um || {})) {
            if (k.indexOf('pc:') === 0 && String(_um[k]) === String(ccUid)) return k.slice(3);
        }
        return null;
    }
    // 确保每个用户都有完整数据
    const result = _ccDedupeUserViews(online.map(u => ({
        id: u.id,
        nickname: u.nickname || '',
        avatar: u.avatar || '',
        level: u.level || 0,
        online: true,
        lastActive: u.lastActive || 0,
        status: u.status || 'online',
        projectId: u.projectId || '',
        // ★ 2026-11-01 CC 层附加字段：pickcat 侧资料（列表双头像用）。旧客户端 JSON.parse 自动忽略。
        pc: u.pc || null,
        // ★ 2026-11-02：旧客户端「主页链接 / 头像补全」要用编程猫 uid
        legacyUid: _ccLegacyOf(u.id) || null,
        // ★ dev310：头像菜单的三行 id
        bcmId: _ccLegacyOf(u.id) || null,
        pcUuid: _pcUuidOf(u.id),
        ccUid: String(u.id)
    })));
    try { console.log('[BCAST] n=' + result.length + ' [' + result.map(function(u){return u.id+':'+u.status;}).join(',') + ']'); } catch(e) {}
    // ★ 2026-11-02 CC 层修复：以前这里 _broadcast(data) 把 ccUid 原样发给所有人 →
    //   旧客户端（含商店 2.6.7）视角里同一个人出现两次（ccUid + 编程猫 uid），
    //   表现为「在线列表 / 私聊会话全部重复」。现在按每个连接的视角翻译。
    clients.forEach(function (ws) {
        try {
            if (ws.readyState !== 1) return;
            ws.send(JSON.stringify({ type: 'online_users', users: _ccViewForClient(result, ws), count: result.length }));
        } catch (e) {}
    });
}

// ★ 2026-11-02 CC 层修复辅助：把用户列表按「该连接所属客户端的视角」翻译 id。
//   ws._clientViewUid 有值 = 这端只认编程猫 uid（商店 2.6.7 / 未升级的旧包）。
//   双向都翻：旧包看到的是编程猫 uid，新包看到的是 ccUid；两种情况都塞一个 ccUid 供新包查表。
function _ccViewForClient(list, ws) {
    const _leg = ws && ws._clientViewUid ? String(ws._clientViewUid) : '';
    if (!_leg) return list;
    return list.map(function (u) {
        const leg = _ccLegacyOf(u.id);
        if (!leg) return u;   // 纯 pickcat 账号没有编程猫 uid，保持 ccUid
        return Object.assign({}, u, { id: String(leg), ccUid: String(u.id) });
    });
}

// ★ 2026-11-02 CC 层修复辅助：同一个人的两条记录（ccUid 行 + 编程猫 uid 幽灵行）
//   在同一次广播里只留一条（优先有在线心跳/资料更全的那条）。
function _ccDedupeUserViews(list) {
    const seen = new Map();
    const out = [];
    /* ★★★★★ dev304【去重必须用【别名表】归一，不能只用 _ccNormalizeUid】
       实测 users.json 里【同一个人有两个 ccUid】：
         ccUid=9140766857 nick=尖端放火
         ccUid=9647484707 nick=尖端放火
       而 uidmap 里 cc:9140766857 → 9647484707 正是把两者连起来的边。
       旧代码用 _ccNormalizeUid(u.id) 去重 —— 但 u.id 已经是 ccUid，
       _ccNormalizeUid 对 9 开头 10 位数直接原样返回 ⇒ 两个 ccUid 不相等
       ⇒ 去重失败 ⇒ 用户列表出现重复 ⇒ 消息被算成不同人的私聊
       ⇒ 公共频道消息被塞进「重复用户」的私聊会话。

       修法：先按【别名表】把 id 归一到「最终 ccUid」，再按它去重。 */
    const _um = _ccReadUidMap();
    function _canonDeep(id) {
        let k = String(id || '');
        if (!k) return '';
        /* 最多跟 5 跳，防止环 */
        for (let i = 0; i < 5; i++) {
            const nx = _um['cc:' + k];
            if (!nx || String(nx) === k) break;
            k = String(nx);
        }
        return k;
    }
    for (let i = 0; i < list.length; i++) {
        const u = list[i];
        const cc = _canonDeep(u.id);
        const prev = seen.get(cc);
        if (!prev) { seen.set(cc, u); out.push(u); continue; }
        // 合并：资料字段谁有值用谁的
        ['nickname', 'avatar', 'status', 'projectId', 'pc'].forEach(function (f) {
            if ((!prev[f] || (f === 'nickname' && String(prev[f]).indexOf('用户') === 0)) && u[f]) prev[f] = u[f];
        });
        if (!prev.level && u.level) prev.level = u.level;
        if ((u.lastActive || 0) > (prev.lastActive || 0)) prev.lastActive = u.lastActive;
        /* ★ 合并后：id 也统一成归一后的那个，客户端不会看到两个 id */
        try { prev.id = cc; } catch (e) {}
    }
    return out;
}

// ★ 2026-09-12：每分钟强制广播一次在线列表（服务端无变化也发），让各端面板自己收敛，
//   避免某端漏掉一次广播后就一直显示旧状态（用户反馈的“状态延迟/不匹配”）。
setInterval(function () { try { _broadcastOnlineNow(); } catch (e) {} }, 60000);

function _broadcast(msg) {
    if (typeof msg === 'object') msg = JSON.stringify(msg);
    clients.forEach((ws) => {
        try { if (ws.readyState === 1) ws.send(msg); } catch(e) {}
    });
}

// 心跳清理（每30秒，清除超时用户）
setInterval(() => {
    const users = _readUsersCached() || [];
    const now = Date.now();
    let changed = false;
    users.forEach(u => {
        if (u.online && (now - (_seenMap.get(u.id) || u.lastActive || 0)) > 120000) {
            u.online = false;
            clients.delete(u.id);
            changed = true;
        }
    });
    const _seenCut = now - 120000;
    _seenMap.forEach((t, id) => { if (t < _seenCut) _seenMap.delete(id); });
    // ★ 2026-09-13：走内存权威副本 + 防抖落盘（旧实现拿盘快照回写，会丢掉未落盘的新改动）
    if (changed) { _writeUsersDeferred(users); _broadcastOnline(); }
    // 清理 K4 加入广播去重记录（保留60秒内）
    const k4Now = Date.now();
    Object.keys(_k4RecentJoins).forEach(function(k) {
        if (k4Now - _k4RecentJoins[k] > 15000) delete _k4RecentJoins[k];
    });
    Object.keys(_k4RecentLeaves).forEach(function(k) {
        if (k4Now - _k4RecentLeaves[k] > 60000) delete _k4RecentLeaves[k];
    });
}, 30000);

// ===== 定时任务：分享链接过期预警 + 周五 18:00 周报 =====
// (c) 分享链接即将过期扫描（每小时一次，提前 24h 提醒作者，去重避免重复）
function scanShareJoinExpiry() {
    try {
        const list = readData('share_joins');
        if (!Array.isArray(list)) return;
        const now = Date.now();
        const NOTIFY_BEFORE = 24 * 3600 * 1000;
        let changed = false;
        list.forEach(function(r) {
            if (!r || r.revoked || r.expiryNotified) return;
            if (typeof r.expiresAt !== 'number') return;
            const remain = r.expiresAt - now;
            if (remain > 0 && remain <= NOTIFY_BEFORE) {
                r.expiryNotified = true;
                changed = true;
                try {
                    sendEmailToUser(r.authorId,
                        '【CodeChat】分享链接《' + (r.workName || '作品') + '》即将过期',
                        function(rc, s) {
                            return renderShareJoinEventEmailHtml({ name: rc.name, type: 'expiring', workName: r.workName || '作品', usedCount: r.usedCount, maxCount: r.maxCount, expiresAt: r.expiresAt, projectLink: s + '/recruit/' + r.postId, siteUrl: s });
                        }, 'notify'
                    ).then(function(){ console.log('[SHARE-JOIN] 过期预警邮件已发送 post=' + r.postId); })
                     .catch(function(e){ console.log('[SHARE-JOIN] 过期预警邮件失败:', e.message); });
                } catch (e) {}
            }
        });
        if (changed) writeData('share_joins', list);
    } catch (e) { console.log('[SHARE-JOIN] 过期扫描异常:', e.message); }
}

// 聚合某作者本周（周一 00:00 ~ 下周一 00:00）的招募帖评论与点赞
function buildWeeklyDigestForAuthor(authorId, weekStart, weekEnd) {
    let totalLikes = 0, totalComments = 0;
    const comments = [];
    try {
        const files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
        files.forEach(function(f) {
            let p; try { p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf-8')); } catch (e) { return; }
            if (!p || !_ccUidEq(p.authorId, authorId)) return;
            const lh = Array.isArray(p.likeHistory) ? p.likeHistory : [];
            lh.forEach(function(l) { if (l.at >= weekStart && l.at <= weekEnd) totalLikes++; });
            const cs = Array.isArray(p.comments) ? p.comments : [];
            cs.forEach(function(c) {
                if (c.createdAt >= weekStart && c.createdAt <= weekEnd && !_ccUidEq(c.uid, authorId)) {
                    totalComments++;
                    comments.push({ date: c.date || '', nickname: c.nickname || '匿名', text: c.text || '', workName: p.workName || '作品', postId: p.id, postLink: _siteBase() + '/recruit/' + p.id });
                }
            });
        });
    } catch (e) {}
    return { totalLikes: totalLikes, totalComments: totalComments, comments: comments };
}

// 尽力而为获取编程猫作品赞（受限于无服务端 Cookie，需用户已在 users 中存 codemaoCookie）
async function fetchCodemaoWeeklyLikesBestEffort(authorId) {
    try {
        const users = readData('users') || [];
        const u = users.find(function(x) { return _ccUidEq(x.id, authorId); });
        const cookie = u && u.codemaoCookie ? u.codemaoCookie : '';
        if (!cookie) return { ok: false, count: 0, note: '未绑定编程猫账号，无法统计编程猫作品赞（可在扩展中登录编程猫后统计）' };
        const ctrl = new AbortController();
        const tid = setTimeout(function() { ctrl.abort(); }, 3000);
        const r = await fetch('https://codemao.lambdark.com/user/message-record', {
            headers: { 'User-Agent': 'Mozilla/5.0', 'Cookie': cookie, 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
            signal: ctrl.signal
        });
        clearTimeout(tid);
        const j = await r.json().catch(function() { return null; });
        let cnt = 0;
        if (j) {
            if (typeof j.likeCount === 'number') cnt = j.likeCount;
            else if (j.data && typeof j.data.likeCount === 'number') cnt = j.data.likeCount;
            else if (Array.isArray(j.data)) cnt = j.data.length;
        }
        return { ok: true, count: cnt, note: '' };
    } catch (e) {
        return { ok: false, count: 0, note: '编程猫作品赞获取失败：' + e.message };
    }
}

// 发送所有作者的本周互动周报
async function sendWeeklyDigests() {
    const now = new Date();
    const day = now.getDay(); // 0=周日 .. 6=周六
    const mondayOffset = (day === 0 ? -6 : 1 - day);
    const weekStart = new Date(now.getFullYear(), now.getMonth(), now.getDate() + mondayOffset, 0, 0, 0, 0).getTime();
    const weekEnd = weekStart + 7 * 24 * 3600 * 1000;
    const pad2 = function(n) { return String(n).padStart(2, '0'); };
    const fmt = function(ts) { const d = new Date(ts); return d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate()); };
    const weekRange = fmt(weekStart) + ' ~ ' + fmt(weekEnd);
    const files = fs.readdirSync(RECRUIT_DIR).filter(f => f.endsWith('.json'));
    const authors = {};
    files.forEach(function(f) {
        try { const p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf-8')); if (p && p.authorId) authors[String(p.authorId)] = true; } catch (e) {}
    });
    const authorIds = Object.keys(authors);
    console.log('[WEEKLY] 周报发送开始，作者数=' + authorIds.length + ' 区间=' + weekRange);
    for (let i = 0; i < authorIds.length; i++) {
        const aid = authorIds[i];
        const agg = buildWeeklyDigestForAuthor(aid, weekStart, weekEnd);
        const cm = await fetchCodemaoWeeklyLikesBestEffort(aid);
        const totalLikes = agg.totalLikes + (cm.ok ? cm.count : 0);
        if (totalLikes === 0 && agg.totalComments === 0) continue; // 无互动则不打扰
        try {
            await sendEmailToUser(aid,
                '【CodeChat】你的本周互动周报（' + weekRange + '）',
                function(r, s) {
                    return renderWeeklyDigestEmailHtml({
                        name: r.name, weekRange: weekRange,
                        totalLikes: totalLikes, totalComments: agg.totalComments,
                        codemaoLikes: cm.ok ? cm.count : 0,
                        codemaoNote: cm.note || '',
                        comments: agg.comments, siteUrl: s
                    });
                }, 'notify'
            );
            console.log('[WEEKLY] 周报已发送 author=' + aid);
        } catch (e) { console.log('[WEEKLY] 周报发送失败 author=' + aid + ':', e.message); }
    }
    console.log('[WEEKLY] 周报发送完成');
}

let _lastWeeklyKey = '';
// 周五 18:00 触发（每分钟检查，命中即发，5 分钟宽限窗口避免定时器漂移漏发）
function scheduleWeeklyDigest() {
    setInterval(function() {
        const now = new Date();
        if (now.getDay() !== 5) return;            // 仅周五
        if (now.getHours() !== 18) return;         // 18 点
        if (now.getMinutes() >= 5) return;          // 5 分钟宽限
        const key = now.getFullYear() + '-' + (now.getMonth() + 1) + '-' + now.getDate();
        if (_lastWeeklyKey === key) return;         // 本周已发，去重
        _lastWeeklyKey = key;
        sendWeeklyDigests().catch(function(e) { console.log('[WEEKLY] 异常:', e.message); });
    }, 60 * 1000);
}

// ===== 初始化邮件子系统 =====
_initMailConfigWatch();  // 启动配置热重载监听

// ===== 全局错误处理：避免泄露服务器路径/堆栈 =====
app.use(function (err, req, res, next) {
    if (err && err.type === 'entity.parse.failed') {
        return res.status(400).json({ success: false, msg: '请求体格式错误' });
    }
    if (res.headersSent) return next(err);
    console.error('[CM_ERR] ' + ((err && err.message) || 'unknown') + ' URL=' + req.originalUrl);
    return res.status(500).json({ success: false, msg: '服务器内部错误' });
});

// ===================== 我的积木（云积木库 + 积木分享码） 2026-09-25 =====================
// 存储：DATA_DIR/myb/<uid>.json（每用户一份 JSON，与消息存储同风格）
//       myb_share.json（分享码列表，一条 = 一枚分享码，内含快照）
// 鉴权：只认签名会话票据（扩展拿编程猫 cookie 换来的 codechat_token）→ uid；未登录一律 401。
var MYB_DIR = path.join(DATA_DIR, 'myb');
var MYB_PV_DIR = path.join(DATA_DIR, 'myb_pv');          // ★ B 方案：渲染预览的共享存档（内容去重）
var zlib = require('zlib');
var MYB_QUOTA = 5 * 1024 * 1024;              // 每用户云积木容量 5MB（只计 xml+vars）
var MYB_MAX_ITEMS = 300;                      // 单用户最多 300 段（防滥用）
var MYB_NAME_MAX = 40;
var MYB_SHARE_MAX_USES = 50;
var MYB_SHARE_MIN_HOURS = 24;
var MYB_SHARE_MAX_HOURS = 24 * 30;            // 最长 30 天
var MYB_SHARE_ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';   // 去掉易混的 I O 0 1

function _mybMkdir() { try { if (!fs.existsSync(MYB_DIR)) fs.mkdirSync(MYB_DIR, { recursive: true }); } catch (e) {} }
function _mybPath(uid) { return path.join(MYB_DIR, safeFile(String(uid)) + '.json'); }
function _mybRead(uid) {
    _mybMkdir();
    try {
        var d = JSON.parse(fs.readFileSync(_mybPath(uid), 'utf8'));
        if (!d || !Array.isArray(d.blocks)) return { uid: String(uid), blocks: [], updatedAt: 0 };
        d.blocks = d.blocks.filter(function (b) { return b && b.id; });
        return d;
    } catch (e) { return { uid: String(uid), blocks: [], updatedAt: 0 }; }
}
function _mybWrite(uid, doc) {
    _mybMkdir();
    doc = doc || { blocks: [] };
    doc.uid = String(uid);
    doc.updatedAt = Date.now();
    fs.writeFileSync(_mybPath(uid), JSON.stringify(doc, null, 2), 'utf8');
}
function _mybUsed(doc) {
    var t = 0;
    (doc.blocks || []).forEach(function (b) { t += Number(b.bytes) || 0; });
    return t;
}
// 写接口强鉴权：只认签名票据，不认明文 uid
function _mybUid(req) {
    try {
        var t = _readAuthToken(req);
        // ★ CC 层 v2：旧票据里的 shequ uid → 归一 ccUid（数据已迁移到 ccUid 文件，防分裂）
        if (t) { var s = _verifySession(t); if (s && s.uid) return _ccNormalizeUid(String(s.uid)); }
    } catch (e) {}
    return null;
}
function _mybBlockBytes(cb) {
    return Buffer.byteLength(String(cb.html || ''), 'utf8') +
        Buffer.byteLength(String(cb.css || ''), 'utf8') +
        Buffer.byteLength(String(cb.xml || ''), 'utf8') +
        Buffer.byteLength(JSON.stringify(cb.vars || []), 'utf8');
}
// ★ B 方案（2026-09-25）：用户库里**只存 xml + vars**（真源，几百字节）；
//   渲染预览是**派生数据**，按内容 sha1 去重存在共享池（gzip 压缩），多个用户/多份副本共用一份。
function _mybPayloadBytes(xml, vars) {
    return Buffer.byteLength(String(xml || ''), 'utf8') + Buffer.byteLength(JSON.stringify(vars || []), 'utf8');
}
// 领取/复制时只认 xml（已经没有 html 了）：轻量合法性检查
function _mybXmlOk(raw) {
    var s = String(raw || '').trim();
    if (!s) return false;
    if (!/^<xml[\s>]/i.test(s) && !/^<block[\s>]/i.test(s)) return false;
    if (/<!DOCTYPE|<!ENTITY|<script|<iframe|javascript:|<\?xml-stylesheet/i.test(s)) return false;
    return s.length <= 200000;
}
function _mybMkdirPv() { try { if (!fs.existsSync(MYB_PV_DIR)) fs.mkdirSync(MYB_PV_DIR, { recursive: true }); } catch (e) {} }
function _mybPvPath(h) { return path.join(MYB_PV_DIR, safeFile(String(h)) + '.json'); }
function _mybPvPath(h) { return path.join(MYB_PV_DIR, safeFile(String(h)) + '.json'); }
/* ★ 2026-10-18：渲染产物里的类名 / 元素 id 是渲染器**每次现生成**的
   （ccb950018 / ccI3990906300 —— 递增计数器 + Blockly 随机 id）。
   ⇒ 同一份积木两次渲染出来的 HTML **逐字节不同**（长度都一样，只是编号不同）。
   共享池靠内容 sha1 做去重，不先把编号稳定化 ⇒ 同一个 bcmp 每渲染一次就多存一份副本，
   池子无限长、用户存储空间也被重复计（用户明确要求算进他的空间，重复计就是乱收费）。
   做法：按**首次出现顺序**重编号为 ccb1..ccbN / ccI1..ccIN（html 与 css 共用同一张映射表，
   保证 class 与 CSS 选择器、id 与 url(#id) 引用仍一一对应）。 */
function _pvStabilize(html, css) {
    try {
        var joined = String(html == null ? '' : html) + '\u0001' + String(css == null ? '' : css);
        var map = {}, nb = 0, ni = 0;
        var out = joined.replace(/ccb(\d+)\b|ccI(\d+)\b/g, function (m) {
            if (m.charAt(2) === 'b') { if (!(m in map)) map[m] = 'ccb' + (++nb); return map[m]; }
            if (!(m in map)) map[m] = 'ccI' + (++ni);
            return map[m];
        });
        var parts = out.split('\u0001');
        return { html: parts[0], css: parts[1] || '' };
    } catch (e) {
        return { html: String(html == null ? '' : html), css: String(css == null ? '' : css) };
    }
}

// 把渲染图（html/css/w/h）写进共享池，返回 sha1 短 hash
function _mybPvPut(block) {
    try {
        var b = block || {};
        if (!b.html) return '';
        var st = _pvStabilize(b.html, b.css);
        var payload = JSON.stringify({ h: st.html, c: st.css, w: Number(b.w) || 0, hh: Number(b.h) || 0 });
        var h = crypto.createHash('sha1').update(payload).digest('hex').slice(0, 32);
        _mybMkdirPv();
        var f = _mybPvPath(h);
        if (!fs.existsSync(f)) {
            var gz = zlib.gzipSync(Buffer.from(payload, 'utf8'), { level: 9 });
            fs.writeFileSync(f, JSON.stringify({ z: gz.toString('base64'), raw: payload.length, at: Date.now() }), 'utf8');
        }
        return h;
    } catch (e) { return ''; }
}
/* ★★ 2026-10-18（用户要求）渲染产物要算进**发布者**的账号存储空间。
   原话：「这个积木渲染出来的 HTML 数据是存在我们服务器上的嘛。如果是存在我们服务器上的话，
   要算在那个用户的存储空间里面的啊，记住。」
   背景：pv 是内容去重的共享池（同内容多人引用只有一份），所以：
     - 存储占用＝文件**实际大小**，但**只记一次**（首任引用者）；
     - 用引用计数（_usPvRefs 存进 user_storage.json 的 _pvRefs）来保证「还有别人引用就不销账」；
     - 最后一个人不再引用 → 销账（与 _usRemove 同语义：删文件即销账）。
   计费口径用 gzip 后的真实落盘大小（与 du 一致），不是解压后的 raw。 */
function _usPvTake(uid, hash) {
    try {
        if (!uid || !hash) return;
        var f = _mybPvPath(hash);
        if (!fs.existsSync(f)) return;
        var d = _usAll();
        if (!d._pvRefs) d._pvRefs = {};
        var refs = d._pvRefs[hash] || { uids: [], b: 0, owner: '' };
        if (refs.uids.indexOf(String(uid)) < 0) {
            refs.uids.push(String(uid));
            if (!refs.b) { try { refs.b = fs.statSync(f).size; } catch (e) {} }
            if (!refs.owner) refs.owner = String(uid);
            d._pvRefs[hash] = refs;
            _usSave(d);
            /* 只给「首任引用者」记账：共享池同内容只有一份文件，重复记会多算空间 */
            if (refs.owner === String(uid)) _usAdd(String(uid), f, '积木渲染图');
        }
    } catch (e) {}
}
function _usPvRelease(hash) {
    try {
        if (!hash) return;
        var d = _usAll();
        if (!d._pvRefs || !d._pvRefs[hash]) return;
        var refs = d._pvRefs[hash];
        var owner = String(refs.owner || '');
        delete d._pvRefs[hash];
        _usSave(d);
        if (owner) {
            var f = _mybPvPath(hash);
            /* 文件已不存在（GC 删掉了）→ 销账；账本里 key 是绝对路径，_usRemove 按路径删 */
            if (!fs.existsSync(f)) { try { _usRemove(f); } catch (e) {} }
        }
    } catch (e) {}
}

// 取回（base64 gzip），交给客户端 DecompressionStream 解压渲染
function _mybPvGet(h) {
    try {
        if (!h) return null;
        var f = _mybPvPath(h);
        if (!fs.existsSync(f)) return null;
        var j = JSON.parse(fs.readFileSync(f, 'utf8'));
        return (j && j.z) ? j.z : null;
    } catch (e) { return null; }
}
// 谁还在引用这个 hash？没有任何条目引用且超过 6 小时 → 删（防止共享池无限增长）
function scanMybPvGc() {
    try {
        _mybMkdirPv();
        var refs = {};
        var files = [];
        try { files = fs.readdirSync(MYB_DIR).filter(function (f) { return /\.json$/.test(f); }); } catch (e) {}
        files.forEach(function (f) {
            try {
                var d = JSON.parse(fs.readFileSync(path.join(MYB_DIR, f), 'utf8'));
                (d.blocks || []).forEach(function (b) { if (b && b.pv) refs[b.pv] = 1; });
            } catch (e) {}
        });
        try {
            var l = readData('myb_share');
            if (Array.isArray(l)) l.forEach(function (r) { if (r && r.snapshot && r.snapshot.pv) refs[r.snapshot.pv] = 1; });
        } catch (e) {}
        // ★ 2026-09-25：开源积木帖子的 pv 也算引用（否则帖子缩略图 6 小时后被回收）
        try {
            var ob = [];
            try { ob = fs.readdirSync(OSB_DIR).filter(function (f) { return /\.json$/.test(f) && f.charAt(0) !== '_'; }); } catch (e) {}
            ob.forEach(function (f) {
                try {
                    var p = JSON.parse(fs.readFileSync(path.join(OSB_DIR, f), 'utf8'));
                    if (p && p.pv) refs[p.pv] = 1;
                } catch (e) {}
            });
        } catch (e) {}
        var pvFiles = [];
        try { pvFiles = fs.readdirSync(MYB_PV_DIR).filter(function (f) { return /\.json$/.test(f); }); } catch (e) {}
        var now = Date.now(), removed = 0;
        pvFiles.forEach(function (f) {
            var h = f.replace(/\.json$/, '');
            if (refs[h]) return;
            var fp = path.join(MYB_PV_DIR, f);
            try {
                var st = fs.statSync(fp);
                if (now - st.mtimeMs > 6 * 3600 * 1000) {
                    fs.unlinkSync(fp); removed++;
                    /* ★ 2026-10-18：文件真删了 → 发布者的存储账本同步销账 */
                    try { _usPvRelease(h); } catch (e) {}
                }
            } catch (e) {}
        });
        if (removed) console.log('[MYB] 预览存档回收 ' + removed + ' 份');
    } catch (e) { console.log('[MYB] 预览回收异常:', e.message); }
}
function _mybCleanName(n, fallback) {
    var s = String(n == null ? '' : n).replace(/[\u0000-\u001f<>"']/g, ' ').replace(/\s+/g, ' ').trim();
    if (!s) s = String(fallback || '未命名积木段');
    return s.slice(0, MYB_NAME_MAX);
}
function _mybNewId() { return 'mb_' + Date.now().toString(36) + '_' + crypto.randomBytes(4).toString('hex'); }
function _mybCleanSource(s) {
    s = s || {};
    var out = { kind: (String(s.kind) === 'other' ? 'other' : 'self') };
    out.projectId = String(s.projectId || '').slice(0, 32).replace(/[^0-9A-Za-z_-]/g, '');
    out.projectName = String(s.projectName || '').slice(0, 60).replace(/[\u0000-\u001f<>"']/g, '');
    out.projectThumb = /^https:\/\//.test(String(s.projectThumb || '')) ? String(s.projectThumb).slice(0, 500) : '';
    out.uid = String(s.uid || '').slice(0, 32);
    out.nickname = String(s.nickname || '').slice(0, 40).replace(/[\u0000-\u001f<>"']/g, '');
    out.avatar = /^https:\/\//.test(String(s.avatar || '')) ? String(s.avatar).slice(0, 500) : '';
    return out;
}
function _mybUserName(uid) {
    try {
        var us = readData('users');
        var u = Array.isArray(us) ? us.find(function (x) { return x && _ccUidEq(x.id, uid); }) : null;   // ★ CC 层 v2
        if (u) return { nickname: u.nickname || ('用户' + uid), avatar: u.avatar || '' };
    } catch (e) {}
    return { nickname: '用户' + uid, avatar: '' };
}
// 把清洗过的 block 组装成一条库内记录（★ B 方案：只留 xml+vars，预览存共享池）
function _mybItem(name, cb, source) {
    var pv = _mybPvPut({ html: cb.html, css: cb.css, w: cb.w, h: cb.h });
    return {
        id: _mybNewId(),
        name: _mybCleanName(name, ''),
        xml: cb.xml,
        vars: cb.vars || [],
        w: Number(cb.w) || 0,
        h: Number(cb.h) || 0,
        pv: pv,
        source: _mybCleanSource(source),
        bytes: _mybPayloadBytes(cb.xml, cb.vars),
        shareCode: null,
        createdAt: Date.now(),
        updatedAt: Date.now()
    };
}
function _mybCleanPayload(body) {
    var b = (body && body.block) || {};
    var cb = null;
    try {
        cb = blockSanitize.cleanBlock({
            html: b.html, css: b.css, w: b.w, h: b.h,
            xml: (body && body.xml) || b.xml,
            vars: (body && body.vars) || b.vars
        });
    } catch (e) { cb = null; }
    return cb;
}

// ---- 列表 / 保存 / 改名 / 删除 ----
app.post('/api/myb/list', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    var doc = _mybRead(uid);
    // ★ B 方案懒迁移：老条目把渲染图内联在自己身上，这里把它挪进共享池，
    //   条目只留 xml+vars（容量数字立刻变小，预览照旧像素级一致）。
    try {
        var migrated = 0;
        (doc.blocks || []).forEach(function (b) {
            if (b && !b.pv && b.block && b.block.html) {
                b.pv = _mybPvPut(b.block);
                b.w = Number(b.block.w) || 0;
                b.h = Number(b.block.h) || 0;
                b.bytes = _mybPayloadBytes(b.xml, b.vars);
                delete b.block;
                migrated++;
            }
        });
        if (migrated) {
            _mybWrite(uid, doc);
            console.log('[MYB] 老数据迁移到 B 方案 uid=' + uid + ' 条数=' + migrated);
        }
    } catch (e) { console.log('[MYB] 迁移异常:', e.message); }
    res.json({ success: true, items: doc.blocks, usedBytes: _mybUsed(doc), quotaBytes: MYB_QUOTA, maxItems: MYB_MAX_ITEMS });
});

app.post('/api/myb/save', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    if (!rateLimit('myb-save-' + uid, 60, 60000)) return res.status(429).json({ success: false, msg: '操作过于频繁，请稍后再试' });
    var cb = _mybCleanPayload(req.body);
    if (!cb || !cb.xml) return res.status(400).json({ success: false, msg: '积木数据不合法（缺少可用的积木数据）' });
    var bytes = _mybPayloadBytes(cb.xml, cb.vars);
    var doc = _mybRead(uid);
    if (doc.blocks.length >= MYB_MAX_ITEMS) return res.status(413).json({ success: false, code: 'QUOTA', msg: '积木段数量已达上限（' + MYB_MAX_ITEMS + ' 段）' });
    var used = _mybUsed(doc);
    if (used + bytes > MYB_QUOTA) {
        return res.status(413).json({ success: false, code: 'QUOTA', msg: '云积木容量不足', usedBytes: used, quotaBytes: MYB_QUOTA, needBytes: bytes });
    }
    var item = _mybItem(req.body && req.body.name, cb, req.body && req.body.source);
    doc.blocks.unshift(item);
    _mybWrite(uid, doc);
    console.log('[MYB] 新增积木段 uid=' + uid + ' name=' + item.name + ' bytes=' + bytes);
    res.json({ success: true, item: item, usedBytes: _mybUsed(doc), quotaBytes: MYB_QUOTA });
});

app.post('/api/myb/rename', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    var id = String((req.body && req.body.id) || '');
    var doc = _mybRead(uid);
    var it = doc.blocks.find(function (b) { return b.id === id; });
    if (!it) return res.status(404).json({ success: false, msg: '积木段不存在' });
    it.name = _mybCleanName(req.body && req.body.name, it.name);
    it.updatedAt = Date.now();
    _mybWrite(uid, doc);
    res.json({ success: true, item: it });
});

app.post('/api/myb/delete', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    var id = String((req.body && req.body.id) || '');
    var doc = _mybRead(uid);
    var before = doc.blocks.length;
    var _removed = null;
    doc.blocks = doc.blocks.filter(function (b) { if (b.id === id) { _removed = b; return false; } return true; });
    if (doc.blocks.length === before) return res.status(404).json({ success: false, msg: '积木段不存在' });
    _mybWrite(uid, doc);
    console.log('[MYB] 删除积木段 uid=' + uid + ' name=' + ((_removed && _removed.name) || '?') + ' 剩余=' + doc.blocks.length);
    // 该段名下的分享码一并作废（防止已删积木还能被领）
    try {
        var list = readData('myb_share');
        if (Array.isArray(list)) {
            var ch = 0;
            list.forEach(function (r) { if (r && r.blockId === id && r.ownerUid === uid && !r.revoked) { r.revoked = true; r.revokedAt = Date.now(); ch++; } });
            if (ch) writeData('myb_share', list);
        }
    } catch (e) {}
    res.json({ success: true, usedBytes: _mybUsed(doc), quotaBytes: MYB_QUOTA });
});

// ---- 分享码 ----
function _mybGenCode() {
    var A = MYB_SHARE_ALPHABET, s = '';
    var rb = crypto.randomBytes(8);
    for (var i = 0; i < 8; i++) s += A[rb[i] % A.length];
    return s;
}
function _mybShareList() {
    var l = readData('myb_share');
    return Array.isArray(l) ? l : [];
}

app.post('/api/myb/share/create', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    if (!rateLimit('myb-share-' + uid, 20, 60000)) return res.status(429).json({ success: false, msg: '操作过于频繁，请稍后再试' });
    var id = String((req.body && req.body.id) || '');
    var doc = _mybRead(uid);
    var it = doc.blocks.find(function (b) { return b.id === id; });
    if (!it) return res.status(404).json({ success: false, msg: '积木段不存在' });
    var maxUses = parseInt((req.body && req.body.maxUses), 10);
    if (isNaN(maxUses) || maxUses < 1 || maxUses > MYB_SHARE_MAX_USES) return res.status(400).json({ success: false, msg: '使用人数需在 1~' + MYB_SHARE_MAX_USES + ' 之间' });
    var hours = parseInt((req.body && req.body.ttlHours), 10);
    if (isNaN(hours) || hours < MYB_SHARE_MIN_HOURS || hours > MYB_SHARE_MAX_HOURS) return res.status(400).json({ success: false, msg: '有效期需在 24 小时 ~ 30 天之间' });
    var list = _mybShareList();
    // 同一段已有有效分享码 → 复用（不重复生成）
    var exist = list.find(function (r) { return r && r.ownerUid === uid && r.blockId === id && !r.revoked && Date.now() <= r.expiresAt && r.usedCount < r.maxUses; });
    if (exist) {
        return res.json({ success: true, code: exist.code, record: exist, reused: true });
    }
    var code;
    var guard = 0;
    do { code = _mybGenCode(); guard++; } while (list.some(function (r) { return r && r.code === code; }) && guard < 20);
    var owner = _mybUserName(uid);
    var rec = {
        code: code,
        blockId: it.id,
        ownerUid: uid,
        ownerName: owner.nickname,
        ownerAvatar: owner.avatar,
        expiresAt: Date.now() + hours * 3600 * 1000,
        ttlHours: hours,
        maxUses: maxUses,
        usedCount: 0,
        usedBy: [],
        revoked: false,
        expiryNotified: false,
        createdAt: Date.now(),
        snapshot: { name: it.name, xml: it.xml, vars: it.vars, w: it.w, h: it.h, pv: it.pv, source: it.source, bytes: it.bytes }
    };
    list.push(rec);
    writeData('myb_share', list);
    it.shareCode = code;
    it.updatedAt = Date.now();
    _mybWrite(uid, doc);
    console.log('[MYB] 生成分享码 uid=' + uid + ' code=' + code + ' 人数=' + maxUses + ' 小时=' + hours);
    res.json({ success: true, code: code, record: rec });
});

app.post('/api/myb/share/mine', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    var now = Date.now();
    var list = _mybShareList().filter(function (r) { return r && r.ownerUid === uid; }).map(function (r) {
        return {
            code: r.code, blockId: r.blockId, name: (r.snapshot && r.snapshot.name) || '积木段',
            maxUses: r.maxUses, usedCount: r.usedCount, expiresAt: r.expiresAt,
            revoked: !!r.revoked, expired: now > r.expiresAt, exhausted: r.usedCount >= r.maxUses,
            createdAt: r.createdAt
        };
    }).sort(function (a, b) { return b.createdAt - a.createdAt; });
    res.json({ success: true, codes: list });
});

app.post('/api/myb/share/revoke', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    var code = String((req.body && req.body.code) || '').toUpperCase().replace(/[^0-9A-Z]/g, '');
    if (!code) return res.status(400).json({ success: false, msg: '缺少分享码' });
    var list = _mybShareList();
    var rec = list.find(function (r) { return r && r.code === code; });
    if (!rec) return res.status(404).json({ success: false, msg: '分享码不存在' });
    if (String(rec.ownerUid) !== uid) return res.status(403).json({ success: false, msg: '只能停用自己的分享码' });
    rec.revoked = true;
    rec.revokedAt = Date.now();
    writeData('myb_share', list);
    // 清掉积木上的 shareCode 标记
    try {
        var doc = _mybRead(uid);
        var it = doc.blocks.find(function (b) { return b.id === rec.blockId; });
        if (it && it.shareCode === code) { it.shareCode = null; _mybWrite(uid, doc); }
    } catch (e) {}
    res.json({ success: true });
});

app.post('/api/myb/share/claim', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    if (!rateLimit('myb-claim-' + uid, 20, 60000)) return res.status(429).json({ success: false, msg: '操作过于频繁，请稍后再试' });
    var code = String((req.body && req.body.code) || '').toUpperCase().replace(/[^0-9A-Z]/g, '');
    if (!code) return res.status(400).json({ success: false, msg: '请输入分享码' });
    var list = _mybShareList();
    var rec = list.find(function (r) { return r && r.code === code; });
    if (!rec) return res.status(404).json({ success: false, code: 'NOTFOUND', msg: '分享码不存在' });
    if (rec.revoked) return res.status(410).json({ success: false, code: 'REVOKED', msg: '分享码已被停用' });
    if (Date.now() > rec.expiresAt) return res.status(410).json({ success: false, code: 'EXPIRED', msg: '分享码已过期' });
    if (rec.usedCount >= rec.maxUses) return res.status(403).json({ success: false, code: 'EXHAUSTED', msg: '分享码使用人数已满' });
    if (String(rec.ownerUid) === uid) return res.status(400).json({ success: false, msg: '不能领取自己的分享码' });
    if ((rec.usedBy || []).some(function (x) { return x && String(x.uid) === uid; })) return res.status(409).json({ success: false, msg: '你已经领取过这枚分享码' });
    var snap = rec.snapshot || {};
    var xml = String(snap.xml || '');
    if (!_mybXmlOk(xml)) return res.status(410).json({ success: false, msg: '分享码内的积木数据已失效' });
    var vars = Array.isArray(snap.vars) ? snap.vars.slice(0, 200) : [];
    var bytes = _mybPayloadBytes(xml, vars);
    var doc = _mybRead(uid);
    if (doc.blocks.length >= MYB_MAX_ITEMS) return res.status(413).json({ success: false, code: 'QUOTA', msg: '积木段数量已达上限（' + MYB_MAX_ITEMS + ' 段）' });
    var used = _mybUsed(doc);
    if (used + bytes > MYB_QUOTA) return res.status(413).json({ success: false, code: 'QUOTA', msg: '云积木容量不足，无法领取', usedBytes: used, quotaBytes: MYB_QUOTA, needBytes: bytes });
    var me = _mybUserName(uid);
    var src = _mybCleanSource(snap.source);
    // 复制一份到领取人名下，来源改为「他人」（预览直接复用共享池里的同一份）
    var item = {
        id: _mybNewId(),
        name: _mybCleanName(snap.name, ''),
        xml: xml,
        vars: vars,
        w: Number(snap.w) || 0,
        h: Number(snap.h) || 0,
        pv: String(snap.pv || ''),
        source: _mybCleanSource({
            kind: 'other',
            uid: rec.ownerUid,
            nickname: rec.ownerName || src.nickname || '',
            avatar: rec.ownerAvatar || src.avatar || '',
            projectId: src.projectId, projectName: src.projectName, projectThumb: src.projectThumb
        }),
        bytes: bytes,
        shareCode: null,
        createdAt: Date.now(),
        updatedAt: Date.now()
    };
    doc.blocks.unshift(item);
    _mybWrite(uid, doc);
    rec.usedCount = (rec.usedCount || 0) + 1;
    if (!Array.isArray(rec.usedBy)) rec.usedBy = [];
    rec.usedBy.push({ uid: uid, at: Date.now() });
    if (rec.usedCount >= rec.maxUses) rec.exhaustedNotified = false;
    writeData('myb_share', list);
    // 领取成功后顺手回收没人引用的预览存档
    try { scanMybPvGc(); } catch (e) {}
    console.log('[MYB] 分享码被领取 code=' + code + ' owner=' + rec.ownerUid + ' by=' + uid);
    // 通知作者：站内消息中心 + 邮件
    try {
        var body = '《' + (item.name || '积木段') + '》被 ' + me.nickname + ' 领取（' + rec.usedCount + '/' + rec.maxUses + '）';
        addNotification({ toUserId: rec.ownerUid, type: 'myb_share_used', title: '你的积木分享码被使用了', body: body, name: item.name, code: rec.code, byUid: uid, byName: me.nickname });
        sendEmailToUser(rec.ownerUid, '【CodeChat】你的积木分享码被使用了', function (rc, s) {
            return renderMybShareEmailHtml({ name: rc.name, type: 'used', blockName: item.name, code: rec.code, usedCount: rec.usedCount, maxUses: rec.maxUses, byName: me.nickname, expiresAt: rec.expiresAt, link: s + '/myblocks/' });
        }, 'notify').catch(function () {});
    } catch (e) {}
    res.json({ success: true, item: item, usedBytes: _mybUsed(doc), quotaBytes: MYB_QUOTA, remainUses: Math.max(0, rec.maxUses - rec.usedCount) });
});

// 分享码事件邮件模板（白底，与其它通知邮件同风格）
function renderMybShareEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;'); }
    p = p || {};
    var name = esc(p.name || '用户');
    var blockName = esc(p.blockName || '积木段');
    var byName = esc(p.byName || '一位用户');
    var isUsed = p.type === 'used';
    var title = isUsed ? '你的积木分享码被使用了' : '你的积木分享码即将过期';
    var main = isUsed
        ? ('<b style="color:#2563eb">' + byName + '</b> 用你的积木分享码领取了《' + blockName + '》。<br>分享码 <b>' + esc(p.code || '') + '</b> 已使用 ' + (p.usedCount || 0) + '/' + (p.maxUses || 0) + ' 次。')
        : ('你的积木分享码 <b>' + esc(p.code || '') + '</b>（《' + blockName + '》）将在 24 小时内过期，剩余可用 ' + Math.max(0, (p.maxUses || 0) - (p.usedCount || 0)) + ' 次。');
    var btn = p.link ? ('<a href="' + esc(p.link) + '" style="display:inline-block;margin-top:18px;padding:10px 22px;background:#2563eb;color:#fff;border-radius:8px;text-decoration:none;font-size:14px">前往我的积木</a>') : '';
    return '<div style="font-family:-apple-system,\'Segoe UI\',sans-serif;max-width:560px;margin:0 auto;padding:28px;background:#fff;color:#1f2937">' +
        '<div style="font-size:18px;font-weight:700;margin-bottom:6px">CodeChat · 我的积木</div>' +
        '<div style="font-size:13px;color:#6b7280;margin-bottom:18px">Hi ' + name + '，' + esc(title) + '</div>' +
        '<div style="background:#f9fafb;border:1px solid #e5e7eb;border-radius:10px;padding:16px;font-size:14px;line-height:1.7">' + main + '</div>' +
        btn +
        '<div style="margin-top:22px;font-size:12px;color:#9ca3af">如果你不认识这次操作，可以登录 CodeChat 停用该分享码。</div>' +
        '</div>';
}

// 预览存档批量取回（前端需要渲染卡片时才拉）：POST /api/myb/preview { hashes:[...] }
app.post('/api/myb/preview', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号' });
    var hs = (req.body && req.body.hashes) || [];
    if (!Array.isArray(hs)) hs = [];
    var out = {};
    for (var i = 0; i < hs.length && i < 60; i++) {
        var h = String(hs[i] || '').replace(/[^0-9a-f]/g, '').slice(0, 32);
        if (!h || out[h] !== undefined) continue;
        var z = _mybPvGet(h);
        if (z) out[h] = z;
    }
    res.json({ success: true, pv: out });
});

// 分享码过期预警（每小时扫描，提前 24h 提醒，去重）
function scanMybShareExpiry() {
    try {
        var list = readData('myb_share');
        if (!Array.isArray(list)) return;
        var now = Date.now();
        var NOTIFY_BEFORE = 24 * 3600 * 1000;
        var changed = false;
        list.forEach(function (r) {
            if (!r || r.revoked || r.expiryNotified) return;
            if (typeof r.expiresAt !== 'number') return;
            var remain = r.expiresAt - now;
            if (remain > 0 && remain <= NOTIFY_BEFORE) {
                r.expiryNotified = true;
                changed = true;
                try {
                    var bname = (r.snapshot && r.snapshot.name) || '积木段';
                    addNotification({ toUserId: r.ownerUid, type: 'myb_share_expiring', title: '积木分享码即将过期', body: '《' + bname + '》的分享码 ' + r.code + ' 将于 24 小时内过期（剩余 ' + Math.max(0, r.maxUses - r.usedCount) + ' 次）', code: r.code, name: bname });
                    sendEmailToUser(r.ownerUid, '【CodeChat】积木分享码即将过期', function (rc, s) {
                        return renderMybShareEmailHtml({ name: rc.name, type: 'expiring', blockName: bname, code: r.code, usedCount: r.usedCount, maxUses: r.maxUses, expiresAt: r.expiresAt, link: s + '/myblocks/' });
                    }, 'notify').catch(function () {});
                } catch (e) {}
            }
        });
        if (changed) writeData('myb_share', list);
    } catch (e) { console.log('[MYB] 分享码过期扫描异常:', e.message); }
}

// ==================================================================
// ★ 开源积木（Open Source Blocks · OSB）2026-09-25
//    帖子 = 积木段快照（xml+vars+pv 缩略图）+ README Markdown。
//    点赞/评论楼中楼/编辑/删除/获取（写入获取者 myb 云库，来源=帖作者）。
//    帖内快照 self-contained：不引用 myb item id（myb 项可被作者删除）。
// ==================================================================
var OSB_DIR = path.join(DATA_DIR, 'osb');
function _osbMkdir() { try { if (!fs.existsSync(OSB_DIR)) fs.mkdirSync(OSB_DIR, { recursive: true }); } catch (e) {} }
function _osbPath(id) { return path.join(OSB_DIR, safeFile(String(id)) + '.json'); }
function readOsbPost(id) {
    try {
        var d = JSON.parse(fs.readFileSync(_osbPath(id), 'utf8'));
        if (!d || !d.id) return null;
        if (!Array.isArray(d.comments)) d.comments = [];
        if (!Array.isArray(d.likedUsers)) d.likedUsers = [];
        if (!Array.isArray(d.likeHistory)) d.likeHistory = [];
        if (!Array.isArray(d.getUids)) d.getUids = [];
        d.gets = Number(d.gets) || 0;
        return d;
    } catch (e) { return null; }
}
function writeOsbPost(p) {
    _osbMkdir();
    p.updatedAt = Date.now();
    fs.writeFileSync(_osbPath(p.id), JSON.stringify(p, null, 2), 'utf8');
}
function listOsbPosts() {
    _osbMkdir();
    var out = [];
    var files = [];
    try { files = fs.readdirSync(OSB_DIR).filter(function (f) { return /\.json$/.test(f) && f.charAt(0) !== '_'; }); } catch (e) {}
    files.forEach(function (f) {
        try {
            var p = JSON.parse(fs.readFileSync(path.join(OSB_DIR, f), 'utf8'));
            if (p && p.id) out.push(p);
        } catch (e) {}
    });
    out.sort(function (a, b) { return (b.createdAt || 0) - (a.createdAt || 0); });
    return out;
}
function _osbCleanText(s, max) {
    return String(s == null ? '' : s).replace(/[\u0000-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, max);
}
// 列表/卡片公开字段（脱 xml 与 readme 全文）
function _osbCard(p) {
    return _ccAttachFaces({
        id: p.id, title: p.title, intro: p.intro || '',
        authorId: p.authorId, authorName: p.authorName || '', authorNickname: p.authorNickname || '', authorAvatar: p.authorAvatar || '',
        /* ★★★ 2026-11-08 修多选帖列表封面「无法预览」：整帖 pv 为空时
           用第一个有 pv 的段做封面（多选帖存的是 parts[].pv，整帖 pv 永远空）。 */
        pv: (function () {
            if (p.pv) return p.pv;
            if (Array.isArray(p.parts)) {
                for (var _ci = 0; _ci < p.parts.length; _ci++) {
                    if (p.parts[_ci] && p.parts[_ci].pv) return p.parts[_ci].pv;
                }
            }
            return '';
        })(), w: p.w || 0, h: p.h || 0,
        partCount: Array.isArray(p.parts) ? p.parts.length : 0,
        sourceType: p.sourceType || 'myb',
        category: String(p.category || ''),   /* ★ 2026-11-11 分类：列表卡片/响应带上 */
        source: p.source || null,
        /* ★ wr33i：候选关键词（管理面板按关键词筛候选池、卡片上显示标签都要它） */
        keywords: Array.isArray(p.keywords) ? p.keywords : [],
        likes: (p.likedUsers || []).length, commentCount: (p.comments || []).length,
        gets: p.gets || 0,
        createdAt: p.createdAt, updatedAt: p.updatedAt
    }, p.authorId);
}

// 「获取」邮件模板（镜像 renderMybShareEmailHtml 白底风格）
function renderOsbGetEmailHtml(p) {
    function esc(s) { return String(s == null ? '' : s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;'); }
    p = p || {};
    var name = esc(p.name || '用户');
    var blockName = esc(p.blockName || '积木段');
    var byName = esc(p.byName || '一位用户');
    var main = '<b style="color:#2563eb">' + byName + '</b> 把你的开源积木《' + blockName + '》保存到了 TA 的「我的积木」云库。<br>累计已被获取 <b>' + (p.gets || 0) + '</b> 次。';
    var btn = p.link ? ('<a href="' + esc(p.link) + '" style="display:inline-block;margin-top:18px;padding:10px 22px;background:#2563eb;color:#fff;border-radius:8px;text-decoration:none;font-size:14px">前往开源积木</a>') : '';
    return '<div style="font-family:-apple-system,\'Segoe UI\',sans-serif;max-width:560px;margin:0 auto;padding:28px;background:#fff;color:#1f2937">' +
        '<div style="font-size:18px;font-weight:700;margin-bottom:6px">CodeChat · 开源积木</div>' +
        '<div style="font-size:13px;color:#6b7280;margin-bottom:18px">Hi ' + name + '，你的开源积木有新的获取</div>' +
        '<div style="background:#f9fafb;border:1px solid #e5e7eb;border-radius:10px;padding:16px;font-size:14px;line-height:1.7">' + main + '</div>' +
        btn +
        '<div style="margin-top:22px;font-size:12px;color:#9ca3af">这是你发布开源积木时的获取提醒，可在 CodeChat 消息中心管理通知。</div>' +
        '</div>';
}

// ---- OSB 路由 ----

/* ===== 2026-10-24：跨板块互链 =============================================
 * 同一个编程猫作品，可能既在「大家都来评」投了评作品帖，又在「开源积木」挂成
 * 作品帖。两边详情页各放一个按钮跳到对方帖子。
 * GET /api/opensource/cross-link/:workId → { success, osbPostId, reviewPostId }
 *   ★ 必须挂在 /api/opensource/ 前缀下：codechat vhost 只代理了若干 /api/xxx/ 前缀，
 *     裸 /api/cross-link/ 不在名单里 ⇒ 落到 SPA 回退返回 HTML ⇒ 前端 .json() 失败 ⇒
 *     按钮永远不显示（用户实拍「互链按钮失败」的真因）。
 * 两个列表都是「新帖在前」，取到的就是最新的那一条。
 * ========================================================================== */
app.get('/api/opensource/cross-link/:workId', function (req, res) {
    var wid = String(req.params.workId || '').replace(/[^0-9]/g, '');
    if (!wid) return res.status(400).json({ success: false, msg: '缺少作品编号' });
    var osbPostId = '', reviewPostId = '';
    try {
        var osb = listOsbPosts();
        for (var i = 0; i < osb.length; i++) {
            var q = osb[i];
            if (q && q.sourceType === 'work' && q.source && String(q.source.projectId || '') === wid) { osbPostId = String(q.id); break; }
        }
    } catch (e) {}
    try {
        var wrs = readWorkReviews();
        for (var j = 0; j < wrs.length; j++) {
            if (wrs[j] && String(wrs[j].workId || '') === wid) { reviewPostId = String(wrs[j].id); break; }
        }
    } catch (e) {}
    res.json({ success: true, osbPostId: osbPostId, reviewPostId: reviewPostId });
});

// 发帖：POST /api/opensource/create {uid, title, intro, readme, xml, vars, block:{html,css,w,h}, sourceType, source:{projectId,projectName,projectThumb}}
app.post('/api/opensource/create', function (req, res) {
    var body = req.body || {};
    var uid = String(body.uid || '');
    if (!uid) return res.status(400).json({ success: false, msg: '缺少 uid' });
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境发布' });
    if (!rateLimit('osb_create_' + uid, 10, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '发布太频繁，请稍后再试' });
    var title = _osbCleanText(body.title, 60);
    /* ★ 2026-10-24（用户：「发布的再创作作品为什么还能自定义标题？！统一作品名」）：
       作品帖标题一律 = 编程猫官方作品名（服务端校验时拿到的 wInfo.name），
       前端传什么都不认 —— 所以这里对 work 帖不要求 title。 */
    var _isWorkT = (body.sourceType === 'work');
    /* ★★ 2026-11-08 修多选 400：声明必须在标题校验之前（旧位置在下面→ var 提升后值仍是 undefined → .length 抛错 → 400） */
    var _partsIn = Array.isArray(body.parts) ? body.parts.slice(0, 20) : [];


    if (!title && !_isWorkT && !_partsIn.length) return res.status(400).json({ success: false, msg: '请填写标题' });
    var _postCategory = _postCat('osb', body.category);   /* ★ 2026-11-11 主题分类 */
    var intro = _osbCleanText(body.intro, 200);
    var readme = String(body.readme || '').slice(0, 20000);
    if (!readme.trim()) return res.status(400).json({ success: false, msg: '请填写 README 说明' });
    // 敏感词打码（标题/简介/README）
    var modT = checkModeration(title, '开源积木标题');
    var modI = checkModeration(intro, '开源积木简介');
    var modR = checkModeration(readme, '开源积木README');
    var xml = String(body.xml || '');
    var isBp = (body.sourceType === 'backpack');   // ★ 背包来源帖：无 xml/pv，用编程猫背包 material 的 URL 直引
    /* ★★★ 2026-11-08 多部件（可混合「我的积木」+「我的背包」）：
       parts[] 为非空时以 parts 为准，旧单部件字段保留兼容。 */
    var _parts = [];
    if (_partsIn.length) {
        for (var _pi = 0; _pi < _partsIn.length; _pi++) {
            var _pp = _partsIn[_pi] || {};
            /* ★★★ 2026-11-08 修多选 400 真正的大定弹：旧写法把 work 归进 myb 分支
               （非 backpack 全当 myb）→ `else if (_pk === 'work')` 永远不可达
               → work 段被当 myb 校验 xml → 「第 N 个积木段数据非法」400。 */
            var _pk = (_pp.kind === 'backpack') ? 'backpack' : (_pp.kind === 'work' ? 'work' : 'myb');
            var _pxml = String(_pp.xml || '');
            var _pvars = Array.isArray(_pp.vars) ? _pp.vars.slice(0, 200) : [];
            if (_pk === 'myb') {
                if (!_mybXmlOk(_pxml)) return res.status(400).json({ success: false, msg: '第 ' + (_pi + 1) + ' 个积木段数据非法' });
                var _ppv = String(_pp.pv || '').replace(/[^0-9a-f]/g, '').slice(0, 32);
                if (!_ppv || !_mybPvGet(_ppv)) {
                    var _pcb = blockSanitize.cleanBlock({ html: (_pp.block || {}).html, css: (_pp.block || {}).css, w: (_pp.block || {}).w, h: (_pp.block || {}).h });
                    if (!_pcb || !_pcb.html) return res.status(400).json({ success: false, msg: '第 ' + (_pi + 1) + ' 个积木段渲染数据缺失' });
                    _ppv = _mybPvPut(_pcb);
                    if (!_ppv) return res.status(400).json({ success: false, msg: '第 ' + (_pi + 1) + ' 个积木段缩略图生成失败' });
                }
                _parts.push({ kind: 'myb', xml: _pxml, vars: _pvars, pv: _ppv, w: Number((_pp.block || {}).w) || 0, h: Number((_pp.block || {}).h) || 0, name: String(_pp.name || '').slice(0, 60), source: null });
            } else if (_pk === 'work') {
                /* ★ 2026-11-08 混合选择里的开源作品部件：需项目名存在 + 开放再创作 */
                var _wsrc = _pp.source || {};
                var _wid = String(_wsrc.projectId || '');
                if (!/^[0-9]{1,20}$/.test(_wid)) return res.status(400).json({ success: false, msg: '第 ' + (_pi + 1) + ' 个作品项目 ID 非法' });
                _parts.push({
                    kind: 'work', xml: '', vars: [], pv: '',
                    name: String(_wsrc.projectName || '').slice(0, 60),
                    source: { projectId: _wid, projectName: String(_wsrc.projectName || '').slice(0, 60), projectThumb: String(_wsrc.projectThumb || '').slice(0, 500) }
                });
            } else {
                var _psrc = _pp.source || {};
                if (!/^https:\/\//.test(String(_psrc.resourceUrl || ''))) return res.status(400).json({ success: false, msg: '第 ' + (_pi + 1) + ' 个背包素材数据非法' });
                _parts.push({
                    kind: 'backpack', xml: '', vars: [], pv: '',
                    name: String(_psrc.name || '').slice(0, 60),
                    source: {
                        itemId: String(_psrc.itemId || '').replace(/[^0-9]/g, '').slice(0, 20),
                        groupId: String(_psrc.groupId || '').replace(/[^0-9]/g, '').slice(0, 20),
                        groupName: _osbCleanText(_psrc.groupName, 40),
                        name: _osbCleanText(_psrc.name, 60) || '背包素材',
                        roleName: _osbCleanText(_psrc.roleName, 40),
                        bcmpSummary: _osbCleanText(_psrc.bcmpSummary, 80),
                        resourceUrl: String(_psrc.resourceUrl).slice(0, 500),
                        /* ★★★ 2026-11-09 根治「K4 原生背包界面预览图消失（白块）」：
               旧校验要求 URL 以 .png/.jpg 等扩展名结尾，而官方 CDN 预览图是无扩展名的
               base64 路径（cdn-community.bcmcdn.com/47/community/d2Vi...）→ 被清空
               → 写入背包时 preview_url='' → 原生界面白块。
               现改为与【纯背包帖】一致的可信域名规则（bcmcdn/codemao https）。 */
            previewUrl: /^https:\/\/([a-z0-9-]+\.)*((bcmcdn\.com)|(codemao\.cn))\//i.test(String(_psrc.previewUrl || '')) ? String(_psrc.previewUrl).slice(0, 500) : '',
                        version: _osbCleanText(_psrc.version, 20) || '4.11.20'
                    }
                });
            }
        }
    }
    /* ★★★ 2026-11-10 修「发作品发不了」：纯作品帖 sourceType='work'、xml 恒为空，
       旧门没豁免 work → 被 myb 校验拦下 400「积木段数据非法」。 */
    if (!_parts.length && !isBp && !_isWorkT && !_mybXmlOk(xml)) return res.status(400).json({ success: false, msg: '积木段数据非法或超过大小限制' });
    /* ★★ 2026-11-08 用户规则：「我的积木/背包」与「开源作品」不能混发。 */
    if (_parts.length) {
        var _hasWorkP = _parts.some(function (x) { return x.kind === 'work'; });
        var _hasBlkP = _parts.some(function (x) { return x.kind !== 'work'; });
        if (_hasWorkP && _hasBlkP) return res.status(400).json({ success: false, msg: '开源作品不能与积木/背包混合发布，请分开发布' });
    }
    var vars = Array.isArray(body.vars) ? body.vars.slice(0, 200) : [];
    // ★ 缩略图两条路：①前端传现成 pv（必须真实存在于共享池——myb 条目都带）；
    //   ②传渲染图 {html,css,w,h} → 服务端 blockSanitize.cleanBlock 消毒后写入共享池。
    //   （html 绝不能未消毒直接入库——pv 会被所有访问者 innerHTML 渲染，是 XSS 面。）
    var blk = body.block || {};
    var pv = '';
    if (isBp || _isWorkT || _parts.length) {  /* ★★★ 2026-11-10 修「发作品发不了」：纯作品帖无 block/pv，
       11-08 改多选时把 _isWorkT 从跳过条件里丢了 → 落进 myb 缩略图分支 → 400。
       作品帖封面走官方 cover，不需要 pv。 */
        // 背包帖：封面用 preview_url（<img> 渲染，不走 pv 共享池）
    } else {
    var pvh = String(body.pv || '').replace(/[^0-9a-f]/g, '').slice(0, 32);
    if (pvh && _mybPvGet(pvh)) {
        pv = pvh;
    } else {
        var cb2 = null;
        try { cb2 = blockSanitize.cleanBlock({ html: blk.html, css: blk.css, w: blk.w, h: blk.h }); } catch (e) { cb2 = null; }
        if (!cb2 || !cb2.html) return res.status(400).json({ success: false, msg: '积木段渲染数据缺失，无法生成缩略图' });
        pv = _mybPvPut(cb2);
        if (!pv) return res.status(400).json({ success: false, msg: '缩略图生成失败' });
        blk.w = cb2.w; blk.h = cb2.h;
    }
    }
    /* ★ wr33k：按板块白名单过滤（开源积木用自己的词表） */
    var reqKeywords = (function () {
        var _kw = Array.isArray(body.keywords) ? body.keywords.map(String) : [];
        try { var _m = checkModeration(_kw.join(' '), 'kw'); if (_m.moderated) _kw = _m.masked.split(' ').filter(Boolean); } catch (e) {}
        return filterPickKeywords('osb', _kw);
    })();
    var sourceType = (body.sourceType === 'work') ? 'work' : (_parts.length ? 'mixed' : (isBp ? 'backpack' : 'myb'));
    var source = null;
    if (sourceType === 'work') {
        var sp = body.source || {};
        if (!/^[0-9]{1,20}$/.test(String(sp.projectId || ''))) return res.status(400).json({ success: false, msg: '作品 ID 非法' });
        source = {
            projectId: String(sp.projectId).slice(0, 20),
            projectName: _osbCleanText(sp.projectName, 60),
            projectThumb: /^https:\/\//.test(String(sp.projectThumb || '')) ? String(sp.projectThumb).slice(0, 500) : ''
        };
    }
    /* ★ 背包来源：保存编程猫背包 material 的直引 URL（获取时原样 POST 回编程猫入背包）。
       resource_url/preview_url 只认 https 白名单域（bcmcdn/codemao），name 单独清洗。 */
    if (sourceType === 'backpack') {
        var sbp = body.source || {};
        var _bpUrlOk = function (u) { return /^https:\/\//.test(String(u || '')) && /(bcmcdn\.com|codemao\.cn)\//.test(String(u || '')); };
        if (!_bpUrlOk(sbp.resourceUrl)) return res.status(400).json({ success: false, msg: '背包素材 resource_url 非法' });
        source = {
            itemId: String(sbp.itemId || '').replace(/[^0-9]/g, '').slice(0, 20),
            groupId: String(sbp.groupId || '').replace(/[^0-9]/g, '').slice(0, 20),
            groupName: _osbCleanText(sbp.groupName, 40),
            name: _osbCleanText(sbp.name, 60) || '背包素材',
            resourceUrl: String(sbp.resourceUrl).slice(0, 500),
            previewUrl: _bpUrlOk(sbp.previewUrl) ? String(sbp.previewUrl).slice(0, 500) : '',
            version: _osbCleanText(sbp.version, 20) || '4.11.20'
        };
        /* ★ 2026-10-24：作品帖标题统一 = 官方作品名（覆盖前端传来的自定义标题） */
        if (source.projectName) {
            title = source.projectName;
            modT = checkModeration(title, '开源积木标题');
        }
    }
    var me = _mybUserName(uid);
    var now = Date.now();
    var post = {
        id: _uniqShortPostId(function (s) { try { return fs.existsSync(_osbPath(s)); } catch (e) { return false; } }),
        title: modT.masked.slice(0, 60),
        intro: modI.masked.slice(0, 200),
        readme: modR.masked,
        xml: xml, vars: vars, pv: pv,
        w: Number(blk.w) || 0, h: Number(blk.h) || 0,
        bytes: _mybPayloadBytes(xml, vars),
        category: _postCategory,
    sourceType: sourceType, source: source,
        /* ★ 2026-11-08 多部件：混合来源帖存 parts[]（单部件老帖无此字段） */
        parts: _parts.length ? _parts : undefined,
        authorId: uid,
        authorName: _osbCleanText(body.authorName, 40) || me.nickname,
        authorNickname: _osbCleanText(body.authorNickname, 40) || me.nickname,
        authorAvatar: safeImgUrl(body.authorAvatar || me.avatar || ''),
        keywords: reqKeywords,
        comments: [], likedUsers: [], likeHistory: [],
        gets: 0, getUids: [],
        createdAt: now, updatedAt: now
    };
    writeOsbPost(post);
    try { scanMybPvGc(); } catch (e) {}
    /* ★ 2026-10-18（用户反馈「发帖还要等超级久」）：背包帖**发布零等待** ——
       pv 交给后台异步渲染回填（真编辑器渲染，规矩不变）。带 bcmpPv/block 的旧流程照旧。 */
    if (isBp && !post.pv && post.source && post.source.resourceUrl) {
        try { _osbAsyncRenderPost(post.id, post.source.resourceUrl, uid); } catch (e) {}
    }
    /* ★★ 2026-11-08：多选帖的背包段逐段后台渲染（产物写回段 pv） */
    if (_parts.length && _parts.some(function (x) { return x.kind === 'backpack' && !x.pv; })) {
        try { _osbAsyncRenderParts(post.id, uid); } catch (e) {}
    }
    /* ★ wr33i：带「首页投稿」关键词 ⇒ 自动进「精选开源积木」的待审批队列 */
    if ((post.keywords || []).indexOf(HOME_PICK_APPLY_KW) !== -1) {
        enqueueHomePickReq('osb', post.id, uid, post.authorNickname, post.authorAvatar, post.keywords);
    }
    console.log('[OSB] 新开源积木: ' + post.title + ' by ' + uid);
    res.json({ success: true, post: _osbCard(post) });
});

var _k4r = null;          // { proc, ready, pend:Map, seq, buf }
var _k4rStarting = null;

function _k4rSvcPath() {
    /* ⚠️ 本地 codemao-server.js 在 codechat-home/ 下，线上直接放 /var/www/64mowan/
       （上一层没有 k4render），所以两级都要找。 */
    var cands = [
        process.env.K4_RENDER_SVC,
        path.join(__dirname, 'k4render', 'k4_render_service.js'),
        path.join(__dirname, '..', 'k4render', 'k4_render_service.js'),
        path.join(__dirname, 'k4_render_service.js'),
        path.join(__dirname, '..', 'k4_render_service.js')
    ].filter(Boolean);
    for (var i = 0; i < cands.length; i++) { try { if (fs.existsSync(cands[i])) return cands[i]; } catch (e) {} }
    return '';
}
function _k4rChromePath() {
    if (process.env.K4_CHROME) return process.env.K4_CHROME;
    if (process.platform === 'linux') return '/usr/lib64/chromium-browser/headless_shell';
    return '';
}
function _k4rSpawn() {
    var svc = _k4rSvcPath();
    var chrome = _k4rChromePath();
    if (!svc || !chrome || !fs.existsSync(svc) || !fs.existsSync(chrome)) {
        console.log('[K4R] 后端渲染不可用（svc=' + (svc || '-') + ' chrome=' + (chrome || '-') + '）');
        return Promise.resolve(null);
    }
    var p = new Promise(function (res) {
        var proc, st, settled = false;
        function done(v) { if (settled) return; settled = true; res(v); }
        try {
            proc = spawn(process.execPath, [svc], {
                cwd: path.dirname(svc),
                stdio: ['pipe', 'pipe', 'pipe'],
                env: Object.assign({}, process.env, {
                    K4_EXT_DIR: process.env.K4_EXT_DIR || path.join(path.dirname(svc), 'ext'),
                    K4_CHROME: chrome,
                    /* 空闲 5 分钟回收浏览器：整机只有 1.8GB，常驻 chromium 约 370MB，别一直占着 */
                    K4_IDLE_MS: String(process.env.K4_IDLE_MS || 5 * 60 * 1000)
                })
            });
        } catch (e) { console.log('[K4R] 启动失败: ' + e.message); return done(null); }
        st = { proc: proc, ready: false, pend: new Map(), seq: 0, buf: '' };
        _k4r = st;
        proc.stdout.setEncoding('utf8');
        proc.stdout.on('data', function (chunk) {
            st.buf += chunk;
            var nl;
            while ((nl = st.buf.indexOf('\n')) >= 0) {
                var line = st.buf.slice(0, nl).trim(); st.buf = st.buf.slice(nl + 1);
                if (!line) continue;
                var m = null; try { m = JSON.parse(line); } catch (e) { continue; }
                if (m && m.ready) { st.ready = true; done(st); continue; }
                if (m && m.id != null && st.pend.has(m.id)) { var f = st.pend.get(m.id); st.pend.delete(m.id); try { f(m); } catch (e) {} }
            }
        });
        proc.stderr.on('data', function (d) { if (process.env.K4_DEBUG) process.stderr.write('[K4R-out]' + d); });
        proc.on('error', function (e) {
            console.log('[K4R] 进程错误: ' + e.message);
            if (_k4r === st) _k4r = null;
            done(null);
        });
        proc.on('exit', function () {
            if (_k4r === st) _k4r = null;
            st.pend.forEach(function (f) { try { f({ ok: false, err: '渲染服务已退出' }); } catch (e) {} });
            st.pend.clear();
            done(null);
        });
        setTimeout(function () { if (!st.ready) { console.log('[K4R] 等待 ready 超时，放弃'); try { proc.kill(); } catch (e) {} done(null); } }, 25000);
    });
    _k4rStarting = p.then(function (v) { _k4rStarting = null; return v; });
    return _k4rStarting;
}
function _k4rGet() {
    if (_k4r && _k4r.ready) return Promise.resolve(_k4r);
    return _k4rStarting || _k4rSpawn();
}
// reqObj: {url} 或 {bcmp} 或 {xmls:[...]}；返回 {ok,html,css,w,h,segs} 或 {ok:false,err}
function k4Render(reqObj, timeoutMs) {
    return _k4rGet().then(function (st) {
        if (!st || !st.ready) return { ok: false, err: '后端渲染服务不可用' };
        return new Promise(function (res) {
            var id = ++st.seq, fin = false;
            var t = setTimeout(function () {
                if (fin) return; fin = true; st.pend.delete(id);
                res({ ok: false, err: '后端渲染超时（' + Math.round((timeoutMs || 120000) / 1000) + 's）' });
            }, timeoutMs || 120000);
            st.pend.set(id, function (m) { if (fin) return; fin = true; clearTimeout(t); res(m || { ok: false, err: '无返回' }); });
            try { reqObj.id = id; st.proc.stdin.write(JSON.stringify(reqObj) + '\n'); }
            catch (e) { if (!fin) { fin = true; clearTimeout(t); st.pend.delete(id); res({ ok: false, err: '写入渲染服务失败' }); } }
        });
    });
}
function _k4rShutdown() { if (_k4r && _k4r.proc) { try { _k4r.proc.kill(); } catch (e) {} } _k4r = null; }
process.on('SIGTERM', function () { _k4rShutdown(); });
process.on('SIGINT', function () { _k4rShutdown(); });

var _renderingPosts = {};
function _osbAsyncRenderPost(postId, resourceUrl, uid) {
    if (_renderingPosts[postId]) return;
    _renderingPosts[postId] = 1;
    try {
        var p = readOsbPost(postId);
        if (p) { p.rendering = 1; writeOsbPost(p); }
    } catch (e) {}
    k4Render({ url: resourceUrl }, 180000).then(function (r) {
        if (!r || !r.ok || !r.html) throw new Error((r && r.err) || '未知原因');
        var cb = null;
        try { cb = blockSanitize.cleanBlock({ html: r.html, css: r.css, w: r.w, h: r.h }, { allowHidden: true }); } catch (e) { cb = null; }
        if (!cb || !cb.html) throw new Error('渲染结果安全校验未通过');
        var pv = _mybPvPut(cb);
        if (!pv) throw new Error('渲染图入库失败');
        if (uid) { try { _usPvTake(uid, pv); } catch (e) {} }
        var p2 = readOsbPost(postId);
        if (p2 && !p2.pv) {                    // 用户没在窗口里手动换过图才回填
            p2.pv = pv; p2.w = cb.w; p2.h = cb.h; p2.rendering = 0;
            writeOsbPost(p2);
            console.log('[OSB] 后台渲染回填 ' + postId + ' pv=' + pv + ' html=' + cb.html.length + 'B');
        } else if (p2) { p2.rendering = 0; writeOsbPost(p2); }
        delete _renderingPosts[postId];
    })['catch'](function (e) {
        console.log('[OSB] 后台渲染失败 ' + postId + ': ' + (e && e.message || e));
        try {
            var p3 = readOsbPost(postId);
            if (p3 && !p3.pv) { p3.rendering = 2; writeOsbPost(p3); }
        } catch (e2) {}
        delete _renderingPosts[postId];
    });
}
/* ★★★ 2026-11-08 修多选帖积木渲染：旧函数只写【整帖】pv，
   多选帖（sourceType=mixed，背包在 parts 里）永远触发不了、也写不进去
   → 背包段 pv 全空 → 「这一项没有可预览的图片」。
   新函数：逐段渲染，产物写回 parts[idx].pv。 */
function _osbAsyncRenderParts(postId, uid) {
    var p = readOsbPost(postId);
    if (!p || !Array.isArray(p.parts)) return;
    p.parts.forEach(function (seg, idx) {
        if (!seg || seg.kind !== 'backpack' || seg.pv) return;
        var url = seg.source && seg.source.resourceUrl;
        if (!url) return;
        var key = postId + '#p' + idx;
        if (_renderingPosts[key]) return;
        _renderingPosts[key] = 1;
        k4Render({ url: url }, 180000).then(function (r) {
            if (!r || !r.ok || !r.html) throw new Error((r && r.err) || '未知');
            var cb = null;
            try { cb = blockSanitize.cleanBlock({ html: r.html, css: r.css, w: r.w, h: r.h }, { allowHidden: true }); } catch (e) { cb = null; }
            if (!cb || !cb.html) throw new Error('渲染结果安全校验未通过');
            var pv = _mybPvPut(cb);
            if (!pv) throw new Error('缩略图入库失败');
            if (uid) { try { _usPvTake(uid, pv); } catch (e) {} }
            var p2 = readOsbPost(postId);
            if (p2 && Array.isArray(p2.parts) && p2.parts[idx] && !p2.parts[idx].pv) {
                p2.parts[idx].pv = pv;
                p2.parts[idx].w = cb.w; p2.parts[idx].h = cb.h;
                writeOsbPost(p2);
                console.log('[OSB] 段后台渲染完成 ' + postId + '#p' + idx + ' pv=' + pv);
            }
            delete _renderingPosts[key];
        })['catch'](function (e) {
            console.log('[OSB] 段后台渲染失败 ' + postId + '#p' + idx + ': ' + (e && e.message || e));
            delete _renderingPosts[key];
        });
    });
}
app.post('/api/opensource/render-bcmp', function (req, res) {
    var body = req.body || {};
    var uid = String(body.uid || '').replace(/[^0-9A-Za-z_-]/g, '').slice(0, 32);
    var url = String(body.url || '');
    if (!/^https:\/\//.test(url) || !/(bcmcdn\.com|codemao\.cn)\//.test(url)) {
        return res.status(400).json({ success: false, msg: '素材地址非法' });
    }
    if (!/\.bcmp(\?|#|$)/i.test(url)) return res.status(400).json({ success: false, msg: '必须是 .bcmp 角色文件' });
    var rlKey = 'osb_bcmp_' + (uid || String(req.ip || 'anon'));
    if (!rateLimit(rlKey, 12, 10 * 60 * 1000)) return res.status(429).json({ success: false, msg: '渲染太频繁，请稍后再试' });

    k4Render({ url: url }, 120000).then(function (r) {
        if (!r || !r.ok || !r.html) {
            return res.json({ success: false, msg: '服务器渲染失败：' + ((r && r.err) || '未知原因') });
        }
        var cb = null;
        /* ★ 2026-10-18：allowHidden —— K4 折叠块靠 display:none 藏内部内容，
           后端渲染是可信来源（服务自己产的不是用户提交），消毒时要保留隐藏样式，
           否则折叠帽块的摘要和内部积木全部叠在一起。 */
        try { cb = blockSanitize.cleanBlock({ html: r.html, css: r.css, w: r.w, h: r.h }, { allowHidden: true }); } catch (e) { cb = null; }
        if (!cb || !cb.html) return res.json({ success: false, msg: '渲染结果安全校验未通过' });
        /* ★ 存储配额：渲染产物要落盘，超配额就明确拒绝（用户要求算进他的空间） */
        if (uid) {
            try {
                if (_usFull(uid, Buffer.byteLength(cb.html, 'utf8'))) {
                    return res.json({ success: false, msg: '存储空间不足，请先清理「我的积木」里的旧内容' });
                }
            } catch (e) {}
        }
        var pv = _mybPvPut(cb);
        if (!pv) return res.json({ success: false, msg: '渲染图入库失败' });
        if (uid) { try { _usPvTake(uid, pv); } catch (e) {} }
        console.log('[K4R] 后端渲染完成 ' + pv + ' html=' + cb.html.length + 'B segs=' + (r.segs || 0) + ' uid=' + (uid || 'anon'));
        res.json({ success: true, pv: pv, html: cb.html, css: cb.css || '', w: cb.w, h: cb.h });
    })['catch'](function (e) {
        res.json({ success: false, msg: '服务器渲染异常：' + String((e && e.message) || e) });
    });
});

// 列表：GET /api/opensource/list?sort=newest|hot&page=1&pageSize=30
app.get('/api/opensource/list', function (req, res) {
    var sort = String(req.query.sort || 'newest');
    var page = Math.max(1, parseInt(req.query.page, 10) || 1);
    var pageSize = Math.min(60, Math.max(1, parseInt(req.query.pageSize, 10) || 30));
    var authorId = String(req.query.authorId || '').trim();
    var all = listOsbPosts().map(_osbCard);
    if (authorId) all = all.filter(function (x) { return _ccUidEq(x.authorId, authorId); });   // ★ CC 层 v2
    if (sort === 'hot') {
        all.sort(function (a, b) { return (b.gets * 3 + b.likes * 2 + b.commentCount) - (a.gets * 3 + a.likes * 2 + a.commentCount); });
    } else if (sort === 'recommend') {
        /* ★★★ 2026-11-11 个性化推荐：热度衰减 × 分类亲和度 */
        var _ruid = '';
        try { _ruid = String(_reqUid(req) || ''); } catch (eU) {}
        all.sort(function (a, b) {
            return _recScore(_ruid, 'osb', b, b.gets * 3 + b.likes * 2 + b.commentCount) -
                   _recScore(_ruid, 'osb', a, a.gets * 3 + a.likes * 2 + a.commentCount);
        });
    }
    var total = all.length;
    var slice = all.slice((page - 1) * pageSize, page * pageSize);
    res.json({ success: true, list: slice, total: total, page: page, pageSize: pageSize });
});

/* ★★★ 2026-11-09 作品元信息 + 继承树（官方 works API，无 cookie 也读得，
   实测字段：description/type/parent_id/parent_user_name/orientation/screenshot_cover_url） */
var _wmCache = new Map();   // workId -> {at, meta}
async function _workMetaGet(workId) {
    var key = String(workId || '').replace(/[^0-9]/g, '');
    if (!key) return null;
    var c = _wmCache.get(key);
    if (c && Date.now() - c.at < 600000) return c.meta;
    var meta = null;
    try {
        var ctl = new AbortController();
        var tid = setTimeout(function () { ctl.abort(); }, 4000);
        var r = await fetch('https://api.codemao.cn/creation-tools/v1/works/' + key, {
            headers: { 'User-Agent': 'Mozilla/5.0', 'Accept': 'application/json', 'Referer': 'https://www.codemao.cn/' },
            signal: ctl.signal
        });
        clearTimeout(tid);
        var j = await r.json().catch(function () { return null; });
        var w = j && j.data ? j.data : j;
        if (w && !w.error_code) {
            meta = {
                id: key,
                name: String(w.work_name || '').slice(0, 60),
                intro: String(w.description || '').slice(0, 2000),
                editorType: String(w.type || w.ide_type || '').toUpperCase(),
                orientation: String(w.orientation || ''),
                parentId: Number(w.parent_id) || 0,
                parentUserName: String(w.parent_user_name || '').slice(0, 40),
                authorId: (w.user_info && w.user_info.id) ? String(w.user_info.id) : '',
                authorName: String((w.user_info && w.user_info.nickname) || '').slice(0, 40),
                uiAvatar: String((w.user_info && w.user_info.avatar) || '').slice(0, 300),
                cover: String(w.screenshot_cover_url || w.preview || '').slice(0, 300),
                playerUrl: String(w.player_url || '').slice(0, 300)
            };
        }
    } catch (e) {}
    _wmCache.set(key, { at: Date.now(), meta: meta });
    if (_wmCache.size > 500) { var cut = Date.now() - 900000; var ks = []; _wmCache.forEach(function (v, k) { if (v.at < cut) ks.push(k); }); ks.forEach(function (k) { _wmCache.delete(k); }); }
    return meta;
}
/* 继承链：沿 parent_id 向上递归（≤6 层，防环，逐级并行串行皆可） */
async function _workInheritChain(workId) {
    var chain = [];
    var seen = {};
    var cur = String(workId || '').replace(/[^0-9]/g, '');
    for (var i = 0; i < 6 && cur && !seen[cur]; i++) {
        seen[cur] = 1;
        var m = await _workMetaGet(cur);
        if (!m) break;
        if (i > 0) {
            var _fc = null;
            try { _fc = _ccFacesOf(m.authorId, m.uiAvatar || ''); } catch (eF) {}
            chain.push({ id: m.id, name: m.name, authorName: m.authorName || m.parentUserName || '', editorType: m.editorType,
                         authorId: m.authorId || '',
                         ccUid: (_fc && _fc.ccUid) || '',
                         avatar: (_fc && _fc.avatar) || m.uiAvatar || '',
                         avatar2: (_fc && _fc.avatar2) || '' });
        }
        if (!m.parentId) break;
        cur = String(m.parentId);
    }
    return chain;
}
// 详情：GET /api/opensource/detail/:id（含 xml/vars/readme 全量，供获取与渲染）
app.get('/api/opensource/detail/:id', async function (req, res) {
    var p = readOsbPost(req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    /* ★★ 2026-11-08：补双头像的第二张（编程猫大头像 + pickcat 小头像）。
       写入帖子时保留的 authorAvatar2 优先；没有就现地从作者的双身份资料取。 */
    try {
        if (p && !p.authorAvatar2) {
            var _au = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, p.authorId); });
            if (_au) {
                var _a2 = '';
                try {
                    var _id2 = _ccIdentitiesOf(_au.id) || [];
                    _id2.forEach(function (id2) {
                        if (!_a2 && id2 && id2.profile && id2.profile.avatar) _a2 = String(id2.profile.avatar);
                    });
                } catch (e) {}
                if (!_a2 && _au.pc && _au.pc.avatar) _a2 = String(_au.pc.avatar);
                if (_a2) p.authorAvatar2 = _a2;
            }
        }
    } catch (e) {}
    /* ★★★ 2026-11-09：开源作品帖附带作品元信息 + 继承树（官方 API 实时抓，带缓存） */
    var _wmOut = null, _chainOut = [];
    try {
        var _wid = p && (p.sourceType === 'work' || (Array.isArray(p.parts) && p.parts.some(function (x) { return x && x.kind === 'work'; })))
            ? String((p.source && p.source.projectId) || '') : '';
        if (/^\d+$/.test(_wid)) {
            _wmOut = await _workMetaGet(_wid);
            _chainOut = await _workInheritChain(_wid);
        }
    } catch (e) {}
    res.json({ success: true, post: p, workMeta: _wmOut, inheritChain: _chainOut });
});

// 编辑：POST /api/opensource/update/:id（仅作者）
app.post('/api/opensource/update/:id', function (req, res) {
    var p = readOsbPost(req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var body = req.body || {};
    var uid = String(body.uid || '');
    if (!uid || !_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
    if (!_ccUidEq(uid, p.authorId)) return res.status(403).json({ success: false, msg: '只有作者才能编辑' });
    if (!rateLimit('osb_upd_' + uid, 20, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '操作太频繁' });
    if (body.title !== undefined) {
        var t = _osbCleanText(body.title, 60);
        if (!t) return res.status(400).json({ success: false, msg: '标题不能为空' });
        p.title = checkModeration(t, '开源积木标题').masked.slice(0, 60);
    }
    /* ★ 2026-10-24：作品帖标题统一 = 官方作品名 —— 编辑时不接受自定义标题
       （换绑下面会再覆盖一次；不换绑这里也要强制回来）。 */
    if ((p.sourceType === 'work' || body.sourceType === 'work') && p.source && p.source.projectName) {
        p.title = checkModeration(String(p.source.projectName).slice(0, 60), '开源积木标题').masked;
    }
    if (body.intro !== undefined) p.intro = checkModeration(_osbCleanText(body.intro, 200), '开源积木简介').masked.slice(0, 200);
    if (body.readme !== undefined) {
        var rd = String(body.readme || '').slice(0, 20000);
        if (!rd.trim()) return res.status(400).json({ success: false, msg: 'README 不能为空' });
        p.readme = checkModeration(rd, '开源积木README').masked;
    }
    if (body.sourceType === 'backpack' && body.source) {
        /* ★ 背包帖编辑：允许重选背包素材（与 create 同一套清洗） */
        var _bpUrlOkU = function (u) { return /^https:\/\//.test(String(u || '')) && /(bcmcdn\.com|codemao\.cn)\//.test(String(u || '')); };
        var sbpU = body.source;
        if (!_bpUrlOkU(sbpU.resourceUrl)) return res.status(400).json({ success: false, msg: '背包素材 resource_url 非法' });
        p.sourceType = 'backpack';
        p.source = {
            itemId: String(sbpU.itemId || '').replace(/[^0-9]/g, '').slice(0, 20),
            groupId: String(sbpU.groupId || '').replace(/[^0-9]/g, '').slice(0, 20),
            groupName: _osbCleanText(sbpU.groupName, 40),
            name: _osbCleanText(sbpU.name, 60) || '背包素材',
            resourceUrl: String(sbpU.resourceUrl).slice(0, 500),
            previewUrl: _bpUrlOkU(sbpU.previewUrl) ? String(sbpU.previewUrl).slice(0, 500) : '',
            version: _osbCleanText(sbpU.version, 20) || '4.11.20'
        };
        p.xml = ''; p.vars = []; p.pv = ''; p.w = 0; p.h = 0; p.bytes = 0;
        /* ★ 2026-10-24：换绑作品后标题也要跟着统一 = 新作品官方名 */
        if (p.source.projectName) p.title = checkModeration(String(p.source.projectName).slice(0, 60), '开源积木标题').masked;
    }
    if (body.xml !== undefined) {
        var xml = String(body.xml || '');
        if (!_mybXmlOk(xml)) return res.status(400).json({ success: false, msg: '积木段数据非法' });
        p.xml = xml;
        p.vars = Array.isArray(body.vars) ? body.vars.slice(0, 200) : (p.vars || []);
        p.bytes = _mybPayloadBytes(p.xml, p.vars);
        var pvh2 = String(body.pv || '').replace(/[^0-9a-f]/g, '').slice(0, 32);
        if (pvh2 && _mybPvGet(pvh2)) { p.pv = pvh2; }
        else {
            var blk = body.block || {};
            if (blk.html) {
                var cb3 = null;
                try { cb3 = blockSanitize.cleanBlock({ html: blk.html, css: blk.css, w: blk.w, h: blk.h }); } catch (e) { cb3 = null; }
                if (cb3 && cb3.html) {
                    var pv2 = _mybPvPut(cb3);
                    if (pv2) { p.pv = pv2; p.w = Number(cb3.w) || p.w; p.h = Number(cb3.h) || p.h; }
                }
            }
        }
    }
    writeOsbPost(p);
    res.json({ success: true, post: _osbCard(p) });
});

// 删除：POST /api/opensource/delete/:id（作者本人或管理员）
app.post('/api/opensource/delete/:id', function (req, res) {
    var p = readOsbPost(req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var uid = String((req.body || {}).uid || '');
    var isAdmin = false;
    try { isAdmin = !!verifyAdmin(req); } catch (e) {}
    if (!isAdmin) {
        if (!uid || !_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作' });
        if (!_ccUidEq(uid, p.authorId)) return res.status(403).json({ success: false, msg: '只有作者才能删除' });
    }
    try { fs.unlinkSync(_osbPath(p.id)); } catch (e) {}
    try { scanMybPvGc(); } catch (e) {}
    res.json({ success: true });
});

// 点赞：POST /api/opensource/like/:id {uid}
app.post('/api/opensource/like/:id', function (req, res) {
    var p = readOsbPost(req.params.id);
    try { _affTrack(String((req.body || {}).uid || ''), 'osb', p.category, 3); } catch (eA) {}
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var uid = String((req.body || {}).uid || '');
    if (!uid || !_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境操作' });
    var idx = p.likedUsers.indexOf(uid);
    var liked;
    if (idx >= 0) { p.likedUsers.splice(idx, 1); liked = false; }
    else { p.likedUsers.push(uid); liked = true; p.likeHistory.push({ uid: uid, at: Date.now() }); }
    writeOsbPost(p);
    // ★ 2026-10-06：点赞通知作者
    if (liked && !_ccUidEq(p.authorId, uid)) {
        try {
            addNotification({
                toUserId: p.authorId, type: 'osb_like', title: '你的开源积木被点赞了',
                body: nicknameOf(uid) + ' 点赞了你的开源积木《' + (p.title || '积木') + '》',
                link: '/osb/' + p.id, postLink: '/osb/' + p.id, postTitle: p.title || '积木',
                fromUid: String(uid), fromNickname: nicknameOf(uid)
            });
        } catch (e) {}
    }
    res.json({ success: true, likes: p.likedUsers.length, liked: liked });
});

// 评论：GET /api/opensource/comments/:id
app.get('/api/opensource/comments/:id', function (req, res) {
    var p = readOsbPost(req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var uid = _reqUid(req);
    res.json({
        success: true,
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，不再依赖推送的过期缓存） */
comments: p.comments || [],
        likes: (p.likedUsers || []).length,
        liked: uid ? (p.likedUsers || []).some(function (x) { return _ccUidEq(x, uid); }) : false,   // ★ CC 层 v2
        gets: p.gets || 0
    });
});
// 发评论：POST /api/opensource/comment/:id（楼中楼，同招募帖）
app.post('/api/opensource/comment/:id', function (req, res) {
    var p = readOsbPost(req.params.id);
    try { _affTrack(String((req.body || {}).uid || ''), 'osb', p.category, 2); } catch (eA) {}
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var body = req.body || {};
    var uid = String(body.uid || '');
    var hasText = body.text && String(body.text).trim();
    if (!uid || !hasText) return res.status(400).json({ success: false, msg: '缺少用户或评论内容' });
    if (!_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作：请从已登录环境评论' });
    if (!rateLimit('osb_cmt_' + uid, 30, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '评论太频繁，请稍后再试' });
    var cleanText = checkModeration(String(body.text).trim().slice(0, 500), '开源积木评论').masked;
    var now = new Date();
    var pad = function (n) { return String(n).padStart(2, '0'); };
    var comment = {
        id: 'c' + Date.now() + '_' + Math.random().toString(36).substr(2, 5),
        uid: String(uid),
        nickname: String(body.nickname || '匿名').replace(/[<>"'`]/g, '').slice(0, 30) || '匿名',
        avatar: safeImgUrl(body.avatar),
        level: (typeof body.level === 'number') ? body.level : 0,
        levelImage: safeImgUrl(body.levelImage),
        text: cleanText,
        parentId: body.parentId ? String(body.parentId).slice(0, 100) : '',
        replyToUid: body.replyToUid ? String(body.replyToUid).slice(0, 50) : '',
        replyToNickname: body.replyToNickname ? String(body.replyToNickname).replace(/[<>"'`]/g, '').slice(0, 30) : '',
        createdAt: now.getTime(),
        date: now.getFullYear() + '-' + pad(now.getMonth() + 1) + '-' + pad(now.getDate()) + ' ' + pad(now.getHours()) + ':' + pad(now.getMinutes())
    };
    p.comments.push(comment);
    writeOsbPost(p);
    // ★ 2026-10-06：评论通知作者 / 被回复者
    try {
        var _ot = (comment.replyToUid && !_ccUidEq(comment.replyToUid, uid)) ? String(comment.replyToUid) : (!_ccUidEq(p.authorId, uid) ? String(p.authorId) : '');
        if (_ot) addNotification({
            toUserId: _ot, type: 'osb_comment',
            title: comment.replyToUid ? '你的评论收到回复' : '你的开源积木收到新评论',
            body: comment.nickname + ' 在《' + (p.title || '积木') + '》' + (comment.replyToUid ? '回复了你：' : '评论道：') + cleanText.slice(0, 60),
            link: '/osb/' + p.id, postLink: '/osb/' + p.id, postTitle: p.title || '积木',
            fromUid: String(uid), fromNickname: comment.nickname, replyText: cleanText.slice(0, 80)
        });
    } catch (e) {}
    res.json({ success: true, comment: comment, commentCount: p.comments.length });
});
// 删评论：DELETE /api/opensource/comment/:id/:cid（本人或帖作者）
app.delete('/api/opensource/comment/:id/:cid', function (req, res) {
    var p = readOsbPost(req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var uid = String((req.body || {}).uid || (req.query || {}).uid || '');
    var c = (p.comments || []).find(function (x) { return x.id === req.params.cid; });
    if (!c) return res.status(404).json({ success: false, msg: '评论不存在' });
    if (!uid || !_reqSelf(req, uid)) return res.status(403).json({ success: false, msg: '无权操作' });
    if (!_ccUidEq(uid, c.uid) && !_ccUidEq(uid, p.authorId)) {
        return res.status(403).json({ success: false, msg: '只能删除自己的评论或该帖作者的评论' });
    }
    // 连同以其为父的回复一起删
    p.comments = p.comments.filter(function (x) { return x.id !== req.params.cid && x.parentId !== req.params.cid; });
    writeOsbPost(p);
    res.json({ success: true, commentCount: p.comments.length });
});

// ★ 获取：POST /api/opensource/get/:id —— 写入获取者「我的积木」云库（来源=帖作者），
//   gets 统计 + 帖作者 消息中心 + 邮件。镜像 myb/share/claim。
/* ★★★ 2026-11-10 补「发作品发不了」根因：页面发布器要调
   GET /api/opensource/work-check?projectId=X 校验编辑器类型，服务端从来没这个路由 → 404 →
   卡片永远标不了绿、类型校验失败 → 用户点发布被「请先选一个作品」拦住。
   数据源：官方 creation-tools 代理（_workMetaGet 带缓存）。 */
app.get('/api/opensource/work-check', function (req, res) {
    var pid = String(req.query.projectId || '').replace(/[^0-9]/g, '');
    if (!pid) return res.json({ success: false, msg: '缺 projectId' });
    _workMetaGet(pid).then(function (w) {
        if (!w) return res.json({ success: false, msg: '未找到作品' });
        res.json({ success: true, info: {
            type: String(w.editorType || ''),
            name: String(w.name || ''),
            thumb: String(w.cover || '')
        } });
    }).catch(function (e) {
        res.json({ success: false, msg: String((e && e.message) || e) });
    });
});

app.post('/api/opensource/get/:id', function (req, res) {
    var uid = _mybUid(req);
    if (!uid) return res.status(401).json({ success: false, code: 'NOAUTH', msg: '请先登录编程猫账号（需要 CodeChat 扩展）' });
    if (!rateLimit('osb_get_' + uid, 20, 60000)) return res.status(429).json({ success: false, msg: '操作过于频繁，请稍后再试' });
    var p = readOsbPost(req.params.id);
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    if (_ccUidEq(uid, p.authorId)) return res.status(400).json({ success: false, msg: '这是你自己的开源积木' });
    /* ★ 背包来源帖：不写「我的积木」云库 —— 扩展流程为两段式：
       ① confirm 缺省 = 查重（getUids 有 uid → duplicated:true，不计数不通知）；
       ② 扩展把素材加入编程猫背包成功后带 confirm:true 再调一次 = 计数+通知。
       （绝不能先计数后入库 —— 入库失败会虚增 gets；也绝不能不查重 —— 狂点会塞一背包重复素材） */
    if (p.sourceType === 'backpack') {
        var mat = p.source || {};
        if (!mat.resourceUrl) return res.status(410).json({ success: false, msg: '该帖的背包素材数据已失效' });
        var confirmBp = (req.body && req.body.confirm === true);
        var alreadyBp = p.getUids.indexOf(uid) >= 0;
        if (!confirmBp) {
            return res.json({
                success: true, backpack: true, duplicated: alreadyBp, gets: p.gets || 0,
                material: { name: mat.name || p.title, resourceUrl: mat.resourceUrl, previewUrl: mat.previewUrl || '', version: mat.version || '4.11.20' }
            });
        }
        var firstBp = !alreadyBp;
        if (!firstBp) {
            /* ★ confirm 幂等：同一用户重复确认（狂点竞态）不重复计数 */
            return res.json({
                success: true, backpack: true, duplicated: true, gets: p.gets || 0,
                material: { name: mat.name || p.title, resourceUrl: mat.resourceUrl, previewUrl: mat.previewUrl || '', version: mat.version || '4.11.20' }
            });
        }
        p.getUids.push(uid);
        try { _affTrack(uid, 'osb', p.category, 5); } catch (eA) {}
        p.gets = (p.gets || 0) + 1;
        writeOsbPost(p);
        var meBp = _mybUserName(uid);
        console.log('[OSB] 背包素材被获取: ' + p.title + ' by=' + uid + ' author=' + p.authorId);
        if (firstBp) {
            try {
                addNotification({
                    toUserId: p.authorId, type: 'osb_get', title: '你的开源积木被获取',
                    body: '《' + p.title + '》被 ' + meBp.nickname + ' 添加到 TA 的编程猫背包（累计 ' + p.gets + ' 次）',
                    link: '/osb/' + p.id, name: p.title, byUid: uid, byName: meBp.nickname
                });
                sendEmailToUser(p.authorId, '【CodeChat】你的开源积木被获取', function (rc, s) {
                    return renderOsbGetEmailHtml({ name: rc.name, blockName: p.title, byName: meBp.nickname, gets: p.gets, link: s + '/osb/' + p.id });
                }, 'notify').catch(function () {});
            } catch (e) {}
        }
        return res.json({
            success: true, backpack: true, duplicated: !firstBp, gets: p.gets,
            material: { name: mat.name || p.title, resourceUrl: mat.resourceUrl, previewUrl: mat.previewUrl || '', version: mat.version || '4.11.20' }
        });
    }
    /* ★★★ 2026-11-08 多部件获取：有 parts[] 时逐项入库（可混合积木 + 背包素材） */
    var _pParts = Array.isArray(p.parts) ? p.parts : [];
    /* ★★★ 2026-11-10 混发获取支持【多选】：页面可传 partIndexes[]，
       只处理被勾选的部件（积木段入库 + 背包清单都按它过滤）。 */
    var _selRaw = (req.body && Array.isArray(req.body.partIndexes) && req.body.partIndexes.length) ? req.body.partIndexes : null;
    var _selSet = null;
    if (_selRaw) { _selSet = {}; _selRaw.forEach(function (x) { _selSet[Number(x)] = 1; }); }
    function _selOk(i) { return !_selSet || _selSet[i] === 1; }
    var _pPartsSel = _selSet ? _pParts.filter(function (x, ix) { return _selOk(ix); }) : _pParts;
    if (_pParts.length) {
        /* ★★★ 2026-11-08 多选帖背包段两阶段：
           带 backpack 段且未 confirm → 【不入库不计数】，只返回素材清单，
           让扩展先把它们写进编程猫背包，成功后再带 confirm:true 回来真正入库。
           旧逻辑第一次就把 myb 段写进云库并计数，后面的 confirm 又会被去重跳过
           → 背包段永远没人入。 */
        var _confirmParts = (req.body && req.body.confirm === true);
        var _bpPending = _pPartsSel.filter(function (x) { return x && x.kind === 'backpack' && x.source && x.source.resourceUrl; });
        /* ★★★ 2026-11-09 根治「点获取立刻提示已添加但什么都没有」：
           旧代码阶段1提前 return（不入库不计数），而旧版扩展不懂 needConfirm
           → 拿到 success:true 直接报“已添加” → 用户实际什么都没拿到。
           现在：阶段1 照常入库 myb 段 + 计数（任何客户端拿到 success 都是真成功）；
           响应里附带 needConfirm 标志，新版扩展继续 relay 入背包后 confirm；
           confirm 阶段靠 (postId,partIndex) 去重 → 不重复入库不重复计数（幂等）。 */
        var _doc2 = _mybRead(uid);
        var _made = [];
        var _bpMats = [];
        var _needBytes = 0;
        _pPartsSel.forEach(function (pt) {
            if (pt && pt.kind === 'myb') _needBytes += _mybPayloadBytes(String(pt.xml || ''), pt.vars || []);
        });
        if (_doc2.blocks.length + _pPartsSel.length > MYB_MAX_ITEMS) return res.status(413).json({ success: false, code: 'QUOTA', msg: '积木段数量已达上限（' + MYB_MAX_ITEMS + ' 段）' });
        if (_mybUsed(_doc2) + _needBytes > MYB_QUOTA) return res.status(413).json({ success: false, code: 'QUOTA', msg: '云积木容量不足', usedBytes: _mybUsed(_doc2), quotaBytes: MYB_QUOTA });
        var _me2 = _mybUserName(uid);
        var _dupAny = false;
        var _fresh = 0;   /* ★ 2026-11-09 本次调用真正新入库的 myb 段数（计数依据） */
        _pParts.forEach(function (pt, _i) {
            if (!pt) return;
            if (!_selOk(_i)) return;   /* ★ 多选：未勾选的部件不处理 */
            if (pt.kind === 'backpack') {
                var _src2 = pt.source || {};
                if (!_src2.resourceUrl) return;
                /* ★★ 2026-11-09 修「背包预览图消失」：发布时没存 previewUrl 的，
                   用段自巷后台渲染回填的 pv 生成代理封面补上 */
                var _pvOut = _src2.previewUrl || '';
                _bpMats.push({ name: _src2.name || p.title, roleName: _src2.roleName || '', resourceUrl: _src2.resourceUrl, previewUrl: _pvOut, version: _src2.version || '4.11.20', groupId: _src2.groupId || '', partIndex: _i });
                return;
            }
            /* 同帖同部件去重：已有则跳过 */
            var _ex2 = (_doc2.blocks || []).find(function (b) { return b && b.source && b.source.kind === 'other' && b.source.postId === p.id && b.source.partIndex === _i; });
            if (_ex2) {
                /* ★★★ 2026-11-09 根治「明明成功却提示已添加过」：
                   confirm 阶段去重命中的往往是【本次流程阶段1 刚入库的那段】，
                   不是历史重复。按 createdAt 区分：90s 内入库的 = 本次流程，不置 _dupAny。 */
                var _justNow = (Date.now() - Number(_ex2.createdAt || 0)) < 90000;
                if (!_justNow) _dupAny = true;
                _ex2._preexisting = _justNow ? 0 : 1;
                _made.push(_ex2);
                return;
            }
            var _it2 = {
                id: _mybNewId(),
                name: _mybCleanName(pt.name || (p.title + ' ' + (_i + 1)), p.title),
                xml: String(pt.xml || ''), vars: Array.isArray(pt.vars) ? pt.vars.slice(0, 200) : [],
                w: Number(pt.w) || 0, h: Number(pt.h) || 0,
                pv: String(pt.pv || ''),
                source: _mybCleanSource({
                    kind: 'other', uid: p.authorId,
                    nickname: p.authorNickname || p.authorName || '',
                    avatar: p.authorAvatar || '',
                    projectId: (p.source && p.source.projectId) || '',
                    projectName: (p.source && p.source.projectName) || '',
                    projectThumb: (p.source && p.source.projectThumb) || ''
                }),
                bytes: _mybPayloadBytes(String(pt.xml || ''), pt.vars || []),
                shareCode: null, createdAt: Date.now(), updatedAt: Date.now()
            };
            _it2.source.postId = String(p.id).replace(/[^0-9A-Za-z_]/g, '').slice(0, 40);
            _it2.source.partIndex = _i;
            _doc2.blocks.unshift(_it2);
            _made.push(_it2);
            _fresh++;
        });
        if (!_made.length && !_bpMats.length) return res.status(410).json({ success: false, msg: '该帖的积木数据已失效' });
        _mybWrite(uid, _doc2);
        /* ★★ 2026-11-09：计数守卫——本次真的新入库了 myb 段，或这是 confirm 调用时才计数；
           否则纯背包 mixed 帖会被阶段1/confirm 各计一次（双计）。 */
        /* ★★★ 2026-11-09 计数精确化：只对【首次获取者】+1（getUids 判定），
           且需本次真有新入库 myb 段或这是 confirm 调用（纯背包段在 confirm 才计）。
           修复：阶段1 计数后 confirm/重复调用再次计数（gets 虚增）。 */
        var _firstTime = p.getUids.indexOf(uid) < 0;
        if (_firstTime && (_fresh > 0 || _confirmParts)) {
            p.gets = (p.gets || 0) + 1;
            p.getUids.push(uid);
        try { _affTrack(uid, 'osb', p.category, 5); } catch (eA) {}
            writeOsbPost(p);
            try { scanMybPvGc(); } catch (e) {}
            console.log('[OSB] 被获取(多部件 x' + _pParts.length + '): ' + p.title + ' by=' + uid);
            try {
                addNotification({
                    toUserId: p.authorId, type: 'osb_get', title: '你的开源积木被获取',
                    body: '《' + p.title + '》被 ' + _me2.nickname + ' 保存到 TA 的「我的积木」（累计 ' + p.gets + ' 次）',
                    link: '/osb/' + p.id, name: p.title, byUid: uid, byName: _me2.nickname
                });
            } catch (e) {}
        }
        return res.json({
            success: true, items: _made, item: _made[0] || null,
            backpackMaterials: _bpMats, multi: true, confirmed: !!_confirmParts,
            needConfirm: (_bpPending.length > 0 && !_confirmParts),
            /* ★★★ 2026-11-09 修「明明成功添加却提示已添加过」：
               旧判定把【背包段去重】也算进 _dupAny → myb 段实际是新入库的，
               confirm 阶段却报 duplicated=true → 页面显示「你已获取过」。
               现在：只有【本次没有任何新入库的 myb 段】才算重复获取。 */
            duplicated: _dupAny && _made.every(function (x) { return x && x._preexisting; }), gets: p.gets,
            usedBytes: _mybUsed(_doc2), quotaBytes: MYB_QUOTA
        });
    }
    var xml = String(p.xml || '');
    if (!_mybXmlOk(xml)) return res.status(410).json({ success: false, msg: '该帖的积木数据已失效' });
    var vars = Array.isArray(p.vars) ? p.vars.slice(0, 200) : [];
    var bytes = _mybPayloadBytes(xml, vars);
    var doc = _mybRead(uid);
    if (doc.blocks.length >= MYB_MAX_ITEMS) return res.status(413).json({ success: false, code: 'QUOTA', msg: '积木段数量已达上限（' + MYB_MAX_ITEMS + ' 段）' });
    var used = _mybUsed(doc);
    if (used + bytes > MYB_QUOTA) return res.status(413).json({ success: false, code: 'QUOTA', msg: '云积木容量不足', usedBytes: used, quotaBytes: MYB_QUOTA, needBytes: bytes });
    // 去重：同一帖只入一次库（重复获取返回既有项，不再通知）
    var exist = (doc.blocks || []).find(function (b) { return b && b.source && b.source.kind === 'other' && b.source.postId === p.id; });
    if (exist) {
        return res.json({ success: true, item: exist, duplicated: true, usedBytes: _mybUsed(doc), quotaBytes: MYB_QUOTA });
    }
    var me = _mybUserName(uid);
    var item = {
        id: _mybNewId(),
        name: _mybCleanName(p.title, ''),
        xml: xml, vars: vars,
        w: Number(p.w) || 0, h: Number(p.h) || 0,
        pv: String(p.pv || ''),
        source: _mybCleanSource({
            kind: 'other',
            uid: p.authorId,
            nickname: p.authorNickname || p.authorName || '',
            avatar: p.authorAvatar || '',
            projectId: (p.source && p.source.projectId) || '',
            projectName: (p.source && p.source.projectName) || '',
            projectThumb: (p.source && p.source.projectThumb) || ''
        }),
        bytes: bytes, shareCode: null,
        createdAt: Date.now(), updatedAt: Date.now()
    };
    // postId 用于去重（_mybCleanSource 不含该字段，这里单独追加并做白名单清洗）
    item.source.postId = String(p.id).replace(/[^0-9A-Za-z_]/g, '').slice(0, 40);
    doc.blocks.unshift(item);
    _mybWrite(uid, doc);
    p.gets = (p.gets || 0) + 1;
    if (p.getUids.indexOf(uid) < 0) p.getUids.push(uid);
        try { _affTrack(uid, 'osb', p.category, 5); } catch (eA) {}
    writeOsbPost(p);
    try { scanMybPvGc(); } catch (e) {}
    console.log('[OSB] 被获取: ' + p.title + ' by=' + uid + ' author=' + p.authorId);
    // 通知帖作者：消息中心 + 邮件
    try {
        addNotification({
            toUserId: p.authorId, type: 'osb_get', title: '你的开源积木被获取',
            body: '《' + p.title + '》被 ' + me.nickname + ' 保存到 TA 的「我的积木」（累计 ' + p.gets + ' 次）',
            link: '/osb/' + p.id, name: p.title, byUid: uid, byName: me.nickname
        });
        sendEmailToUser(p.authorId, '【CodeChat】你的开源积木被获取', function (rc, s) {
            return renderOsbGetEmailHtml({ name: rc.name, blockName: p.title, byName: me.nickname, gets: p.gets, link: s + '/osb/' + p.id });
        }, 'notify').catch(function () {});
    } catch (e) {}
    res.json({ success: true, item: item, gets: p.gets, usedBytes: _mybUsed(doc), quotaBytes: MYB_QUOTA });
});

// OSB 公开预览（游客可看列表缩略图，不需要登录）：POST /api/opensource/preview {hashes:[...]}
app.post('/api/opensource/preview', function (req, res) {
    var hs = (req.body && req.body.hashes) || [];
    if (!Array.isArray(hs)) hs = [];
    var out = {};
    for (var i = 0; i < hs.length && i < 60; i++) {
        var h = String(hs[i] || '').replace(/[^0-9a-f]/g, '').slice(0, 32);
        if (!h || out[h] !== undefined) continue;
        var z = _mybPvGet(h);
        if (z) out[h] = z;
    }
    res.json({ success: true, pv: out });
});

/* ══════════════════════════════════════════════════════════════════════════
 * 官网论坛 v1（2026-10-06）
 * 数据：codemao_data/forum_sections.json / forum_posts.json / forum_comments.json
 *       codemao_data/forum_images/*（正文配图 & 封面）
 * 权限三级：游客（公开只读）/ 普通用户（登录 cookie 身份，服务端取，不信 body）
 *           管理员（verifyAdmin —— 复用 CodeChat 管理员令牌）
 * 统一前缀 /api/forum/，成功 {success:true,...}，失败 {success:false,msg}
 * ══════════════════════════════════════════════════════════════════════════ */
var FORUM_IMG_DIR = path.join(DATA_DIR, 'forum_images');
try { if (!fs.existsSync(FORUM_IMG_DIR)) fs.mkdirSync(FORUM_IMG_DIR, { recursive: true }); } catch (e) {}
var FORUM_IMG_MAX = Math.round(1.5 * 1024 * 1024);   // 1.5MB
var FORUM_TITLE_MAX = 80;
var FORUM_BODY_MAX = 20000;
var FORUM_CMT_MAX = 500;

var FORUM_DEFAULT_SECTIONS = [
    { name: '讨论', desc: '随便聊，正经讨论都放这', icon: 'chat' },
    { name: '求助', desc: '卡住了？把你的问题发出来', icon: 'bug' },
    { name: '普通', desc: '日常分享与杂谈', icon: 'coffee' },
    { name: '展示', desc: '作品、教程与成果展示', icon: 'announce' }
];

function _fRead(name, def) {
    try { var d = JSON.parse(fs.readFileSync(path.join(DATA_DIR, name + '.json'), 'utf8')); return Array.isArray(d) ? d : (def || []); }
    catch (e) { return def || []; }
}
function _fWrite(name, d) {
    try { fs.writeFileSync(path.join(DATA_DIR, name + '.json'), JSON.stringify(d, null, 2), 'utf8'); }
    catch (e) { console.log('[FORUM] write fail ' + name + ': ' + e.message); }
}
function _fSections() {
    var s = _fRead('forum_sections', null);
    if (!s || !s.length) {
        s = FORUM_DEFAULT_SECTIONS.map(function (x, i) {
            return { id: 'sec_' + (i + 1), name: x.name, desc: x.desc, icon: x.icon, order: i, createdAt: Date.now() };
        });
        _fWrite('forum_sections', s);
    }
    return s.slice().sort(function (a, b) { return (Number(a.order) || 0) - (Number(b.order) || 0); });
}
function _fPosts() { return _fRead('forum_posts', []); }
function _fComments() { return _fRead('forum_comments', []); }
function _fSecMap() { var m = {}; _fSections().forEach(function (s) { m[s.id] = s; }); return m; }
function _fUser(uid) {
    var u = null;
    try { u = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, uid); }); } catch (e) {}   // ★ CC 层 v2
    return { id: String(uid), nickname: (u && u.nickname) || ('用户' + uid), avatar: (u && u.avatar) || '', level: (u && u.level) || 0 };
}
function _fNid(pfx) { return pfx + Date.now().toString(36) + Math.random().toString(36).slice(2, 7); }

/* ★ wr54：帖子 ID 精简（用户 2026-10-11 要求）—— 8 字符、仅大小写字母。
 *   只对**新创建**的帖子生效；历史 ID 一律保持原样（改旧 ID 会打断所有已分享的链接和引用）。
 *   四类帖子统一走这里：评作品帖 / 招募帖 / 开源积木 / 论坛帖。 */
function _shortPostId() {
    var CH = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz';
    var s = '';
    for (var i = 0; i < 8; i++) s += CH[crypto.randomInt(CH.length)];
    return s;
}
function _uniqShortPostId(taken) {
    for (var i = 0; i < 30; i++) {
        var s = _shortPostId();
        try { if (!taken(s)) return s; } catch (e) { return s; }
    }
    return _shortPostId();
}
// 昵称快查（通知文案用；找不到就退化为“用户<id>”）
function nicknameOf(uid) { try { return _fUser(uid).nickname; } catch (e) { return '用户' + uid; } }
// 正文清洗：允许 Markdown 原文（含反引号/引号），只剔除可执行标签与事件属性
function _fCleanBody(s, max) {
    var t = String(s == null ? '' : s);
    t = t.replace(/<\s*\/?\s*(script|iframe|object|embed|style|link|meta|form|base|svg|math)\b[^>]*>/gi, '');
    t = t.replace(/\son[a-z]+\s*=/gi, ' data-x=');
    t = t.replace(/(href|src)\s*=\s*(['"])\s*javascript:[^'"]*\2/gi, '$1="#"');
    return t.slice(0, max || FORUM_BODY_MAX);
}
function _fCleanLine(s, max) { return String(s == null ? '' : s).replace(/[<>"'`]/g, '').trim().slice(0, max || 60); }
// 封面：允许本站论坛图床相对路径（/api/forum/images/xxx）或白名单外链绝对地址
function _fCover(u) {
    var s = String(u == null ? '' : u).trim();
    if (/^\/api\/forum\/images\/[A-Za-z0-9._-]+$/.test(s)) return s;
    return safeImgUrl(s);
}
function _fExcerpt(md) {
    var t = String(md || '')
        .replace(/```[\s\S]*?```/g, ' ')
        .replace(/!\[[^\]]*\]\([^)]*\)/g, ' ')
        .replace(/\[([^\]]*)\]\([^)]*\)/g, '$1')
        .replace(/[#>*_`~\-]+/g, ' ')
        .replace(/\s+/g, ' ')
        .trim();
    return t.slice(0, 120);
}
function _fFmt(ts) {
    try {
        var d = new Date(ts), p = function (n) { return String(n).padStart(2, '0'); };
        return d.getFullYear() + '-' + p(d.getMonth() + 1) + '-' + p(d.getDate()) + ' ' + p(d.getHours()) + ':' + p(d.getMinutes());
    } catch (e) { return ''; }
}
function _fAgo(ts) {
    try {
        var s = Math.max(0, Math.floor((Date.now() - ts) / 1000));
        if (s < 60) return '刚刚';
        if (s < 3600) return Math.floor(s / 60) + ' 分钟前';
        if (s < 86400) return Math.floor(s / 3600) + ' 小时前';
        if (s < 86400 * 30) return Math.floor(s / 86400) + ' 天前';
        return _fFmt(ts);
    } catch (e) { return ''; }
}
// ★ 2026-10-06：收集一个帖子用到的论坛图床文件名（正文里的 ![](/api/forum/images/x) 与封面）
function _forumPostImageNames(p) {
    var out = {};
    function scan(t) {
        var s = String(t || '');
        var re = /\/api\/forum\/images\/([A-Za-z0-9._-]+)/g, m;
        while ((m = re.exec(s))) out[m[1]] = 1;
    }
    if (!p) return [];
    scan(p.cover);
    scan(p.content);
    return Object.keys(out);
}
// 删除这批图片；仍被其它帖子引用的不删（防共用图误删）
function _forumDeleteImages(names, otherPosts) {
    var used = {};
    (otherPosts || []).forEach(function (p) { _forumPostImageNames(p).forEach(function (n) { used[n] = 1; }); });
    var n = 0;
    names.forEach(function (fn) {
        if (used[fn]) return;
        try {
            var fp = path.join(FORUM_IMG_DIR, fn);
            if (fs.existsSync(fp)) { fs.unlinkSync(fp); n++; }
        } catch (e) {}
    });
    return n;
}

// 帖子 → 列表卡片（不含正文）
function _fCard(p, secMap, uid) {
    var m = secMap || _fSecMap();
    var sec = m[p.sectionId];
    /* ★ wr64：今日点赞数（今日 0 点起的 likeLog 条数），今日热帖榜显示用 */
    var _d0 = new Date(); _d0.setHours(0, 0, 0, 0); var _t0 = _d0.getTime();
    var _tl = 0;
    if (Array.isArray(p.likeLog)) { for (var i = 0; i < p.likeLog.length; i++) if ((p.likeLog[i].at || 0) >= _t0) _tl++; }
    /* ★ 2026-11-02 用户要求：「发贴子的时候，头像显示一大一小，跟插件一样，
       给现在没有 pickcat 身份的做兼容」。老包只认 authorAvatar（一个），
       新包读 authorAvatar2 画右下角小头像；没有第二身份时 authorAvatar2 = ''。 */
    var _af = _ccFacesOf(p.authorId, p.authorAvatar);
    return {
        id: p.id, sectionId: p.sectionId, sectionName: sec ? sec.name : '',
        title: p.title, excerpt: _fExcerpt(p.content), cover: p.cover || '',
        authorId: p.authorId, authorName: p.authorName, authorAvatar: p.authorAvatar,
        authorId2: _af.ccUid || '', authorAvatar2: _af.avatar2 || '', authorBcmId: _af.bcmId || '', authorPcUuid: _af.pcUuid || '',
        createdAt: p.createdAt, updatedAt: p.updatedAt || p.createdAt,
        pinned: !!p.pinned, featured: !!p.featured, status: p.status || 'published',
        rejectReason: p.rejectReason || '',
        /* ★ wr33l：让前端能说清「为什么在审核」——命中了哪些词、打了几处码 */
        modHits: Array.isArray(p.modHits) ? p.modHits : [],
        moderated: !!p.moderated,
        views: p.views || 0, likeCount: (p.likedUsers || []).length,
        todayLikes: _tl,
        favCount: (p.favUsers || []).length, commentCount: p.commentCount || 0,
        lastReplyAt: p.lastReplyAt || 0,
        liked: uid ? (p.likedUsers || []).indexOf(String(uid)) >= 0 : false,
        faved: uid ? (p.favUsers || []).indexOf(String(uid)) >= 0 : false
    };
}
/* ★ 2026-11-02：作者双头像信息（大=主头像，小=另一半身份）。按 ccUid 归一，旧 uid 也认。
   ★ 2026-11-04 修正（用户实拍「论坛帖子没有双头像」）：
   列表/帖子场景的大头像由【当前焦点社区】决定（官网论坛=shequ 焦点），
   绝不能用作者自己的 profileSource（那是"作者本人主页"的视角，两者语义不同）。
   所以这里固定：大=社区图（sqAvatar 优先，回退未污染的 u.avatar），小=pickcat 图。
   pickcat 页的插件面板前端会按 CC_FOCUS 自行交换（_ccPairFaces 已有该逻辑）。 */
function _ccFacesOf(authorId, fallbackAvatar) {
    const out = { ccUid: '', bcmId: null, pcUuid: null, avatar: fallbackAvatar || '', avatar2: '' };
    try {
        const cc = _ccNormalizeUid(authorId);
        if (!cc || !_ccIsNewUid(cc)) return out;
        /* ★ 2026-11-05：关联被关闭 ⇒ 论坛/招募/在线列表不暴露第二身份头像。
           默认开启 ⇒ 这段在现状下不触发，行为与现在完全一致。 */
        if (!_ccLinkEnabled(cc)) {
            out.ccUid = cc;
            out.bcmId = _ccLegacyOf(cc) || null;
            const _fu = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, cc); }) || null;
            const _pcu = x => /^https://pickcat.dao3.fun/i.test(String(x || ''));
            out.avatar = (_fu && (_fu.sqAvatar || (!_pcu(_fu.avatar) ? _fu.avatar : ''))) || fallbackAvatar || '';
            out.avatar2 = '';
            return out;
        }
        out.ccUid = cc;
        out.bcmId = _ccLegacyOf(cc) || null;
        const pcs = _ccIdentitiesOf(cc);
        if (pcs.length) out.pcUuid = pcs[0].pid || null;
        const u = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, cc); }) || null;
        if (u) {
            const _isPc = s => /^https:\/\/pickcat\.dao3\.fun/i.test(String(s || ''));
            const pcAv = (u.pc && u.pc.avatar) || '';
            const sqAv = u.sqAvatar || (_isPc(u.avatar) ? '' : (u.avatar || ''));
            if (out.bcmId) {
                // 有社区身份：大=社区图（没有则回退 pickcat，避免空白），小=pickcat 图
                out.avatar = sqAv || pcAv || fallbackAvatar || '';
                out.avatar2 = (pcAv && pcAv !== out.avatar) ? pcAv : '';
            } else {
                // pickcat-only：只有 pickcat 一张
                out.avatar = pcAv || fallbackAvatar || '';
                out.avatar2 = '';
            }
        }
    } catch (e) {}
    return out;
}
/* ★ 2026-11-04：给任意「带作者头像的出口对象」补齐双身份字段。
   幂等：已有 authorAvatar2 就不动；没有第二身份时 authorAvatar2 = ''（前端只画一个头像）。 */
function _ccAttachFaces(obj, authorId) {
    try {
        if (!obj || typeof obj !== 'object') return obj;
        const f = _ccFacesOf(authorId || obj.authorId, obj.authorAvatar || obj.avatar || '');
        if (obj.authorAvatar2 === undefined) obj.authorAvatar2 = f.avatar2 || '';
        if (obj.authorId2 === undefined) obj.authorId2 = f.ccUid || '';
        if (obj.authorBcmId === undefined) obj.authorBcmId = f.bcmId || '';
        if (obj.authorPcUuid === undefined) obj.authorPcUuid = f.pcUuid || '';
        // 大头像以「社区焦点」为准（帖子快照可能是 pickcat 图）
        if (f.avatar && obj.authorAvatar !== f.avatar) obj.authorAvatar = f.avatar;
    } catch (e) {}
    return obj;
}

/* ★ 2026-11-05 用户要求「无论哪里都要显示双重头像（如果有双账号）」：
   给协作者名单里每个人补第二身份头像（avatar2）。
   复用 _ccFacesOf：它已按「社区焦点」给出 大=社区图 / 小=pickcat 图，
   且能处理 K4 原始 uid → ccUid 的归一。 */
function _ccAttachCollabFaces(list) {
    if (!Array.isArray(list)) return list;
    return list.map(function (c) {
        if (!c) return c;
        const o = (typeof c === 'object') ? Object.assign({}, c) : { id: String(c) };
        try {
            const f = _ccFacesOf(o.id, o.avatar || '');
            if (f.avatar) o.avatar = f.avatar;
            o.avatar2 = f.avatar2 || '';
        } catch (e) {}
        return o;
    });
}

/* ★ 2026-11-05 修复（用户实拍「为什么会显示我没有开源作品！你拿了 pickcat 的 id
   去搞编程猫社区的 API？！」）：
   编程猫【社区】API 只认真实编程猫 uid；传 ccUid 会返回
     422 {"error_code":"40103001","error_message":"用户不存在"}
   而 CC 层之后前端/插件传过来的基本都是 ccUid。
   ⇒ 所有打编程猫社区 API 的出口必须先过这个函数：
     · 有 shequ 身份（含双身份）→ 真实编程猫 uid（用户要求：双身份优先编程猫 id）
     · 传进来的本来就是旧 uid   → 原样返回
     · pickcat-only             → null（调用方返回空列表，不要拿 ccUid 去撞官方 API） */
function _ccBcmForApi(rawId) {
    try {
        const s = String(rawId || '');
        if (!s) return null;
        if (!_ccIsNewUid(s)) return /^\d+$/.test(s) ? s : null;   // 旧客户端传的真实 uid
        return _ccLegacyOf(s) || null;
    } catch (e) { return null; }
}

function _fStatusOk(p) { return (p.status || 'published') === 'published'; }

// ── 分区 ──────────────────────────────────────────────────────────────────
app.get('/api/forum/sections', function (req, res) {
    var posts = _fPosts();
    var cnt = {};
    posts.forEach(function (p) { if (_fStatusOk(p)) cnt[p.sectionId] = (cnt[p.sectionId] || 0) + 1; });
    var list = _fSections().map(function (s) {
        return { id: s.id, name: s.name, desc: s.desc || '', icon: s.icon || 'chat', order: s.order || 0, postCount: cnt[s.id] || 0, createdAt: s.createdAt || 0 };
    });
    res.json({ success: true, sections: list });
});
app.post('/api/forum/sections', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: '需要管理员身份' });
    var b = req.body || {};
    var name = _fCleanLine(b.name, 20);
    if (!name) return res.status(400).json({ success: false, msg: '分区名不能为空（≤20 字）' });
    var list = _fSections();
    if (list.some(function (s) { return s.name === name; })) return res.status(400).json({ success: false, msg: '分区名已存在' });
    var sec = { id: _fNid('sec_'), name: name, desc: _fCleanLine(b.desc, 40), icon: _fCleanLine(b.icon, 20) || 'chat', order: list.length, createdAt: Date.now() };
    list.push(sec); _fWrite('forum_sections', list);
    res.json({ success: true, section: sec });
});
app.put('/api/forum/sections/:id', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: '需要管理员身份' });
    var list = _fSections();
    var s = list.find(function (x) { return x.id === req.params.id; });
    if (!s) return res.status(404).json({ success: false, msg: '分区不存在' });
    var b = req.body || {};
    if (b.name !== undefined) { var n = _fCleanLine(b.name, 20); if (!n) return res.status(400).json({ success: false, msg: '分区名不能为空' }); s.name = n; }
    if (b.desc !== undefined) s.desc = _fCleanLine(b.desc, 40);
    if (b.icon !== undefined) s.icon = _fCleanLine(b.icon, 20) || 'chat';
    if (b.order !== undefined && !isNaN(Number(b.order))) s.order = Number(b.order);
    _fWrite('forum_sections', list);
    res.json({ success: true, section: s });
});
app.delete('/api/forum/sections/:id', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: '需要管理员身份' });
    var list = _fSections();
    var idx = list.findIndex(function (x) { return x.id === req.params.id; });
    if (idx < 0) return res.status(404).json({ success: false, msg: '分区不存在' });
    var posts = _fPosts();
    var inside = posts.filter(function (p) { return p.sectionId === req.params.id; });
    if (inside.length) {
        var moveTo = String((req.query.moveTo || (req.body || {}).moveTo || '')).trim();
        if (!moveTo) return res.status(400).json({ success: false, msg: '该分区下还有 ' + inside.length + ' 个帖子，请先指定要迁移到的分区（moveTo）' });
        if (moveTo !== '' && !list.some(function (x) { return x.id === moveTo; })) return res.status(400).json({ success: false, msg: '目标分区不存在' });
        if (moveTo === req.params.id) return res.status(400).json({ success: false, msg: '不能迁移到自己' });
        inside.forEach(function (p) { p.sectionId = moveTo; });
        _fWrite('forum_posts', posts);
    }
    list.splice(idx, 1); _fWrite('forum_sections', list);
    res.json({ success: true, moved: inside.length });
});

// ── 帖子列表 / 详情 ────────────────────────────────────────────────────────
app.get('/api/forum/posts', function (req, res) {
    var uid = _reqUid(req);
    var secMap = _fSecMap();
    var q = String(req.query.q || '').trim().slice(0, 40);
    var section = String(req.query.section || '').trim();
    var author = String(req.query.author || '').trim();
    var sort = String(req.query.sort || 'latest');
    var page = Math.max(1, parseInt(req.query.page, 10) || 1);
    var size = Math.min(50, Math.max(1, parseInt(req.query.size, 10) || 20));
    var status = String(req.query.status || 'published');
    var list = _fPosts();
    var admin = !!verifyAdmin(req);
    if (!admin) status = 'published';
    list = list.filter(function (p) { return (p.status || 'published') === status; });
    if (section) list = list.filter(function (p) { return p.sectionId === section; });
    if (author) {
        /* ★ 2026-11-02 用户要求「作者精选栏目必须按照 CCuid 排序，不管是 pickcat 主页还是编程猫」
           ⇒ 作者过滤也按 ccUid 归一：传编程猫 uid 或 pickcat uuid 进来，都能取到同一批帖子。 */
        var _authCc = _ccNormalizeUid(author);
        list = list.filter(function (p) { return _ccUidEq(p.authorId, _authCc) || String(p.authorId) === String(author); });
    }
    if (q) list = list.filter(function (p) { return (p.title + ' ' + p.content).toLowerCase().indexOf(q.toLowerCase()) >= 0; });
    if (sort === 'hot') list.sort(function (a, b) { return ((b.likedUsers || []).length * 3 + (b.commentCount || 0) * 2 + (b.views || 0)) - ((a.likedUsers || []).length * 3 + (a.commentCount || 0) * 2 + (a.views || 0)); });
    /* ★ wr64：今日热帖 = 当天（今日 0 点起）点赞最多的帖子。
     *   依据 likeLog（_fToggle 记录的点赞时间）；旧帖无 likeLog ⇒ 今日 0 赞不进榜。
     *   榜单里全是 0 赞没有意义，所以只收今日点赞数 > 0 的帖子，没有就空态。 */
    else if (sort === 'hot_today') {
        var _d0 = new Date(); _d0.setHours(0, 0, 0, 0); var _t0 = _d0.getTime();
        function _todayLikes(p) {
            var lg = p.likeLog; if (!Array.isArray(lg)) return 0;
            var n = 0;
            for (var ti = 0; ti < lg.length; ti++) if ((lg[ti].at || 0) >= _t0) n++;
            return n;
        }
        list = list.filter(function (p) { return _todayLikes(p) > 0; });
        list.sort(function (a, b) {
            var ta = _todayLikes(a), tb = _todayLikes(b);
            if (ta !== tb) return tb - ta;
            return ((b.likedUsers || []).length * 3 + (b.views || 0)) - ((a.likedUsers || []).length * 3 + (a.views || 0));
        });
    }
    else if (sort === 'featured') { list = list.filter(function (p) { return !!p.featured; }); list.sort(function (a, b) { return (b.updatedAt || b.createdAt) - (a.updatedAt || a.createdAt); }); }
    else if (sort === 'reply') list.sort(function (a, b) { return (b.lastReplyAt || b.createdAt) - (a.lastReplyAt || a.createdAt); });
    else list.sort(function (a, b) { return (b.createdAt || 0) - (a.createdAt || 0); });
    // ★ 置顶永远排在列表最前（普通用户不可操作，只有管理员能置顶/取消）
    // ★ wr64：今日热帖榜按点赞数说话，置顶帖不插队
    if (sort !== 'hot_today') list.sort(function (a, b) {
        var pa = a.pinned ? 1 : 0, pb = b.pinned ? 1 : 0;
        if (pa !== pb) return pb - pa;
        return 0;
    });
    var total = list.length;
    var start = (page - 1) * size;
    var pageList = list.slice(start, start + size);
    res.json({
        success: true,
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，不再依赖推送的过期缓存） */
total: total, page: page, size: size,
        pageCount: Math.max(1, Math.ceil(total / size)),
        posts: pageList.map(function (p) { return _fCard(p, secMap, uid); })
    });
});
// ★ 浏览计数去重：同一 postId + 同一浏览者在 10 秒内只算 1 次（与大家都来评同规则）
var _forumViewSeen = new Map();
function _forumViewKey(req, uid) {
    var who = uid ? ('u' + uid) : ('ip' + ((req.headers['x-forwarded-for'] || req.socket.remoteAddress || 'x') + '').split(',')[0].trim());
    return who;
}
function _forumViewHit(postId, who) {
    var k = postId + '|' + who;
    var now = Date.now();
    var last = _forumViewSeen.get(k) || 0;
    if (now - last < 10000) return false;
    _forumViewSeen.set(k, now);
    if (_forumViewSeen.size > 20000) { try { _forumViewSeen.clear(); } catch (e) {} }
    return true;
}

app.get('/api/forum/posts/:id', function (req, res) {
    var uid = _reqUid(req);
    var posts = _fPosts();
    var p = posts.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var admin = !!verifyAdmin(req);
    /* ★ dev369：归一化比较（作者本人应能看/管理自己的帖子） */
    if (!_fStatusOk(p) && !admin && !_ccUidEq(uid || '', p.authorId || '')) {
        return res.status(404).json({ success: false, msg: '帖子不存在或已下架' });
    }
    var card = _fCard(p, null, uid);
    card.content = p.content;
    card.canEdit = !!(uid && _ccUidEq(uid, p.authorId));
    card.mine = card.canEdit;
    res.json({ success: true, post: card });
});
// ★ 浏览计数独立接口（★ 2026-10-07 改进：同一人看过就**永久**只算一次；前端也在 localStorage 留记录）
app.post('/api/forum/posts/:id/view', function (req, res) {
    var uid = _reqUid(req);
    var posts = _fPosts();
    var p = posts.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    if (!Array.isArray(p.viewUids)) p.viewUids = [];
    var key = String(_forumViewKey(req, uid));
    if (p.viewUids.indexOf(key) >= 0) {
        return res.json({ success: true, views: p.views || 0, counted: false, seen: true });
    }
    p.viewUids.push(key);
    if (p.viewUids.length > 5000) p.viewUids = p.viewUids.slice(p.viewUids.length - 5000);
    p.views = (p.views || 0) + 1;
    _fWrite('forum_posts', posts);
    res.json({ success: true, views: p.views, counted: true });
});

// ── 发帖 / 改帖 / 删帖 ────────────────────────────────────────────────────
app.post('/api/forum/posts', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录后再发帖' });
    if (!rateLimit('forum_post_' + me, 12, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '发帖太频繁，请稍后再试' });
    var b = req.body || {};
    var sections = _fSections();
    var sectionId = String(b.sectionId || '').trim();
    if (!sections.some(function (s) { return s.id === sectionId; })) return res.status(400).json({ success: false, msg: '请选择有效的分区' });
    var title = _fCleanLine(b.title, FORUM_TITLE_MAX);
    if (title.length < 2) return res.status(400).json({ success: false, msg: '标题至少 2 个字' });
    var content = _fCleanBody(b.content, FORUM_BODY_MAX);
    if (!content.trim()) return res.status(400).json({ success: false, msg: '正文不能为空' });
    // ★ 标题与正文分开过敏感词：以前把两者拼起来一起处理、又把整段写回 content，
    //   会把标题粘到正文开头（每次保存再粘一次）
    // ★ wr33l：命中违禁词 -> 打码 + pending 送审；没命中 -> published 直接放行
    var gate = forumPostGate(title, content);
    var meU = _fUser(me);
    var now = Date.now();
    var post = {
        id: _uniqShortPostId(function (s) { return _fPosts().some(function (x) { return String(x.id) === s; }); }), sectionId: sectionId, title: gate.title, content: gate.content,
        cover: _fCover(b.cover),
        authorId: String(me), authorName: meU.nickname, authorAvatar: meU.avatar,
        createdAt: now, updatedAt: now,
        status: gate.status,                 // 'pending' = 等管理员审；'published' = 已放行
        rejectReason: '',
        modHits: gate.hits,                  // 命中的词（管理员据此快速判断）
        pinned: false, featured: false,
        views: 0, likedUsers: [], favUsers: [],
        commentCount: 0, lastReplyAt: 0,
        moderated: gate.moderated
    };
    var list = _fPosts();
    list.unshift(post);
    if (list.length > 5000) list = list.slice(0, 5000);
    _fWrite('forum_posts', list);
    res.json({ success: true, post: _fCard(post, null, me), pending: gate.status === 'pending' });
});
app.put('/api/forum/posts/:id', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录' });
    var list = _fPosts();
    var p = list.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var admin = !!verifyAdmin(req);
    if (!_ccUidEq(p.authorId, me) && !admin) return res.status(403).json({ success: false, msg: '只能修改自己的帖子' });
    var b = req.body || {};
    var _oldImgs = _forumPostImageNames(p);   // ★ 改帖前先记下它引用过哪些图
    if (b.sectionId !== undefined) {
        if (!_fSections().some(function (s) { return s.id === String(b.sectionId); })) return res.status(400).json({ success: false, msg: '分区不存在' });
        p.sectionId = String(b.sectionId);
    }
    if (b.title !== undefined) { var t = _fCleanLine(b.title, FORUM_TITLE_MAX); if (t.length < 2) return res.status(400).json({ success: false, msg: '标题至少 2 个字' }); p.title = t; }
    if (b.content !== undefined) { var c = _fCleanBody(b.content, FORUM_BODY_MAX); if (!c.trim()) return res.status(400).json({ success: false, msg: '正文不能为空' }); p.content = c; }
    if (b.cover !== undefined) p.cover = _fCover(b.cover);
    /* ★ wr33l：改帖也要过一遍闸。原来只在「新建」时打码，
     *   导致作者可以先发干净的版本过审，再编辑成脏话 —— 等于审核形同虚设。
     *   现在：改完如果有命中 -> 打码 + 退回 pending 重审；干净 -> 直接放行。
     *   （rejected 帖改完同样回到 pending，不再是直接 published） */
    var _g = forumPostGate(p.title, p.content);
    p.title = _g.title;
    p.content = _g.content;
    p.modHits = _g.hits;
    p.moderated = _g.moderated;
    p.updatedAt = Date.now();
    if (_g.status === 'pending') { p.status = 'pending'; p.rejectReason = ''; }
    else if (p.status === 'rejected') { p.status = 'published'; p.rejectReason = ''; }
    _fWrite('forum_posts', list);
    /* ★ 2026-10-11：改帖时被移除的图（换封面 / 正文里删掉图片）立即从图床清掉，
     *   否则删掉的图会永远躺在 forum_images/ 里没人管。仍被其它帖引用的不动。 */
    var _nowImgs = {};
    _forumPostImageNames(p).forEach(function (n) { _nowImgs[n] = 1; });
    var _gone = _oldImgs.filter(function (n) { return !_nowImgs[n]; });
    if (_gone.length) {
        _gone.forEach(function (n) { try { _usRemove(path.join(FORUM_IMG_DIR, n)); } catch (e) {} });
        var _gd = _forumDeleteImages(_gone, list);
        console.log('[FORUM] 改帖清理图片 ' + _gd + '/' + _gone.length);
    }
    res.json({ success: true, post: _fCard(p, null, me), pending: p.status === 'pending' });
});
app.delete('/api/forum/posts/:id', function (req, res) {
    var me = _reqUid(req);
    var admin = !!verifyAdmin(req);
    if (!me && !admin) return res.status(401).json({ success: false, msg: '请先登录' });
    var list = _fPosts();
    var idx = list.findIndex(function (x) { return x.id === req.params.id; });
    if (idx < 0) return res.status(404).json({ success: false, msg: '帖子不存在' });
    if (!admin && !_ccUidEq(list[idx].authorId, me)) return res.status(403).json({ success: false, msg: '只能删除自己的帖子' });
    var _removed = list[idx];
    var id = _removed.id;
    list.splice(idx, 1);
    _fWrite('forum_posts', list);
    var cs = _fComments().filter(function (c) { return c.postId !== id; });
    _fWrite('forum_comments', cs);
    // ★ 2026-10-06：删帖同时清掉它带进图床的图片（正文引用 + 封面）；其它帖还在用的不动
    var _imgNames = _forumPostImageNames(_removed);
    _imgNames.forEach(function (_n) { try { _usRemove(path.join(FORUM_IMG_DIR, _n)); } catch (e) {} });
    var _imgDel = _forumDeleteImages(_imgNames, list);
    res.json({ success: true, images: _imgNames.length, imagesDeleted: _imgDel });
});

// ── 点赞 / 收藏 ───────────────────────────────────────────────────────────
function _fToggle(req, res, field) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录' });
    var list = _fPosts();
    var p = list.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    if (!Array.isArray(p[field])) p[field] = [];
    var i = p[field].indexOf(String(me));
    var on;
    if (i >= 0) { p[field].splice(i, 1); on = false; }
    else { p[field].push(String(me)); on = true; }
    /* ★ wr64：记录点赞时间（likeLog），「今日热帖」按当天点赞数排名就靠它。
     *   旧帖没有 likeLog ⇒ 今日 0 赞（历史点赞无法追溯，可接受）。 */
    if (field === 'likedUsers') {
        if (!Array.isArray(p.likeLog)) p.likeLog = [];
        if (on) {
            p.likeLog.push({ uid: String(me), at: Date.now() });
            if (p.likeLog.length > 2000) p.likeLog = p.likeLog.slice(p.likeLog.length - 2000);
        } else {
            for (var li = p.likeLog.length - 1; li >= 0; li--) {
                if (_ccUidEq(p.likeLog[li].uid, me)) { p.likeLog.splice(li, 1); break; }   // ★ CC 层 v2
            }
        }
    }
    _fWrite('forum_posts', list);
    if (on && !_ccUidEq(p.authorId, me)) {
        var meU = _fUser(me);
        var isLike = field === 'likedUsers';
        try {
            addNotification({
                toUserId: p.authorId,
                type: isLike ? 'forum_like' : 'forum_fav',
                title: isLike ? '你的帖子被点赞了' : '你的帖子被收藏了',
                body: meU.nickname + (isLike ? ' 点赞了你的帖子《' : ' 收藏了你的帖子《') + p.title + '》',
                link: '/forum/' + p.id, postLink: '/forum/' + p.id,
                postTitle: p.title, fromNickname: meU.nickname, fromUid: String(me)
            });
        } catch (e) {}
    }
    res.json({ success: true, on: on, count: p[field].length, likes: (p.likedUsers || []).length, favs: (p.favUsers || []).length });
}
app.post('/api/forum/posts/:id/like', function (req, res) { _fToggle(req, res, 'likedUsers'); });
app.post('/api/forum/posts/:id/fav', function (req, res) { _fToggle(req, res, 'favUsers'); });

// ── 管理员：置顶 / 加精 / 审核 ────────────────────────────────────────────
app.post('/api/forum/posts/:id/flags', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: '需要管理员身份' });
    var list = _fPosts();
    var p = list.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var b = req.body || {};
    if (b.pinned !== undefined) p.pinned = !!b.pinned;
    if (b.featured !== undefined) p.featured = !!b.featured;
    _fWrite('forum_posts', list);
    res.json({ success: true, post: _fCard(p, null, null) });
});
app.post('/api/forum/posts/:id/moderate', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: '需要管理员身份' });
    var list = _fPosts();
    var p = list.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var b = req.body || {};
    var action = String(b.action || '');
    if (action === 'approve') { p.status = 'published'; p.rejectReason = ''; }
    else if (action === 'reject') { p.status = 'rejected'; p.rejectReason = _fCleanLine(b.reason, 100) || '内容不符合社区规范'; }
    else if (action === 'remove') { p.status = 'removed'; p.rejectReason = _fCleanLine(b.reason, 100) || '内容违规'; }
    else return res.status(400).json({ success: false, msg: 'action 必须是 approve/reject/remove' });
    _fWrite('forum_posts', list);
    var map = { approve: ['论坛帖子已通过审核', '你发布的《' + p.title + '》已通过审核，正常展示中', 'forum_mod_ok'],
                reject: ['论坛帖子被驳回', '你发布的《' + p.title + '》被驳回：' + p.rejectReason + '。修改后会自动重新进入审核。', 'forum_mod_reject'],
                remove: ['论坛帖子被下架', '你发布的《' + p.title + '》已被下架：' + p.rejectReason, 'forum_mod_down'] };
    try {
        addNotification({ toUserId: p.authorId, type: map[action][2], title: map[action][0], body: map[action][1],
            link: '/forum/' + p.id, postLink: '/forum/' + p.id, postTitle: p.title });
    } catch (e) {}
    res.json({ success: true, post: _fCard(p, null, null) });
});
// 管理端列表（含非 published）
app.get('/api/forum/admin/posts', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ success: false, msg: '需要管理员身份' });
    var status = String(req.query.status || 'all');
    var q = String(req.query.q || '').trim().toLowerCase();
    var list = _fPosts().slice().sort(function (a, b) { return (b.createdAt || 0) - (a.createdAt || 0); });
    if (status !== 'all') list = list.filter(function (p) { return (p.status || 'published') === status; });
    if (q) list = list.filter(function (p) { return (p.title + ' ' + p.content).toLowerCase().indexOf(q) >= 0; });
    var cnt = { all: _fPosts().length };
    _fPosts().forEach(function (p) { var s = p.status || 'published'; cnt[s] = (cnt[s] || 0) + 1; });
    res.json({ success: true, total: list.length, counts: cnt, posts: list.slice(0, 200).map(function (p) { return _fCard(p, null, null); }) });
});

// ── 评论 ──────────────────────────────────────────────────────────────────
app.get('/api/forum/posts/:id/comments', function (req, res) {
    var list = _fComments().filter(function (c) { return c.postId === req.params.id; })
        .sort(function (a, b) { return (a.createdAt || 0) - (b.createdAt || 0); });
    res.json({ success: true, comments: list, commentCount: list.length });
});
app.post('/api/forum/posts/:id/comments', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录后再评论' });
    if (!rateLimit('forum_cmt_' + me, 60, 60 * 60 * 1000)) return res.status(429).json({ success: false, msg: '评论太频繁，请稍后再试' });
    var posts = _fPosts();
    var p = posts.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var b = req.body || {};
    var text = _fCleanLine(b.text, FORUM_CMT_MAX);
    if (!text) return res.status(400).json({ success: false, msg: '评论内容不能为空' });
    var mod = checkModeration(text, '论坛评论');
    var meU = _fUser(me);
    var now = Date.now();
    var parentId = b.parentId ? String(b.parentId).slice(0, 60) : '';
    var cmt = {
        id: _fNid('fc_'), postId: p.id, uid: String(me), nickname: meU.nickname, avatar: meU.avatar,
        level: meU.level, levelImage: '',
        text: mod.masked, parentId: parentId, replyTo: parentId,
        replyToUid: b.replyToUid ? String(b.replyToUid).slice(0, 50) : '',
        replyToNickname: b.replyToNickname ? _fCleanLine(b.replyToNickname, 30) : '',
        createdAt: now, date: _fFmt(now)
    };
    var all = _fComments();
    if (parentId && !all.some(function (c) { return c.id === parentId && c.postId === p.id; })) return res.status(400).json({ success: false, msg: '回复的评论不存在' });
    all.push(cmt);
    if (all.length > 20000) all = all.slice(all.length - 20000);
    _fWrite('forum_comments', all);
    p.commentCount = all.filter(function (c) { return c.postId === p.id; }).length;
    p.lastReplyAt = now;
    _fWrite('forum_posts', posts);
    // 通知：回复优先通知被回复者，否则通知楼主
    try {
        var target = (cmt.replyToUid && !_ccUidEq(cmt.replyToUid, me)) ? String(cmt.replyToUid) : (!_ccUidEq(p.authorId, me) ? String(p.authorId) : '');
        if (target) {
            addNotification({
                toUserId: target, type: 'forum_comment',
                title: cmt.replyToUid ? '你的评论收到回复' : '你的帖子收到新评论',
                body: meU.nickname + ' 在《' + p.title + '》' + (cmt.replyToUid ? '回复了你：' : '评论道：') + text.slice(0, 60),
                link: '/forum/' + p.id, postLink: '/forum/' + p.id, postTitle: p.title,
                fromNickname: meU.nickname, replyText: text.slice(0, 80), fromUid: String(me)
            });
        }
    } catch (e) {}
    res.json({ success: true, comment: cmt, commentCount: p.commentCount });
});
app.delete('/api/forum/posts/:id/comments/:cid', function (req, res) {
    var me = _reqUid(req);
    var admin = !!verifyAdmin(req);
    if (!me && !admin) return res.status(401).json({ success: false, msg: '请先登录' });
    var posts = _fPosts();
    var p = posts.find(function (x) { return x.id === req.params.id; });
    if (!p) return res.status(404).json({ success: false, msg: '帖子不存在' });
    var all = _fComments();
    var c = all.find(function (x) { return x.id === req.params.cid && x.postId === p.id; });
    if (!c) return res.status(404).json({ success: false, msg: '评论不存在' });
    var isOwner = _ccUidEq(c.uid, me);
    var isPoster = _ccUidEq(p.authorId, me);   // ★ CC 层 v2
    if (!admin && !isOwner && !isPoster) return res.status(403).json({ success: false, msg: '无权删除该评论' });
    // 连带删除其子回复
    var kill = { }; kill[c.id] = 1;
    var changed = true;
    while (changed) {
        changed = false;
        all.forEach(function (x) { if (x.parentId && kill[x.parentId] && !kill[x.id]) { kill[x.id] = 1; changed = true; } });
    }
    var kept = all.filter(function (x) { return !kill[x.id]; });
    _fWrite('forum_comments', kept);
    p.commentCount = kept.filter(function (x) { return x.postId === p.id; }).length;
    _fWrite('forum_posts', posts);
    res.json({ success: true, commentCount: p.commentCount });
});

// ── 我的 ──────────────────────────────────────────────────────────────────
app.get('/api/forum/mine/posts', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录' });
    var list = _fPosts().filter(function (p) { return _ccUidEq(p.authorId, me); })   // ★ CC 层 v2
        .sort(function (a, b) { return (b.createdAt || 0) - (a.createdAt || 0); });
    res.json({ success: true, posts: list.map(function (p) { return _fCard(p, null, me); }) });
});
app.get('/api/forum/mine/favs', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录' });
    var list = _fPosts().filter(function (p) { return (p.favUsers || []).indexOf(String(me)) >= 0 && _fStatusOk(p); })
        .sort(function (a, b) { return (b.createdAt || 0) - (a.createdAt || 0); });
    res.json({ success: true, posts: list.map(function (p) { return _fCard(p, null, me); }) });
});
app.get('/api/forum/mine/comments', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录' });
    var pmap = {}; _fPosts().forEach(function (p) { pmap[p.id] = p; });
    var all = _fComments().filter(function (c) { return _ccUidEq(c.uid, me); })
        .sort(function (a, b) { return (b.createdAt || 0) - (a.createdAt || 0); });
    // ★ 2026-10-06 用户要求：同一帖子回复过多次只记一条（取最新那次）
    var seen = {}, dedup = [];
    all.forEach(function (c) {
        if (seen[c.postId]) return;
        seen[c.postId] = 1;
        if (dedup.length < 100) dedup.push(c);
    });
    var list = dedup.map(function (c) { var p = pmap[c.postId]; return { id: c.id, postId: c.postId, postTitle: p ? p.title : '（已删除）', text: c.text, createdAt: c.createdAt, date: c.date }; });
    res.json({ success: true, comments: list, total: all.length });
});

// ── 图片上传（服务端压缩 + 1.5MB 限制）────────────────────────────────────
var forumUpload = multer({
    storage: multer.diskStorage({
        destination: FORUM_IMG_DIR,
        filename: function (req, file, cb) { cb(null, 'f' + Date.now() + '_' + Math.random().toString(36).slice(2, 8) + (path.extname(file.originalname) || '.jpg')); }
    }),
    limits: { fileSize: FORUM_IMG_MAX },
    fileFilter: function (req, file, cb) { cb(null, /^image\//i.test(file.mimetype)); }
});
var _forumSharp = null;
try { _forumSharp = require('sharp'); } catch (e) { _forumSharp = null; }
app.post('/api/forum/upload', function (req, res) {
    forumUpload.single('file')(req, res, function (err) {
        if (err) {
            var tooBig = err && (err.code === 'LIMIT_FILE_SIZE');
            return res.status(tooBig ? 413 : 400).json({ success: false, msg: tooBig ? '图片超过 1.5MB，请压缩后再上传' : ('上传失败：' + (err.message || 'unknown')) });
        }
        if (!req.file) return res.status(400).json({ success: false, msg: '没有收到图片文件' });
        var me = _reqUid(req);
        if (!me) { try { fs.unlinkSync(req.file.path); } catch (e) {} return res.status(401).json({ success: false, msg: '请先登录后再上传图片' }); }
        if (!rateLimit('forum_up_' + me, 60, 60 * 60 * 1000)) { try { fs.unlinkSync(req.file.path); } catch (e) {} return res.status(429).json({ success: false, msg: '上传太频繁，请稍后再试' }); }
        // ★ 2026-10-07：账号存储空间闸门（满了直接拒）
        if (!_usGuard(me, req.file.path, res)) return;
        var fn = verifyUploadedImage(req.file.path);
        if (!fn) return res.status(400).json({ success: false, msg: '只能上传真实图片（jpg/png/gif/webp/bmp）' });
        var fp = path.join(FORUM_IMG_DIR, fn);
        _usAdd(me, fp, '论坛配图');
        // 服务端压缩：装了 sharp 就压到宽 ≤1600、JPEG q82；没装则原样保存（前端已在画布压过一轮）
        if (_forumSharp) {
            (function () {
                var out = fp.replace(/\.[a-z]+$/i, '') + '.jpg';
                _forumSharp(fp).rotate().resize({ width: 1600, withoutEnlargement: true }).jpeg({ quality: 82, mozjpeg: true }).toFile(out)
                    .then(function () { try { if (out !== fp) fs.unlinkSync(fp); } catch (e) {} done(path.basename(out)); })
                    .catch(function () { done(fn); });
                function done(name) {
                    // ★ 2026-10-11：压缩后最终落盘的文件名/大小可能和登记时不一样
                    //   （.png → .jpg 换名、体积变化），按真实文件重新记账，防止账实脱节。
                    var realPath = path.join(FORUM_IMG_DIR, name);
                    try { if (realPath !== fp) _usRemove(fp); } catch (e) {}
                    _usAdd(me, realPath, '论坛配图');
                    var url = '/api/forum/images/' + name;
                    res.json({ success: true, filename: name, url: url, abs: 'https://codechat.codemao.64mowan.top' + url });
                }
            })();
            return;
        }
        var url2 = '/api/forum/images/' + fn;
        res.json({ success: true, filename: fn, url: url2, abs: 'https://codechat.codemao.64mowan.top' + url2 });
    });
});
app.get('/api/forum/images/:filename', function (req, res) {
    var fn = path.basename(String(req.params.filename || ''));
    if (!fn || /[\\/]/.test(fn)) return res.status(400).end();
    var fp = path.join(FORUM_IMG_DIR, fn);
    if (!fs.existsSync(fp)) return res.status(404).end();
    res.setHeader('Cache-Control', 'public, max-age=604800');
    res.sendFile(fp);
});

/* ══════════════════════════════════════════════════════════════════════════
 * 站内帖子数（2026-10-07 新增）
 *   用户主页「数据总览 → 站内帖子」= 招募帖 + 评作品帖 + 论坛帖 三者之和。
 *   招募帖同一 workId 只算一条（与列表口径一致）。
 * ══════════════════════════════════════════════════════════════════════════ */
app.get('/api/codemao/user/:id/post-count', function (req, res) {
    var uid = String(req.params.id || '').trim();
    if (!uid) return res.status(400).json({ success: false, msg: '缺少用户 ID' });
    var reviews = 0, recruits = 0, forum = 0;
    try {
        reviews = readWorkReviews().filter(function (p) { return String(p.authorId) === uid; }).length;
    } catch (e) {}
    try {
        var seen = {};
        fs.readdirSync(RECRUIT_DIR).filter(function (f) { return f.endsWith('.json'); }).forEach(function (f) {
            try {
                var p = JSON.parse(fs.readFileSync(path.join(RECRUIT_DIR, f), 'utf-8'));
                if (p && p.id && String(p.authorId) === uid) seen[String(p.workId || p.id)] = 1;
            } catch (e) {}
        });
        recruits = Object.keys(seen).length;
    } catch (e) {}
    try {
        forum = _fPosts().filter(function (p) { return String(p.authorId) === uid && (p.status || 'published') === 'published'; }).length;
    } catch (e) {}
    res.json({ success: true, reviews: reviews, recruits: recruits, forum: forum, total: reviews + recruits + forum });
});



/* ══════════════════════════════════════════════════════════════════════════
 * 账号存储空间（2026-10-07 新增）
 *   统计「站内自己上传的图片/文件」：帖子配图、封面、个人主页背景、聊天图、
 *   招募封面等；**都来评/招募/论坛里的外部图片链接不算**（只记自己上传的）。
 *   默认每人 50MB；满了以后所有上传接口直接拒绝。
 *   剩余不足 20MB 时可申请扩容，管理员在管理面板审批。
 * ══════════════════════════════════════════════════════════════════════════ */
var USER_STORE_FILE = path.join(DATA_DIR, 'user_storage.json');
var STORAGE_APPLY_FILE = path.join(DATA_DIR, 'storage_requests.json');
var STORAGE_DEFAULT = 50 * 1024 * 1024;      // 每人默认 50MB
var STORAGE_MIN_APPLY = 20 * 1024 * 1024;    // 剩余不足 20MB 才能申请扩容

function _usNormKeys(d) {
    // ★ 2026-11-02 修复（用户反馈「账号存储的 id 被清零了」）：
    //   user_storage.json 的顶层键还是旧编程猫 uid（1198872864…），而页面现在用 ccUid 查
    //   → 查不到任何记录，存储占用显示 0/干净账号。这里就地重键 + 同人 bucket 合并。
    var changed = false;
    try {
        Object.keys(d).forEach(function (k) {
            if (!k || k.charAt(0) === '_') return;          // _pvRefs 等内部键不动
            var c = _ccNormalizeUid(k);
            if (!c || String(c) === String(k)) return;
            if (!d[c]) {
                d[c] = d[k];
            } else {
                d[c].files = Object.assign({}, (d[k] && d[k].files) || {}, d[c].files || {});
                if (!d[c].createdAt && d[k] && d[k].createdAt) d[c].createdAt = d[k].createdAt;
                d[c].updatedAt = Date.now();
            }
            delete d[k];
            changed = true;
            console.log('[CC][storage] 重键 ' + k + ' → ' + c);
        });
    } catch (e) {}
    return changed;
}
function _usAll() {
    try {
        var d = JSON.parse(fs.readFileSync(USER_STORE_FILE, 'utf8'));
        if (!d || typeof d !== 'object') return {};
        if (_usNormKeys(d)) _usSave(d);
        return d;
    } catch (e) { return {}; }
}
function _usSave(d) { try { fs.writeFileSync(USER_STORE_FILE, JSON.stringify(d, null, 2), 'utf8'); } catch (e) {} }
function _usKey(uid) { return String(_ccNormalizeUid(uid) || uid || ''); }
function _usFilesOf(uid) { var r = _usAll()[_usKey(uid)] || {}; return r.files || {}; }
function _usBytes(uid) { var f = _usFilesOf(uid), n = 0; for (var k in f) n += Number(f[k] && f[k].b) || 0; return n; }
function _usQuota(uid) {
    var u = (_readUsersCached() || []).find(function (x) { return _ccUidEq(x.id, uid); }) || {};
    return STORAGE_DEFAULT + (Number(u.storageExtra) || 0);
}
function _usAdd(uid, absPath, kind) {
    try {
        var d = _usAll(), key = _usKey(uid);
        if (!d[key]) d[key] = { files: {}, createdAt: Date.now() };
        if (!d[key].files) d[key].files = {};
        var b = 0; try { b = fs.statSync(absPath).size; } catch (e) {}
        d[key].files[absPath] = { b: b, at: Date.now(), k: kind || '' };
        d[key].updatedAt = Date.now();
        _usSave(d);
    } catch (e) {}
}
function _usRemove(absPath) {
    try {
        var d = _usAll(), hit = false;
        for (var uid in d) { if (d[uid] && d[uid].files && d[uid].files[absPath]) { delete d[uid].files[absPath]; hit = true; } }
        if (hit) _usSave(d);
    } catch (e) {}
}
function _usFull(uid, addBytes) { return (_usBytes(uid) + (Number(addBytes) || 0)) > _usQuota(uid); }
// 上传前的统一闸门：满了就删临时文件 + 返回 413
function _usGuard(uid, filePath, res) {
    var sz = 0; try { sz = fs.statSync(filePath).size; } catch (e) {}
    if (!_usFull(uid, sz)) return true;
    try { fs.unlinkSync(filePath); } catch (e) {}
    var used = _usBytes(uid), quota = _usQuota(uid);
    res.status(413).json({
        success: false, error: 'storage_full',
        msg: '账号存储空间已满（' + (used / 1048576).toFixed(1) + ' / ' + (quota / 1048576).toFixed(0) + ' MB）。去「账号设置 → 存储空间」可以申请扩容。',
        used: used, quota: quota
    });
    return false;
}
function _usReadReqs() { try { var d = JSON.parse(fs.readFileSync(STORAGE_APPLY_FILE, 'utf8')); return Array.isArray(d) ? d : []; } catch (e) { return []; } }
function _usWriteReqs(l) { try { fs.writeFileSync(STORAGE_APPLY_FILE, JSON.stringify(l, null, 2), 'utf8'); } catch (e) {} }

/* ══════════════════════════════════════════════════════════════════════════
 * ★ 2026-10-11 孤儿图片回收（用户要求）
 *   原话：「确保论坛上/其他地方上传的所有图片在删除帖子/未使用后把所有图片删除！」
 *   分两层保障：
 *     ① 删除当刻就删：论坛删帖（已实现）、论坛改帖删掉图（本次补）、
 *        轮播图删/换图（本次补）、招募删帖（已实现，另有 30 分钟扫描）。
 *     ② 定时兜底扫描：凡是「没有任何数据引用它」且「落盘超过宽限期」的图床文件直接删。
 *   ⚠️ 宽限期为什么必须有：图片是在「插入编辑器」那一刻就上传的 —— 帖子还没发布、
 *      草稿还没兑现之前，它天然处于「暂时无引用」状态。宽限期太短会把用户写到一半
 *      的草稿配图删掉；太长为 7 天（够覆盖一份长期草稿）。
 * ══════════════════════════════════════════════════════════════════════════ */
var ORPHAN_IMG_AGE_MS = 7 * 24 * 3600 * 1000;

function _sweepOrphanDir(dir, refs, tag) {
    var files;
    try { files = fs.readdirSync(dir); } catch (e) { return 0; }
    var now = Date.now(), removed = 0;
    files.forEach(function (fn) {
        if (!fn || fn.charAt(0) === '.') return;
        if (refs[fn]) return;                     // 仍被引用 → 留着
        var fp = path.join(dir, fn);
        try {
            var st = fs.statSync(fp);
            if (!st.isFile()) return;
            if (now - st.mtimeMs < ORPHAN_IMG_AGE_MS) return;   // 宽限期内先留着
            fs.unlinkSync(fp);
            try { _usRemove(fp); } catch (e) {}
            removed++;
        } catch (e) {}
    });
    if (removed) console.log('[ORPHAN_IMG] ' + tag + ' 回收 ' + removed + ' 个无引用图片');
    return removed;
}

function scanOrphanImages() {
    try {
        // 论坛图床：只有帖子封面 + 正文里的 /api/forum/images/xxx 算引用
        var fref = {};
        _fPosts().forEach(function (p) { _forumPostImageNames(p).forEach(function (n) { fref[n] = 1; }); });
        _sweepOrphanDir(FORUM_IMG_DIR, fref, '论坛配图');
        // 轮播图图床：只有轮播图 JSON 里的 /api/home/images/xxx 算引用
        _sweepOrphanDir(HOME_IMG_DIR, _homeSlideImageRefs(readHomeSlides()), '轮播图');
    } catch (e) { console.log('[ORPHAN_IMG] err: ' + e.message); }
}

// 我的存储空间
app.get('/api/codemao/storage', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录' });
    var files = _usFilesOf(me), list = [], byKind = {};
    for (var k in files) {
        var b = Number(files[k] && files[k].b) || 0;
        var kind = (files[k] && files[k].k) || 'other';
        byKind[kind] = (byKind[kind] || 0) + b;
        list.push({ name: k.split(/[\\/]/).pop(), bytes: b, at: (files[k] && files[k].at) || 0, kind: kind });
    }
    list.sort(function (a, b) { return b.at - a.at; });
    var used = _usBytes(me), quota = _usQuota(me);
    var reqs = _usReadReqs().filter(function (r) { return _ccUidEq(r.uid, me); }).slice(-5).reverse();
    res.json({
        success: true,
        /* ★★★ 2026-11-08：实时登录态（前端发送前问一次就靠它，不再依赖推送的过期缓存） */
used: used, quota: quota, remaining: Math.max(0, quota - used),
        canApply: (quota - used) < STORAGE_MIN_APPLY,
        byKind: byKind, files: list.slice(0, 200), fileCount: list.length, requests: reqs,
        defaultQuota: STORAGE_DEFAULT, minApply: STORAGE_MIN_APPLY
    });
});

// 申请扩容
app.post('/api/codemao/storage/request', function (req, res) {
    var me = _reqUid(req);
    if (!me) return res.status(401).json({ success: false, msg: '请先登录' });
    var used = _usBytes(me), quota = _usQuota(me);
    if ((quota - used) >= STORAGE_MIN_APPLY) {
        return res.status(400).json({ success: false, msg: '剩余空间还有 ' + Math.round((quota - used) / 1048576) + 'MB，用到剩余不足 20MB 时才能申请扩容' });
    }
    var list = _usReadReqs();
    if (list.some(function (r) { return _ccUidEq(r.uid, me) && r.status === 'pending'; })) {
        return res.status(400).json({ success: false, msg: '你已经有一条待处理的扩容申请了' });
    }
    var reason = String((req.body || {}).reason || '').slice(0, 300);
    var it = { id: 'sr_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6), uid: String(me), used: used, quota: quota, reason: reason, status: 'pending', createdAt: Date.now() };
    list.push(it);
    if (list.length > 2000) list = list.slice(list.length - 2000);
    _usWriteReqs(list);
    var u = _fUser(me);
    try {
        readData('reports');
        var admins = ((typeof ADMIN_USERS !== 'undefined' && ADMIN_USERS && ADMIN_USERS.admins) || []);
        admins.forEach(function (a) {
            addNotification({ toUserId: String(a.id), type: 'storage_apply', title: '新的存储扩容申请', body: (u.nickname || ('用户' + me)) + '（' + Math.round(used / 1048576) + 'MB / ' + Math.round(quota / 1048576) + 'MB）申请扩容：' + (reason || '（未填理由）'), read: false });
        });
    } catch (e) {}
    res.json({ success: true, request: it });
});

// 管理端：扩容申请列表
app.get('/api/admin/storage/requests', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    var st = String(req.query.status || 'pending');
    var list = _usReadReqs().slice().reverse();
    if (st !== 'all') list = list.filter(function (r) { return r.status === st; });
    var out = list.slice(0, 200).map(function (r) {
        var u = _fUser(r.uid);
        return Object.assign({}, r, { nickname: u.nickname, avatar: u.avatar, nowUsed: _usBytes(r.uid), nowQuota: _usQuota(r.uid) });
    });
    res.json({ success: true, requests: out, pending: _usReadReqs().filter(function (r) { return r.status === 'pending'; }).length });
});

// 管理端：批准 / 驳回扩容
app.post('/api/admin/storage/requests/:id/:action', function (req, res) {
    if (!verifyAdmin(req)) return res.status(403).json({ error: 'unauthorized' });
    var action = String(req.params.action || '');
    if (['approve', 'reject'].indexOf(action) < 0) return res.status(400).json({ error: 'bad_action' });
    var list = _usReadReqs();
    var it = list.find(function (r) { return r.id === req.params.id; });
    if (!it) return res.status(404).json({ error: 'not_found' });
    if (it.status !== 'pending') return res.status(400).json({ error: 'already_done' });
    var addMB = Math.max(10, Math.min(2000, Number((req.body || {}).addMB) || 100));
    if (action === 'approve') {
        var users = _readUsersCached() || [];
        var idx = users.findIndex(function (x) { return _ccUidEq(x.id, it.uid); });
        if (idx < 0) { users.push({ id: String(it.uid), nickname: '', avatar: '', level: 0, online: false, lastActive: 0 }); idx = users.length - 1; }
        if (idx >= 0) {
            users[idx].storageExtra = (Number(users[idx].storageExtra) || 0) + addMB * 1048576;
            _writeUsersDeferred(users);
            try { delete _userCache[String(it.uid)]; } catch (e) {}
        }
        it.status = 'approved'; it.addMB = addMB;
    } else {
        it.status = 'rejected';
    }
    it.resolvedAt = Date.now();
    it.adminNote = String((req.body || {}).note || '').slice(0, 200);
    _usWriteReqs(list);
    try {
        addNotification({
            toUserId: it.uid, type: action === 'approve' ? 'storage_ok' : 'storage_no',
            title: action === 'approve' ? '存储扩容已通过' : '存储扩容被驳回',
            body: action === 'approve' ? ('你的存储空间已扩容 ' + addMB + 'MB，现在上限 ' + Math.round(_usQuota(it.uid) / 1048576) + 'MB') : ('扩容申请未通过' + (it.adminNote ? '：' + it.adminNote : '')),
            link: '/profile/settings', read: false
        });
    } catch (e) {}
    res.json({ success: true, request: it });
});


/* ══════════════════════════════════════════════════════════════════════════
 * ★ 2026-10-25【音效素材库】爱给网采集 → 临时中转（不持久化）
 *
 * 设计（用户拍板）：
 *   ① 采集端（管理员浏览器，已登录爱给）只推「元数据 + 签名URL」，不推文件
 *      → 服务器磁盘零常驻占用。
 *   ② K4 客户端请求 /api/material/stream/:id 时，服务器才用签名 URL 下载到
 *      os.tmpdir()/cc-material/，边下发；**传输完成或客户端断开立即删**。
 *   ③ 并发同 id 只回源一次（in-flight 合并 + 引用计数）。
 *   ④ 鉴权：
 *      - 列表/导入：CodeChat 会话 cookie（codechat_token / codechat_uid）+ 来源白名单
 *      - 流式下载：登录会话派生的短期 HMAC 票据（因为官方下载器 fPXF.b→axios
 *        跨域不带 cookie，只能靠 URL 票据）
 *   ⑤ 429 限流 + Retry-After（每 IP / 每分钟）。
 *   ⑥ 进程退出/启动清理临时目录 + 每 10 分钟扫孤儿文件。
 * ══════════════════════════════════════════════════════════════════════════ */
const MATERIAL_FILE = path.join(DATA_DIR, 'materials.json');
const MATERIAL_CFG_FILE = path.join(DATA_DIR, 'material_config.json');
const MATERIAL_TMP = path.join(os.tmpdir(), 'cc-material');
/* ★ 2026-10-25 改版：爱给签名直链 ~24h 过期 ⇒ 导入时就把文件下载持久化到
 *   material_files/，stream 直接从磁盘发（不再依赖上游 URL）。
 *   总量上限 600MB，超限拒绝导入。 */
const MATERIAL_FILES_DIR = path.join(DATA_DIR, 'material_files');
const MATERIAL_TOTAL_CAP = 600 * 1024 * 1024;
const MATERIAL_MAX_BYTES = 20 * 1024 * 1024;
const MATERIAL_TOKEN_TTL = 30 * 60 * 1000;
const MATERIAL_EXT_CT = {
  mp3: 'audio/mpeg', wav: 'audio/wav', ogg: 'audio/ogg', m4a: 'audio/mp4',
  png: 'image/png', jpg: 'image/jpeg', jpeg: 'image/jpeg', gif: 'image/gif', webp: 'image/webp', svg: 'image/svg+xml'
};
let MATERIAL = { items: {}, order: [], updatedAt: 0 };
let _matCfg = null;

function _matFilesSize() {
  try {
    let sum = 0;
    for (const f of fs.readdirSync(MATERIAL_FILES_DIR)) {
      try { sum += fs.statSync(path.join(MATERIAL_FILES_DIR, f)).size; } catch (e) {}
    }
    return sum;
  } catch (e) { return 0; }
}
function _matPersistFile(id, ext, buf) {
  try {
    if (!fs.existsSync(MATERIAL_FILES_DIR)) fs.mkdirSync(MATERIAL_FILES_DIR, { recursive: true });
    const safe = String(id).replace(/[^a-z0-9_-]/gi, '');
    const e2 = /^[a-z0-9]{2,5}$/i.test(String(ext || '')) ? String(ext).toLowerCase() : 'mp3';
    const p = path.join(MATERIAL_FILES_DIR, safe + '.' + e2);
    fs.writeFileSync(p, buf);
    return { file: safe + '.' + e2, size: buf.length, ct: MATERIAL_EXT_CT[e2] || 'application/octet-stream' };
  } catch (e) { return null; }
}
/* 导入时下载（带重定向，30s 超时）→ 落盘 → 更新索引 */
function _matDownloadAtImport(it) {
  return new Promise((resolve) => {
    let u;
    try { u = new URL(it.url); } catch (e) { return resolve(false); }
    const mod = u.protocol === 'http:' ? http : https;
    let done = false;
    const fin = (ok) => { if (!done) { done = true; resolve(ok); } };
    const tryOnce = (urlObj, hops) => {
      const rq = mod.get(urlObj, { timeout: 30000, headers: { 'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36', 'Referer': 'https://www.aigei.com/', 'Accept': '*/*' } }, (res) => {
        if (res.statusCode >= 300 && res.statusCode < 400 && res.headers.location && hops > 0) {
          res.resume();
          let nx; try { nx = new URL(res.headers.location, urlObj); } catch (e) { return fin(false); }
          return tryOnce(nx, hops - 1);
        }
        if (res.statusCode !== 200) { res.resume(); return fin(false); }
        const chunks = [];
        let size = 0, over = false;
        res.on('data', (c) => { size += c.length; if (size > MATERIAL_MAX_BYTES) { over = true; rq.destroy(); fin(false); } else chunks.push(c); });
        res.on('end', () => {
          if (over || !chunks.length) return fin(false);
          const saved = _matPersistFile(it.id, it.ext, Buffer.concat(chunks));
          if (!saved) return fin(false);
          it.file = saved.file; it.size = saved.size; it.ct = saved.ct; it.persisted = true;
          saveMaterials();
          fin(true);
        });
        res.on('error', () => fin(false));
      });
      rq.on('error', () => fin(false));
      rq.on('timeout', () => { try { rq.destroy(); } catch (e) {} fin(false); });
    };
    tryOnce(u, 3);
  });
}

function _materialCfg() {
  if (_matCfg) return _matCfg;
  try {
    if (fs.existsSync(MATERIAL_CFG_FILE)) _matCfg = JSON.parse(fs.readFileSync(MATERIAL_CFG_FILE, 'utf8')) || {};
  } catch (e) { _matCfg = null; }
  if (!_matCfg) _matCfg = {};
  if (!_matCfg.importKey) {
    _matCfg.importKey = crypto.randomBytes(18).toString('base64url');
    try { fs.writeFileSync(MATERIAL_CFG_FILE, JSON.stringify(_matCfg, null, 2), { mode: 0o600 }); } catch (e) {}
    console.log('[MATERIAL] 已生成导入密钥 material_config.json -> importKey=' + _matCfg.importKey);
  }
  return _matCfg;
}

function loadMaterials() {
  try {
    if (fs.existsSync(MATERIAL_FILE)) {
      const j = JSON.parse(fs.readFileSync(MATERIAL_FILE, 'utf8'));
      if (j && j.items) {
        MATERIAL = {
          items: j.items || {},
          order: Array.isArray(j.order) ? j.order : Object.keys(j.items || {}),
          updatedAt: j.updatedAt || 0
        };
      }
    }
  } catch (e) { console.log('[MATERIAL] 读取索引失败:', e.message); }
}
function saveMaterials() {
  try {
    MATERIAL.updatedAt = Date.now();
    fs.writeFileSync(MATERIAL_FILE, JSON.stringify(MATERIAL, null, 2));
  } catch (e) { console.log('[MATERIAL] 写入索引失败:', e.message); }
}
loadMaterials();

function _matSign(id) {
  const exp = Date.now() + MATERIAL_TOKEN_TTL;
  const sig = crypto.createHmac('sha256', _authSecret()).update('m.' + id + '.' + exp).digest('base64url');
  return exp + '.' + sig;
}
function _matVerify(id, t) {
  try {
    if (!t) return false;
    const p = String(t).split('.');
    if (p.length !== 2) return false;
    const exp = parseInt(p[0], 10);
    if (!exp || Date.now() > exp) return false;
    const want = crypto.createHmac('sha256', _authSecret()).update('m.' + id + '.' + exp).digest('base64url');
    const a = Buffer.from(p[1]), b = Buffer.from(want);
    return a.length === b.length && crypto.timingSafeEqual(a, b);
  } catch (e) { return false; }
}
function _matTypeOf(it) {
  if (it && it.type) return it.type;
  const ext = String((it && it.ext) || '').toLowerCase();
  if (/^(png|jpg|jpeg|gif|webp|bmp|svg)$/.test(ext)) return 'image';
  return 'audio';
}
function _matPublic(it) {
  return {
    id: it.id,
    name: it.name,
    type: _matTypeOf(it),
    category: it.category || '',
    tags: it.tags || [],
    duration: it.duration || 0,
    size: it.size || 0,
    cover: it.cover || '',
    stream: '/api/material/stream/' + encodeURIComponent(it.id) + '?t=' + encodeURIComponent(_matSign(it.id)),
    source: it.source || 'aigei'
  };
}

function _matEnsureTmp() { try { if (!fs.existsSync(MATERIAL_TMP)) fs.mkdirSync(MATERIAL_TMP, { recursive: true }); } catch (e) {} }
function _matCleanTmp(all) {
  try {
    if (!fs.existsSync(MATERIAL_TMP)) return;
    const now = Date.now();
    for (const f of fs.readdirSync(MATERIAL_TMP)) {
      const p = path.join(MATERIAL_TMP, f);
      try {
        const st = fs.statSync(p);
        if (all || now - st.mtimeMs > 30 * 60 * 1000) fs.unlinkSync(p);
      } catch (e) {}
    }
  } catch (e) {}
}
_matEnsureTmp();
_matCleanTmp(true);
setInterval(function () { _matCleanTmp(false); }, 10 * 60 * 1000);
try { process.on('exit', function () { _matCleanTmp(true); }); } catch (e) {}

/* ★ 2026-10-25 改版：stream 直接发导入时已持久化的文件（不再回源上游）。
 *   引用计数 + 短暂延迟关闭，防止并发读时文件被删。 */
const _matStreams = new Map();

function _matServe(it, req, res) {
  const id = String(it.id).replace(/[^a-z0-9_-]/gi, '');
  const ext = /^[a-z0-9]{2,5}$/i.test(String(it.ext || '')) ? String(it.ext).toLowerCase() : 'mp3';
  const fname = it.file || (id + '.' + ext);
  const fp = path.join(MATERIAL_FILES_DIR, path.basename(fname));
  if (!fs.existsSync(fp)) {
    return res.status(404).json({ ok: false, error: 'file_missing', detail: '素材文件未持久化，请重新采集导入' });
  }
  let entry = _matStreams.get(id);
  if (!entry) { entry = { refs: 0, timer: null }; _matStreams.set(id, entry); }
  entry.refs++;
  if (entry.timer) { clearTimeout(entry.timer); entry.timer = null; }
  const release = () => {
    entry.refs = Math.max(0, entry.refs - 1);
    if (entry.refs === 0 && !entry.timer) {
      entry.timer = setTimeout(() => { _matStreams.delete(id); }, 5000);
    }
  };
  const st = fs.statSync(fp);
  const ct = MATERIAL_EXT_CT[ext] || String(it.ct || 'application/octet-stream');
  res.setHeader('Content-Type', ct);
  res.setHeader('Content-Length', String(st.size));
  res.setHeader('Accept-Ranges', 'none');
  res.setHeader('Cache-Control', 'no-store');
  let finished = false;
  const stream = fs.createReadStream(fp);
  const cleanup = () => { if (finished) return; finished = true; try { stream.destroy(); } catch (e) {} release(); };
  res.on('close', cleanup);
  res.on('finish', cleanup);
  stream.on('error', () => { try { res.destroy(); } catch (e) {} cleanup(); });
  stream.pipe(res);
}

/* ---------- 路由 ---------- */
// CORS：K4 页面（kitten4.codemao.cn）会跨域调用素材接口。
//   列表接口需要带 cookie（codechat_token），所以白名单来源要回显 Origin + Allow-Credentials；
//   流式下载不带 cookie，回显或 * 都能用。
app.use('/api/material', function (req, res, next) {
  const origin = String(req.headers.origin || '');
  const okOrigin = /^https:\/\/([a-z0-9-]+\.)*64mowan\.top$/i.test(origin) ||
                   /^https:\/\/([a-z0-9-]+\.)*codemao\.cn$/i.test(origin) ||
                   /^chrome-extension:\/\//i.test(origin);
  if (okOrigin) {
    res.setHeader('Access-Control-Allow-Origin', origin);
    res.setHeader('Access-Control-Allow-Credentials', 'true');
    res.setHeader('Vary', 'Origin');
  } else {
    res.setHeader('Access-Control-Allow-Origin', '*');
  }
  res.setHeader('Access-Control-Allow-Methods', 'GET, POST, DELETE, OPTIONS');
  res.setHeader('Access-Control-Allow-Headers', 'Content-Type, X-Material-Key, Authorization');
  res.setHeader('Access-Control-Max-Age', '86400');
  if (req.method === 'OPTIONS') return res.status(204).end();
  next();
});

// 采集端导入（管理员 Bearer 或 material_config.importKey）
//   ★ 2026-10-25 改版：导入即下载并持久化（爱给直链 ~24h 过期），受 600MB 总量上限约束。
app.post('/api/material/import', async (req, res) => {
  try {
    const ip = _reqIp(req);
    if (!rateLimit('mat_imp_' + ip, 60, 60 * 1000)) return res.status(429).set('Retry-After', '60').json({ ok: false, error: 'rate_limited' });
    const key = String(req.headers['x-material-key'] || req.query.key || '');
    const cfgKey = _materialCfg().importKey;
    const okAdmin = verifyAdmin(req) || (!!key && key === cfgKey);
    if (!okAdmin) return res.status(403).json({ ok: false, error: 'forbidden' });
    const b = req.body || {};
    const raw = Array.isArray(b.items) ? b.items : [b];
    const saved = [], skipped = [], failed = [];
    for (const it of raw) {
      if (!it || !it.url || !/^https?:\/\//i.test(String(it.url))) { failed.push((it && it.id) || '?'); continue; }
      const id = String(it.id || ('m_' + crypto.randomBytes(6).toString('hex'))).replace(/[^a-z0-9_-]/gi, '');
      if (!id) { failed.push('?'); continue; }
      if (MATERIAL.items[id] && MATERIAL.items[id].persisted) { skipped.push(id); continue; }
      if (_matFilesSize() > MATERIAL_TOTAL_CAP) { failed.push(id); skipped.push('CAP'); break; }
      const rec = {
        id: id,
        name: String(it.name || '未命名音效').slice(0, 80),
        type: String(it.type || '').slice(0, 12),
        category: String(it.category || '音效').slice(0, 30),
        tags: Array.isArray(it.tags) ? it.tags.slice(0, 12).map((t) => String(t).slice(0, 20)) : [],
        url: String(it.url),
        ext: String(it.ext || 'mp3').slice(0, 5),
        duration: Number(it.duration) || 0,
        size: Number(it.size) || 0,
        cover: String(it.cover || ''),
        sourceUrl: String(it.sourceUrl || ''),
        source: String(it.source || 'aigei'),
        createdAt: Date.now()
      };
      MATERIAL.items[id] = rec;
      if (MATERIAL.order.indexOf(id) < 0) MATERIAL.order.push(id);
      const ok = await _matDownloadAtImport(rec);
      if (ok) saved.push(id);
      else { failed.push(id); delete MATERIAL.items[id]; MATERIAL.order = MATERIAL.order.filter((x) => x !== id); }
    }
    saveMaterials();
    res.json({ ok: true, saved: saved.length, ids: saved, skipped: skipped, failed: failed });
  } catch (e) {
    try { res.status(500).json({ ok: false, error: String((e && e.message) || e) }); } catch (e2) {}
  }
});

// 列表（CodeChat 登录态 + 来源白名单）
app.get('/api/material/list', function (req, res, next) {
  res.setHeader('Cache-Control', 'no-store');
  next();
}, (req, res) => {
  const ip = _reqIp(req);
  if (!rateLimit('mat_list_' + ip, 60, 60 * 1000)) return res.status(429).set('Retry-After', '30').json({ ok: false, error: 'rate_limited' });
  if (!_reqUid(req)) return res.status(401).json({ ok: false, error: 'unauthorized' });
  if (!_reqOriginOk(req)) return res.status(403).json({ ok: false, error: 'bad_origin' });
  const q = String(req.query.q || '').trim().toLowerCase();
  const cat = String(req.query.category || '').trim();
  const type = String(req.query.type || '').trim();
  const out = [];
  for (const id of MATERIAL.order) {
    const it = MATERIAL.items[id];
    if (!it) continue;
    if (type && _matTypeOf(it) !== type) continue;
    if (cat && it.category !== cat) continue;
    if (q) {
      const hay = (it.name + ' ' + (it.tags || []).join(' ') + ' ' + (it.category || '')).toLowerCase();
      if (hay.indexOf(q) < 0) continue;
    }
    out.push(_matPublic(it));
  }
  const cats = {};
  for (const id of MATERIAL.order) {
    const it = MATERIAL.items[id];
    if (it) cats[it.category || '音效'] = (cats[it.category || '音效'] || 0) + 1;
  }
  res.json({ ok: true, total: out.length, categories: cats, items: out });
});

// 流式下载（短期 HMAC 票据，跨域不带 cookie 也能用）
app.get('/api/material/stream/:id', (req, res) => {
  const ip = _reqIp(req);
  if (!rateLimit('mat_str_' + ip, 20, 60 * 1000)) return res.status(429).set('Retry-After', '30').json({ ok: false, error: 'rate_limited' });
  const id = String(req.params.id || '');
  const it = MATERIAL.items[id];
  if (!it) return res.status(404).json({ ok: false, error: 'not_found' });
  if (!_matVerify(id, req.query.t)) return res.status(403).json({ ok: false, error: 'bad_token' });
  _matServe(it, req, res);
});

// 管理端删除（同时删持久化文件）
app.delete('/api/material/:id', (req, res) => {
  if (!verifyAdmin(req)) return res.status(403).json({ ok: false, error: 'forbidden' });
  const id = String(req.params.id || '');
  const it = MATERIAL.items[id];
  if (it) {
    try {
      const fname = it.file || (String(id).replace(/[^a-z0-9_-]/gi, '') + '.' + (/^[a-z0-9]{2,5}$/i.test(String(it.ext || '')) ? String(it.ext).toLowerCase() : 'mp3'));
      fs.unlinkSync(path.join(MATERIAL_FILES_DIR, path.basename(fname)));
    } catch (e) {}
    delete MATERIAL.items[id];
    MATERIAL.order = MATERIAL.order.filter((x) => x !== id);
    saveMaterials();
  }
  res.json({ ok: true });
});

// 存储用量（管理端）
app.get('/api/material/usage', (req, res) => {
  if (!verifyAdmin(req)) return res.status(403).json({ ok: false, error: 'forbidden' });
  res.json({ ok: true, count: MATERIAL.order.length, bytes: _matFilesSize(), cap: MATERIAL_TOTAL_CAP });
});

try { console.log('[MATERIAL] 音效素材索引已加载，共 ' + MATERIAL.order.length + ' 条'); } catch (e) {}

// 仅当作为主模块直接运行时才监听端口；被 require 引入（如测试）时不启动 HTTP 服务
/* ══════════════════════════════════════════════════════════════════
 * ★ 2026-10-25【网易云 VIP 资源防护 · 一次性票据】
 *   问题：以前插件把 /api/music_proxy?id=xxx 直接交给 K4，这个链接可以无限次、
 *         永久使用，被抄走后 VIP 资源就等于裸奔。
 *   现在：
 *     ① 插件凭 codechat_token（签名会话 cookie，SameSite=None）申请票据
 *          POST /api/kmusic/token  { id }  →  { ok, uid, token, ttl, url }
 *        token = crypto.randomBytes(32) → 64 位 hex，TTL 只有 10 秒。
 *     ② 交给 K4 的音频入口只允许：
 *          https://codechat.codemao.64mowan.top/api/kmusic?uid=<编程猫ID>&token=<64位>
 *     ③ GET /api/kmusic：
 *          先查票据 → **一查到就删除（一次性，10 秒内只能用一次）**
 *          → uid 与票据绑定校验
 *          → 校验 codechat_token cookie 与 uid 一致（有人把链接裸贴到别处就 403）
 *          → 从 127.0.0.1:3000/api/music_proxy 内部取流回传（网易云真实直链不出服务器）
 *     ④ 过期票据每 5 秒清扫；票据池上限 5000，防内存打爆。
 *   ⇒ 链接被录屏/复制走 = 10 秒后失效且首次访问即作废，无法二次分发。
 * ══════════════════════════════════════════════════════════════════ */
const KMUSIC_TTL_MS = 10000;
const KMUSIC_MAX_TICKETS = 5000;
/* ★ 2026-10-25 起改为「解锁制」：cookie 校验挪到 GET /api/kmusic?…&unlock=1 这一跳
 *   （插件带 cookie 先解锁，K4 不带凭据的兑换跳必须见过解锁标记才放行）——
 *   原来的 KMUSIC_STRICT_COOKIE 开关不再需要。 */
const kmusicTickets = new Map();
(function _kmusicSweep() {
    const t = setInterval(() => {
        const now = Date.now();
        for (const [k, v] of kmusicTickets) { if (v.exp <= now) kmusicTickets.delete(k); }
    }, 5000);
    try { t.unref(); } catch (e) {}
})();

function _kmusicCors(req, res) {
    const o = String(req.headers.origin || '');
    if (o) {
        res.setHeader('Access-Control-Allow-Origin', o);
        res.setHeader('Access-Control-Allow-Credentials', 'true');
        res.setHeader('Vary', 'Origin');
    } else {
        res.setHeader('Access-Control-Allow-Origin', '*');
    }
    res.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
    res.setHeader('Access-Control-Allow-Headers', 'Content-Type, X-CC-Token');
    res.setHeader('Access-Control-Max-Age', '600');
}
/* 客户端出口 IP：票据绑定 IP，链接被别人抄走后换个网络也用不了 */
function _kmusicIp(req) {
    try {
        const xff = String(req.headers['x-forwarded-for'] || '').split(',')[0].trim();
        if (xff) return xff;
        return String((req.socket && req.socket.remoteAddress) || '');
    } catch (e) { return ''; }
}
/* 会话身份：cookie codechat_token（httpOnly, SameSite=None）优先；扩展可用 X-CC-Token 头兜底 */
function _kmusicSessionUid(req) {
    try {
        const t = _readAuthToken(req) || String(req.headers['x-cc-token'] || '');
        if (!t) return '';
        const s = _verifySession(t);
        return s ? _ccNormalizeUid(String(s.uid)) : '';   // ★ CC 层 v2：归一 ccUid
    } catch (e) { return ''; }
}

app.options('/api/kmusic', (req, res) => { _kmusicCors(req, res); res.status(204).end(); });
app.options('/api/kmusic/token', (req, res) => { _kmusicCors(req, res); res.status(204).end(); });

/* 诊断：确认浏览器跨站请求到底有没有带 codechat_token */
app.get('/api/kmusic/probe', (req, res) => {
    _kmusicCors(req, res);
    res.setHeader('Cache-Control', 'no-store');
    res.json({
        ok: true,
        hasCookie: !!_readAuthToken(req),
        uid: _kmusicSessionUid(req) || '',
        origin: String(req.headers.origin || ''),
        unlockMode: true
    });
});

app.post('/api/kmusic/token', (req, res) => {
    _kmusicCors(req, res);
    res.setHeader('Cache-Control', 'no-store');
    const uid = _kmusicSessionUid(req);
    if (!uid) {
        return res.status(401).json({ ok: false, msg: '未登录 CodeChat（缺 codechat_token），请先在官网登录一次' });
    }
    const id = String((req.body && req.body.id) || req.query.id || '').trim();
    if (!/^\d{1,12}$/.test(id)) {
        return res.status(400).json({ ok: false, msg: '歌曲 id 非法' });
    }
    if (kmusicTickets.size >= KMUSIC_MAX_TICKETS) {
        const now = Date.now();
        for (const [k, v] of kmusicTickets) {
            if (v.exp <= now) kmusicTickets.delete(k);
            if (kmusicTickets.size < KMUSIC_MAX_TICKETS) break;
        }
        if (kmusicTickets.size >= KMUSIC_MAX_TICKETS) {
            return res.status(429).json({ ok: false, msg: '票据池已满，请稍后再试' });
        }
    }
    const token = crypto.randomBytes(32).toString('hex');   // 64 位 hex
    const exp = Date.now() + KMUSIC_TTL_MS;
    kmusicTickets.set(token, { id: id, uid: uid, exp: exp, ip: _kmusicIp(req) });
    const url = 'https://codechat.codemao.64mowan.top/api/kmusic?uid=' + encodeURIComponent(uid) + '&token=' + token;
    console.log('[kmusic] 发票 uid=' + uid + ' song=' + id + ' ttl=' + KMUSIC_TTL_MS + 'ms');
    res.json({ ok: true, uid: uid, token: token, ttl: KMUSIC_TTL_MS, url: url });
});

/* ★ 票据解锁（cookie 鉴权那一跳）：
 *   GET /api/kmusic?uid=&token=&unlock=1  必须带 codechat_token cookie。
 *   不消耗票据、不回音频，只给票据打【verified】标记；
 *   真正的换音频那一跳（K4 官方加载器发的、不带 cookie 的请求）必须先有 verified 标记才放行。
 *   ⇒ 链接被抄走：没有本人 codechat_cookie 就解不了锁 → 同 IP、10 秒内也换不到音频。 */
app.get('/api/kmusic', (req, res) => {
    _kmusicCors(req, res);
    res.setHeader('Cache-Control', 'no-store');
    const token = String(req.query.token || '');
    const uid = String(req.query.uid || '');
    const unlock = String(req.query.unlock || '') === '1';
    if (!/^[a-f0-9]{64}$/i.test(token)) {
        return res.status(400).type('text/plain').send('token 格式非法');
    }
    const rec = kmusicTickets.get(token);
    if (!rec) {
        return res.status(410).type('text/plain').send('票据已失效（一次性，10 秒内有效）');
    }
    if (rec.exp <= Date.now()) {
        kmusicTickets.delete(token);
        return res.status(410).type('text/plain').send('票据已过期（10 秒内有效）');
    }
    if (String(rec.uid) !== uid) {
        return res.status(403).type('text/plain').send('uid 与票据不匹配');
    }
    if (unlock) {
        /* ── 解锁跳：只认 cookie，不删票、不出音频 ── */
        const u2 = _kmusicSessionUid(req);
        if (!u2) return res.status(401).type('text/plain').send('解锁需要 codechat_cookie');
        if (String(u2) !== String(uid)) return res.status(403).type('text/plain').send('cookie 身份与票据 uid 不一致');
        rec.verified = Date.now();
        console.log('[kmusic] 解锁 uid=' + uid + ' song=' + rec.id + ' 剩余' + Math.max(0, rec.exp - Date.now()) + 'ms');
        return res.status(204).end();
    }
    /* ── 兑换跳：K4 官方加载器发的请求（不带 cookie）——必须已被本人解锁 ── */
    if (!rec.verified) {
        kmusicTickets.delete(token);   // 未经解锁的票直接作废，避免被反复试探
        console.log('[kmusic] 未解锁即兑换 → 作废 uid=' + uid + ' song=' + rec.id);
        return res.status(403).type('text/plain').send('票据未经 cookie 解锁');
    }
    const ckUid = _kmusicSessionUid(req);
    if (ckUid && String(ckUid) !== String(uid)) {
        return res.status(403).type('text/plain').send('cookie 身份与 uid 不一致');
    }
    if (rec) kmusicTickets.delete(token);       // ★★ 一次性：碰到就作废，后面任何一步失败都不复用
    /* ★ 票据绑 IP：链接被抄走换个网络也换不到音频 */
    const reqIp = _kmusicIp(req);
    if (rec.ip && reqIp && rec.ip !== reqIp) {
        console.log('[kmusic] IP 不符 ticket=' + rec.ip + ' req=' + reqIp);
        return res.status(403).type('text/plain').send('票据与访问 IP 不一致');
    }
    /* 内部取流：网易云真实播放直链只在服务器内部使用，永不下发 */
    const up = http.get({
        hostname: '127.0.0.1',
        port: 3000,
        path: '/api/music_proxy?id=' + encodeURIComponent(rec.id),
        headers: { 'user-agent': 'cc-kmusic/1.0' }
    }, (ur) => {
        if (ur.statusCode !== 200) {
            console.log('[kmusic] 上游无音频 status=' + ur.statusCode + ' song=' + rec.id);
            try { res.status(ur.statusCode === 404 ? 404 : 502).type('text/plain').send('该歌曲暂无可用音频'); } catch (e) {}
            ur.resume();
            return;
        }
        console.log('[kmusic] 换票成功 song=' + rec.id + ' type=' + (ur.headers['content-type'] || '?'));
        try {
            res.setHeader('Content-Type', ur.headers['content-type'] || 'audio/mpeg');
            if (ur.headers['content-length']) res.setHeader('Content-Length', ur.headers['content-length']);
            res.setHeader('Accept-Ranges', 'none');
            res.setHeader('X-CC-Kmusic', '1');
        } catch (e) {}
        ur.pipe(res);
    });
    up.on('error', () => { try { res.status(502).type('text/plain').send('音频获取失败'); } catch (e) {} });
});

if (require.main === module) {
    // 启动定时任务（仅真实运行服务模式，避免测试/require 误触发群发）
    scanShareJoinExpiry();                                  // 立即扫描一次（运行启动时的临期链接）
    setInterval(scanShareJoinExpiry, 60 * 60 * 1000);       // 之后每小时扫描
    scanMybShareExpiry();                                   // 积木分享码临期提醒
    setInterval(scanMybShareExpiry, 60 * 60 * 1000);
    scanMybPvGc();                                          // 积木预览共享池回收
    setInterval(scanMybPvGc, 60 * 60 * 1000);
    scanOrphanImages();                                     // ★ 孤儿图片回收（论坛配图 / 轮播图）
    setInterval(scanOrphanImages, 6 * 60 * 60 * 1000);      // 之后每 6 小时一次
    _usReconcile();                                         // ★ 存储账本对账（启动先清一次历史幽灵记录）
    setInterval(_usReconcile, 6 * 60 * 60 * 1000);          // 之后每 6 小时一次
    scheduleWeeklyDigest();                                 // 周五 18:00 周报
    server.listen(PORT, '0.0.0.0', () => {
        console.log(`✅ 编程猫社区聊天服务器已启动`);
        console.log(`   http://localhost:${PORT}`);
        console.log(`   WebSocket: ws://localhost:${PORT}/codemao-ws`);
        console.log(`   API: /api/codemao/online, /api/codemao/messages`);
        console.log(`   Kitten4: /api/kitten4/messages/:id, /api/kitten4/notice/:id`);
        console.log(`   数据目录: ${DATA_DIR}`);
    });
}

// 导出内部函数，便于单元测试（不影响作为服务运行）
module.exports = {
    getCategoryAccount: getCategoryAccount,
    getFromForAccount: getFromForAccount,
    getAccountCfg: getAccountCfg,
    getMailTransportForAccount: getMailTransportForAccount,
    getMailTransport: getMailTransport,
    sendMailWithRetry: sendMailWithRetry,
    NOTIFY_MAIL_DEFAULT: NOTIFY_MAIL_DEFAULT,
    MAIL_CATEGORY_ACCOUNT: MAIL_CATEGORY_ACCOUNT,
    // 新增邮件构建器与定时任务辅助（便于测试）
    renderCollabLeaveEmailHtml: renderCollabLeaveEmailHtml,
    renderShareJoinEventEmailHtml: renderShareJoinEventEmailHtml,
    renderWeeklyDigestEmailHtml: renderWeeklyDigestEmailHtml,
    renderPrivacyUpdateEmailHtml: renderPrivacyUpdateEmailHtml,
    findRecruitPostByWorkId: findRecruitPostByWorkId,
    buildWeeklyDigestForAuthor: buildWeeklyDigestForAuthor,
    fetchCodemaoWeeklyLikesBestEffort: fetchCodemaoWeeklyLikesBestEffort,
    readPrivacyVersion: readPrivacyVersion,
    scanShareJoinExpiry: scanShareJoinExpiry,
    sendWeeklyDigests: sendWeeklyDigests,
    scanMybShareExpiry: scanMybShareExpiry,
    scanMybPvGc: scanMybPvGc,
    renderMybShareEmailHtml: renderMybShareEmailHtml,
    renderOsbGetEmailHtml: renderOsbGetEmailHtml,
    readOsbPost: readOsbPost,
    writeOsbPost: writeOsbPost,
    listOsbPosts: listOsbPosts,
    OSB_DIR: OSB_DIR,
    DATA_DIR: DATA_DIR,
    RECRUIT_DIR: RECRUIT_DIR,
    MYB_DIR: MYB_DIR,
    MYB_QUOTA: MYB_QUOTA
};
