# CodeChat 服务端

CodeChat 扩展的配套服务端。提供登录签发、聊天（WebSocket）、论坛、协作者招募、作品分享、举报审核等功能。

> 这是**第三方非官方**项目，与编程猫官方无关。

---

## 一、运行要求

| 项 | 要求 |
|---|---|
| Node.js | >= 18（使用了 `AbortSignal.timeout`、全局 `fetch`） |
| 内存 | 建议 >= 512MB |
| 磁盘 | 建议 >= 2GB（用户图片按需增长） |

### 依赖

```bash
npm i express ws multer nodemailer sharp
```

> `sharp` 用于图片处理；若只跑最小功能可以去掉，但相关接口会报错。

---

## 二、快速开始

```bash
# 1. 准备目录
mkdir -p /var/www/codechat/codemao_data
mkdir -p /etc/codechat

# 2. 放服务端文件
cp codemao-server.public.js /var/www/codechat/codemao-server.js

# 3. 配置环境变量（见下节）
export PORT=3003
export NOTIFY_MAIL_USER='your@mail.com'
export NOTIFY_MAIL_PASS='your-smtp-password'

# 4. 启动
node /var/www/codechat/codemao-server.js
```

访问 `http://localhost:3003` 应返回官网页面。

---

## 三、环境变量

| 变量 | 默认 | 说明 |
|---|---|---|
| `PORT` | `3003` | 监听端口 |
| `WS_MAX_CONNECTIONS` | `1500` | WebSocket 总连接上限 |
| `NOTIFY_MAIL_USER` | `notifaction@codechat.codemao.cn` | 通知邮件发件账号 |
| `NOTIFY_MAIL_PASS` | 空 | 发件账号密码 / 授权码。**留空则禁用发信** |
| `MAIL_CONFIG_FILE` | `/etc/64mowan/mail-config.json` | 邮件配置文件（优先于上面两项） |
| `NODE_ENV` | - | 设为 `development` 会输出调试 token，**生产环境勿设** |

---

## 四、必需的外部文件

服务端不会自动创建以下文件，**首次运行前必须手动准备**，否则相关功能报错：

### 1. `auth_secret.json` — 会话签名密钥

```json
{ "secret": "至少 64 位随机字符串", "createdAt": 1700000000000 }
```

生成：

```bash
node -e "console.log(require('crypto').randomBytes(32).toString('hex'))"
```

> ⚠️ **这个密钥一旦公开，任何人都能伪造任意用户的登录票据。**
> 不要提交进 git，不要出现在日志里。文件权限建议 `600`。

### 2. `mail-config.json` — 邮件账号（可选）

```json
{
  "accounts": {
    "safety":   { "user": "safety@example.com",   "pass": "xxx", "host": "smtp.example.com", "port": 465 },
    "notifaction": { "user": "notify@example.com", "pass": "xxx", "host": "smtp.example.com", "port": 465 }
  }
}
```

### 3. `admin_users.json` — 管理员（可选）

首次通过 `/api/codemao/admin/register` 创建，密码以 `salt + hash` 存储，代码中无明文。

---

## 五、数据目录

所有运行时数据在 `codemao_data/`（由代码 `__dirname` 推导）：

| 文件 | 内容 |
|---|---|
| `auth_secret.json` | 会话签名密钥 |
| `users.json` | 用户资料 |
| `cc_uid_map.json` | 编程猫 uid ↔ CodeChat ccUid 映射 |
| `cc_identities.json` | 双身份绑定记录 |
| `messages.json` | 私聊消息 |
| `forum_*.json` | 论坛帖子与评论 |
| `k4_recruit/` | 协作者招募 |
| `chat_images/` 等 | 用户上传图片 |

> 备份请直接打包整个 `codemao_data/`。注意其中含 `auth_secret.json`，备份文件也不要外传。

---

## 六、安全说明

### 凭据处理

- **服务器不保存用户的编程猫 / PICKCAT 登录 cookie。**
  登录核验时 cookie 只在**单次请求的内存**中作为局部变量使用，用完即弃，不写盘、不入库、不写日志。
- 日志只记录 cookie 的**长度和名称**，从不记录值。
- `codechat_token` 使用 HMAC-SHA256 签名，格式 `<ccUid>.<过期毫秒>.<签名>`。

### 已修复的历史漏洞

| 时间 | 问题 | 修复 |
|---|---|---|
| 2026-11-29 | `/api/cc/assert/auto` 直接采信客户端自报的 uid，可冒充任意用户接管账号 | 必须持匹配票据 / cookie 经官方接口核验 / bindSecret / pAssert |
| 2026-11-29 | WebSocket 无票据时采信 `user_online` 自报 uid，可冒充发言 | 外部 IP 无票据一律拒绝并断开 |
| 2026-11-29 | 换账号后仍以旧身份续签 | 带 cookie 的续签必须核对票据与 cookie 一致 |

### 部署建议

- **必须**放在反向代理（nginx）后面，并启用 HTTPS。服务端依赖 `X-Forwarded-For` 取真实 IP。
- 不要直接暴露 `codemao_data/` 目录。
- `auth_secret.json` 权限设为 `600`，属主为运行服务的用户。

---

## 七、与扩展的关系

扩展通过 `CC_SERVER` 常量指向本服务端。若你改了域名，需要同时改扩展的 `config.js`。

主要接口：

| 接口 | 用途 |
|---|---|
| `POST /api/codemao/auth/session` | 用编程猫 cookie 换取 `codechat_token` |
| `POST /api/cc/assert/auto` | 双身份断言合并 |
| `GET /api/cc/me` | 当前身份 |
| `GET /api/cc/my/data` | 导出本人全部数据 |
| `POST /api/cc/my/delete` | 删除本人数据（需二次确认） |
| `WS /codemao-ws` | 聊天与在线状态 |

---

## 八、许可证

见仓库根目录 `LICENSE`。


---

## 关于本仓库

这是 CodeChat 扩展的服务端，从主仓库 `qnczzmn/codechat-extension` 的 `site/` 目录中独立出来，方便单独部署和审阅。

扩展本身：https://github.com/qnczzmn/codechat-extension

### 开源说明

代码与线上运行的版本**完全一致**（逐行 diff 验证，0 处差异）。

唯一的差异是**凭据位置**：所有密码、密钥均通过环境变量或 `/etc/64mowan/mail-config.json` 提供，仓库里不含任何真实凭据。

如果你发现任何遗漏的敏感信息，请通过 `safety@codechat.codemao.64mowan.top` 联系。
