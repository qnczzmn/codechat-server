// CodeChat 内容安全模块 —— 敏感词拦截（保守词库）
// 职责：对用户生成内容（消息、帖子、评论、公告）做敏感词判定
// 用法：const mod = require('./moderation');
//       mod.check('文本') -> { pass: true } 或 { pass: false, word: 'xxx', category: 'xxx' }
'use strict';

// ============ 保守词库（只拦明确违规，避免误伤同学间正常交流） ============
// 分类：illegal（违法）、porn（色情）、abuse（辱骂/人身攻击）、scam（诈骗）
// 说明：按用户要求不收广告引流类（QQ群/微信号/手机号/外链）—— 低频且易误伤
const WORD_LIST = {
    illegal: [
        '毒品', '冰毒', '海洛因', '大麻', '摇头丸', 'k粉', '氯胺酮',
        '枪支', '枪械', '弹药', '炸药', '爆炸物', '雷管',
        '赌博', '赌场', '博彩', '洗钱', '传销', '邪教',
        '代刷', '刷单', '跑分', '黑产', '灰产'
    ],
    porn: [
        '色情', '裸聊', '裸照', '裸体', '情色', 'av女优', '成人影片',
        '约炮', '一夜情', '嫖娼', '卖淫', '援交'
    ],
    abuse: [
        '傻逼', '傻b', '煞笔', '沙雕逼', '妈的', '妈逼', '草泥马', '尼玛草',
        '废物', '去死', '自杀', '你妈死了', '全家死',
        '贱货', '婊子', 'bitch', 'fuck', 'shit'
    ],
    scam: [
        '中奖', '免费送vip', '加群领', '代练', '刷钻', '刷武器',
        '点击链接领', '扫二维码领', '转账', '收款码', '验证码发给我'
    ]
};

// 词库持久化文件（后台可扩展）
const fs = require('fs');
const path = require('path');
const DATA_FILE = path.join(__dirname, 'moderation_words.json');

let wordMap = null; // 缓存：word -> category

function loadWords() {
    try {
        if (fs.existsSync(DATA_FILE)) {
            const custom = JSON.parse(fs.readFileSync(DATA_FILE, 'utf8'));
            wordMap = {};
            for (const cat of Object.keys(WORD_LIST)) {
                // 内置词 + 自定义词（自定义词可覆盖：word -> category 或 word -> false 表示豁免）
                (WORD_LIST[cat] || []).forEach(w => { wordMap[w] = cat; });
            }
            if (custom && typeof custom === 'object') {
                for (const [w, cat] of Object.entries(custom)) {
                    if (cat === false) delete wordMap[w];   // 豁免
                    else wordMap[w] = cat;                  // 新增/覆盖
                }
            }
            return;
        }
    } catch (e) { /* 忽略，用内置词库 */ }
    // 无自定义文件
    wordMap = {};
    for (const cat of Object.keys(WORD_LIST)) {
        (WORD_LIST[cat] || []).forEach(w => { wordMap[w] = cat; });
    }
}

// 首次加载
loadWords();

// ============ 核心判定 ============
function check(text) {
    if (!text || typeof text !== 'string') return { pass: true };
    const lower = text.toLowerCase();
    for (const [word, category] of Object.entries(wordMap)) {
        if (lower.indexOf(word.toLowerCase()) !== -1) {
            return { pass: false, word, category };
        }
    }
    return { pass: true };
}

// ============ 违禁词打码：违规词替换为星号（按词长） ============
function mask(text) {
    if (!text || typeof text !== 'string') return { masked: text || '', count: 0, replaced: [] };
    let result = text;
    let count = 0;
    const replaced = [];
    for (const [word, category] of Object.entries(wordMap)) {
        const lower = result.toLowerCase();
        const idx = lower.indexOf(word.toLowerCase());
        if (idx !== -1) {
            const stars = '*'.repeat(Math.max(word.length, 3));
            result = result.substring(0, idx) + stars + result.substring(idx + word.length);
            count++;
            replaced.push(word);
        }
    }
    return { masked: result, count, replaced };
}

// ============ 工具：容忍同义词的宽松匹配（可选扩展） ============
// 简单处理常见变体：数字0/1替换为o/l等（暂不启用，避免误伤）

// ============ 后台管理接口 ============
// addWord(word, category) / removeWord(word) / getWords()
function addWord(word, category) {
    let custom = {};
    try { if (fs.existsSync(DATA_FILE)) custom = JSON.parse(fs.readFileSync(DATA_FILE, 'utf8')); } catch (e) {}
    custom[word] = category || 'custom';
    fs.writeFileSync(DATA_FILE, JSON.stringify(custom, null, 2));
    loadWords();
}

function removeWord(word) {
    let custom = {};
    try { if (fs.existsSync(DATA_FILE)) custom = JSON.parse(fs.readFileSync(DATA_FILE, 'utf8')); } catch (e) {}
    delete custom[word];
    fs.writeFileSync(DATA_FILE, JSON.stringify(custom, null, 2));
    loadWords();
}

function getWords() {
    return { builtin: WORD_LIST, custom: (() => { try { return fs.existsSync(DATA_FILE) ? JSON.parse(fs.readFileSync(DATA_FILE, 'utf8')) : {}; } catch (e) { return {}; } })() };
}

module.exports = { check, mask, addWord, removeWord, getWords };
