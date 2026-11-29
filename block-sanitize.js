// 积木消息清洗（服务端）—— 与扩展侧 codemao-extension/collab-shared.js 的 sanitizeBlockHtml 同源。
// ⚠️ 改动要两边一起改：这里是「别人发来的字符串」入库前的最后一道闸，不清洗 = 存储型 XSS。
// 纯字符串实现（不依赖 DOM/第三方库），因此可以直接单测。

var B_TAGS = ('div,span,p,br,img,b,i,u,s,small,svg,g,path,rect,circle,ellipse,line,polyline,polygon,' +
    'text,tspan,defs,symbol,lineargradient,radialgradient,stop,title,clippath,image,use').split(',');
// ★ 2026-09-24：symbol 必须放行 —— 运算类积木的运算符图标（＋ － × ÷ ＝ ≠ ＜ ≤）是
//   `<use xlink:href="#ccI…">` 指向采集时一起打包的 `<symbol>`；服务端把它剔掉，
//   消息里的运算框就会变成空白方块。
var TAGSET = {};
B_TAGS.forEach(function (t) { TAGSET[t] = 1; });

var B_ATTRS = ('fill,fill-opacity,fill-rule,stroke,stroke-width,stroke-linecap,stroke-linejoin,stroke-dasharray,' +
    'stroke-dashoffset,stroke-opacity,stroke-miterlimit,paint-order,opacity,' +
    'transform,d,points,x,y,x1,y1,x2,y2,cx,cy,r,rx,ry,offset,stop-color,stop-opacity,' +
    'gradientUnits,gradientTransform,width,height,viewBox,font-size,font-family,font-weight,font-style,' +
    'text-anchor,dominant-baseline,xml:space,xmlns,xlink:href,href,src,alt').split(',');
var ATTRSET = {};
// ★ 2026-09-23：小写 key → 规范大小写。SVG 属性大小写敏感，把 viewBox 写成 viewbox 等于没写（内容会被裁）。
B_ATTRS.forEach(function (a) { ATTRSET[a.toLowerCase()] = a; });

var STYLE_OK = {};
('color,background,background-color,background-image,background-size,background-position,background-repeat,' +
    'background-clip,background-origin,background-blend-mode,' +
    'border,border-width,border-style,border-color,border-radius,border-top,border-right,border-bottom,border-left,' +
    'border-top-width,border-right-width,border-bottom-width,border-left-width,border-top-style,border-right-style,' +
    'border-bottom-style,border-left-style,border-top-color,border-right-color,border-bottom-color,border-left-color,' +
    'border-top-left-radius,border-top-right-radius,border-bottom-left-radius,border-bottom-right-radius,' +
    'border-image,border-image-source,border-image-slice,box-shadow,filter,backdrop-filter,clip-path,mask,mask-image,' +
    'mix-blend-mode,isolation,font,font-size,font-family,font-weight,font-style,font-variant,font-stretch,line-height,' +
    'letter-spacing,text-align,text-decoration,text-shadow,text-transform,text-indent,text-overflow,white-space,word-break,' +
    'word-spacing,overflow-wrap,writing-mode,direction,padding,padding-top,padding-right,padding-bottom,padding-left,' +
    'margin,margin-top,margin-right,margin-bottom,margin-left,width,height,min-width,min-height,max-width,max-height,' +
    'object-fit,object-position,aspect-ratio,display,overflow,overflow-x,overflow-y,opacity,visibility,transform,' +
    'transform-origin,transform-style,perspective,vertical-align,box-sizing,flex,flex-grow,flex-shrink,flex-basis,' +
    'flex-direction,flex-wrap,order,align-items,align-self,justify-content,justify-self,align-content,place-items,' +
    'place-content,gap,row-gap,column-gap,grid,grid-template-columns,grid-template-rows,grid-column,grid-row,list-style,' +
    'pointer-events,content,resize,position,z-index,top,right,bottom,left,float,inset,' +
    'fill,fill-opacity,fill-rule,stroke,stroke-width,stroke-linecap,stroke-linejoin,stroke-dasharray,' +
    'stroke-dashoffset,stroke-opacity,stroke-miterlimit,paint-order,clip-rule,shape-rendering,vector-effect,' +
    'marker-start,marker-mid,marker-end,color-interpolation').split(',').forEach(function (p) { STYLE_OK[p] = 1; });

var STYLE_BAN = /expression\s*\(|javascript:|@import|\\/i;   // url() 单独用 urlOk 校验

// background-image 里的 url() 只放行 https:// 和 data:image/
function urlOk(v) {
    var re = /url\(\s*['"]?([^'")]+)/gi, m;
    while ((m = re.exec(v))) {
        var u = m[1].replace(/[\u0000-\u0020]/g, '').replace(/^&quot;|^&apos;|^&#39;|^['"]/, '').replace(/&amp;/g, '&');
        if (!/^(https:\/\/|data:image\/)/i.test(u)) return false;
    }
    return true;
}

function offsetOk(val) {
    var m = /^(-?\d+(?:\.\d+)?)(px|%)$/.exec(String(val).trim());
    if (!m) return false;
    return Math.abs(parseFloat(m[1])) <= 4000;
}

// ★ style 串不能简单地 split(';')：data URL 里带分号（data:image/svg+xml;base64,...），一拆就碎。
function splitDecls(css) {
    var out = [], buf = '', q = 0, depth = 0;
    for (var i = 0; i < css.length; i++) {
        var ch = css[i];
        if (q) { if (ch === q) q = 0; buf += ch; continue; }
        if (ch === '"' || ch === "'") { q = ch; buf += ch; continue; }
        if (ch === '(') depth++;
        else if (ch === ')') { if (depth) depth--; }
        if (ch === ';' && !depth) { out.push(buf); buf = ''; continue; }
        buf += ch;
    }
    if (buf) out.push(buf);
    return out;
}

function cleanStyle(v, allowHidden) {
    var out = [];
    splitDecls(String(v || '')).forEach(function (decl) {
        var i = decl.indexOf(':');
        if (i < 0) return;
        var p = decl.slice(0, i).trim().toLowerCase();
        var val = decl.slice(i + 1).trim();
        if (!p || !val) return;
        if (!STYLE_OK[p]) return;
        if (STYLE_BAN.test(p + ':' + val)) return;
        if (/url\s*\(/i.test(val) && !urlOk(val)) return;
        if (p === 'position' && !/^(relative|static|absolute)$/i.test(val)) return;
        if ((p === 'top' || p === 'left' || p === 'right' || p === 'bottom') && !offsetOk(val)) return;
        if (p === 'z-index') { var z = parseInt(val, 10); if (!(z >= 0 && z <= 99)) return; }
        /* ★ 2026-10-18：display:none / visibility:hidden 本来一律剥掉（防用户发「隐形消息」）。
           但 K4 折叠块就是靠 display:none 藏内部内容的 —— 后端渲染走 allowHidden 通道要保留。 */
        if (!allowHidden) {
            if (p === 'visibility' && /hidden/i.test(val)) return;
            if (p === 'display' && /none/i.test(val)) return;
        }
        if (p === 'float' || p === 'inset') return;
        out.push(p + ':' + val);
    });
    return out.join(';');
}

function cleanAttr(name, value) {
    var n = String(name || '').toLowerCase();
    if (n === 'class') {
        // class 白名单：命名空间化类名 k+7位hex（共享样式表模式）或旧的 ccbN（防止挂钩宿主页 class）
        var cv = String(value || '').trim();
        return /^(ccb\d+|k[0-9a-f]{5,8})( (ccb\d+|k[0-9a-f]{5,8}))*$/.test(cv) ? 'class="' + cv + '"' : '';
    }
    if (n === 'id') {   // ★ 只允许我们自己生成的图标 id（去重后的 <use> 要靠它）
        var iv = String(value || '').trim();
        return /^ccI\d+$/.test(iv) ? 'id="' + iv + '"' : '';
    }
    if (!ATTRSET[n]) return '';
    var v = String(value == null ? '' : value);
    // style 不截断：已过属性白名单。
    // ★ 2026-09-23：data:image 图标 URI 常常一两千字符，一刀切 600 会把它剪断成破图。
    var isUri = (n === 'src' || n === 'xlink:href' || n === 'href');
    // ★ 2026-09-24：d / points 是积木形状的几何数据，长积木单条能到几千上万字符；
    //   一刀切 600 会把路径剪断 → 存进去的消息永远报 `attribute d: Unexpected end of attribute`。
    var isGeom = (n === 'd' || n === 'points');
    // 旧消息里被 600 上限剪断的 d（长度正好 600）会一直刷 attribute d 报错 → 丢掉残缺路径
    if (isGeom && v.length === 600 && /[,\s]\d*\.?\d*$/.test(v)) return '';
    if (n !== 'style' && !isUri && !isGeom && v.length > 600) v = v.slice(0, 600);
    if (isGeom && v.length > 200000) return '';
    if (isUri && v.length > 20000) return '';
    if (/^on/i.test(n)) return '';
    if (isUri) {
        var u = v.replace(/[\u0000-\u0020]/g, '');
        if (!/^(https:\/\/|data:image\/|#)/i.test(u)) return '';
    }
    return ATTRSET[n] + '="' + v.replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;') + '"';
}

function sanitizeBlockHtml(html, allowHidden) {
    if (!html) return '';
    var src = String(html).slice(0, 1200000);
    var out = '';
    var re = /<\s*(\/?)\s*([a-zA-Z][a-zA-Z0-9:-]*)((?:[^>"']|"[^"]*"|'[^']*')*?)(\/?)>/g;
    var last = 0, m, skipDepth = 0;
    while ((m = re.exec(src))) {
        var before = src.slice(last, m.index);
        if (!skipDepth) out += before.replace(/[<>]/g, '');
        last = m.index + m[0].length;
        var closing = m[1] === '/';
        var tag = m[2].toLowerCase();
        var attrsRaw = m[3] || '';
        if (tag === 'script' || tag === 'style' || tag === 'iframe' || tag === 'object' || tag === 'embed' ||
            tag === 'link' || tag === 'meta' || tag === 'form' || tag === 'svg:script') {
            if (!closing) skipDepth++;
            else if (skipDepth) skipDepth--;
            continue;
        }
        if (!TAGSET[tag]) continue;
        var keepName = (tag === 'clippath') ? 'clipPath' : tag;
        if (closing) { out += '</' + keepName + '>'; continue; }
        var parts = [];
        var ar = /([a-zA-Z_:][-a-zA-Z0-9_:.]*)\s*=\s*("[^"]*"|'[^']*'|[^\s>]+)/g, am;
        while ((am = ar.exec(attrsRaw))) {
            var an = am[1], av = am[2];
            if (av && (av[0] === '"' || av[0] === "'")) av = av.slice(1, -1);
            if (an.toLowerCase() === 'style') {
                var cs = cleanStyle(av, allowHidden);
                if (cs) parts.push('style="' + cs.replace(/"/g, '') + '"');
            } else {
                var pa = cleanAttr(an, av);
                if (pa) parts.push(pa);
            }
        }
        out += '<' + keepName + (parts.length ? ' ' + parts.join(' ') : '') + '>';
    }
    if (!skipDepth) out += src.slice(last).replace(/[<>]/g, '');
    return out;
}

// 纯字符串 CSS 清洗：只留「选择器里含命名空间类」的普通规则，丢所有 at-rule
function sanitizeBlockCss(css, allowHidden) {
    if (!css) return '';
    var src = String(css).slice(0, 60000).replace(/\/\*[\s\S]*?\*\//g, '');
    var out = [], i = 0, total = 0;
    while (i < src.length) {
        var b = src.indexOf('{', i);
        if (b < 0) break;
        var sel = src.slice(i, b).trim();
        // 配对右括号（支持嵌套）
        var depth = 0, e = -1;
        for (var q = b; q < src.length; q++) {
            if (src[q] === '{') depth++;
            else if (src[q] === '}') { depth--; if (depth === 0) { e = q; break; } }
        }
        if (e < 0) break;
        var body = src.slice(b + 1, e);
        i = e + 1;
        if (!sel || sel.charAt(0) === '@' || sel.indexOf('@') >= 0) continue;
        if (!/^[\s,>+~.#:()\-a-zA-Z0-9_]*$/.test(sel)) continue;
        if (!/ccb\d+/.test(sel)) continue;
        var cb = cleanStyle(body, allowHidden);
        if (!cb) continue;
        var rule = sel + '{' + cb + '}';
        if (total + rule.length > 55000) break;
        out.push(rule); total += rule.length;
    }
    return out.join('');
}

// 对外：把任意 block 输入清洗成 { html, css, w, h } 或 null
function cleanBlock(b, opts) {
    try {
        if (!b || typeof b !== 'object') return null;
        var allowHidden = !!(opts && opts.allowHidden);   // ★ 2026-10-18：后端渲染（可信来源）允许 display:none
        if (String(b.html || '').length > 1200000) return null;   // ★ 2026-09-24：1.2MB 以上直接拒（与下面的截断上限一致）
        var html = sanitizeBlockHtml(b.html, allowHidden);
        if (!html || html.length < 8) return null;
        if (html.length > 1200000) return null;
        var css = sanitizeBlockCss(b.css, allowHidden);
        if (css.length > 55000) return null;
        var w = Math.max(1, Math.min(4000, Number(b.w) || 0)) || 0;
        var h = Math.max(1, Math.min(4000, Number(b.h) || 0)) || 0;
        var out = { html: html, css: css, w: Math.round(w), h: Math.round(h) };
        // ★ 2026-09-24：共享样式表模式 —— 只允许我们自己的域名 + .css；主题变量只放行 --name:value
        try {
            if (b.cssUrl && /^https:\/\/codechat\.codemao\.64mowan\.top\/[A-Za-z0-9._-]{1,64}\.css$/.test(String(b.cssUrl))) out.cssUrl = String(b.cssUrl);
            if (b.cssVars) {
                var vs = String(b.cssVars).split(';').filter(function (d) {
                    return /^--[A-Za-z0-9_-]{1,40}\s*:\s*[^;{}<>"']{1,60}$/.test(String(d).trim());
                }).join(';').slice(0, 2000);
                if (vs) out.cssVars = vs;
            }
        } catch (e) {}
        // ★ 2026-09-24：Blockly 积木数据（「放入积木」用）。只放行 <xml>/<block> 开头的合法内容，
        //   一律拒掉 DOCTYPE/ENTITY（XXE）、脚本、处理指令。
        try {
            if (b.xml) {
                var raw = String(b.xml).slice(0, 200000).replace(/[\u0000-\u0008\u000b\u000c\u000e-\u001f]/g, '');
                if (/^\s*<!--/.test(raw)) raw = raw.replace(/^\s*<!--[\s\S]*?-->/, '').trim();
                if (/^\s*<xml[\s>]/i.test(raw) || /^\s*<block[\s>]/i.test(raw)) {
                    if (!/<!DOCTYPE|<!ENTITY|<script|<iframe|javascript:|<\?xml-stylesheet/i.test(raw)) out.xml = raw;
                }
            }
        } catch (e) {}
        // ★ 2026-09-24：变量定义（id→名字）。变量积木的 <field name="VAR"> 存的只是作品内的变量 id，
        //   换个作品就没名字 → 显示「?」。把名字一起带上，插入前才能先把公有变量建出来。
        try {
            if (b.vars && b.vars.length) {
                var vs = [];
                for (var vi = 0; vi < b.vars.length && vi < 200; vi++) {
                    var v = b.vars[vi];
                    if (!v || typeof v !== 'object') continue;
                    var vid = String(v.id || '').slice(0, 64);
                    var vnm = String(v.name || '').slice(0, 60).replace(/[\u0000-\u001f<>"']/g, '');
                    if (!vid || !vnm) continue;
                    if (!/^[A-Za-z0-9_-]{1,64}$/.test(vid)) continue;
                    vs.push({ id: vid, name: vnm, type: v.type === 'list' ? 'list' : 'any', is_global: v.is_global !== false });
                }
                if (vs.length) out.vars = vs;
            }
        } catch (e) {}
        return out;
    } catch (e) { return null; }
}

module.exports = { sanitizeBlockHtml: sanitizeBlockHtml, sanitizeBlockCss: sanitizeBlockCss, cleanBlock: cleanBlock };
