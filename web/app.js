let finishAsk=0, finishSent=0, startBusy=false, drawData=null;
let wakeMsg="Keeping the screen on…", wake=null;
async function keepAwake(){
  if(!("wakeLock" in navigator)){ wakeMsg="This browser can't keep the screen on here – set the tablet's screen timeout to Never (or the longest) in its settings."; return; }
  try{ wake=await navigator.wakeLock.request("screen"); wakeMsg="The screen stays on while this page is open.";
    wake.addEventListener("release",()=>{ wake=null; }); }
  catch(e){ wakeMsg="The screen may turn off – set the tablet's screen timeout to Never (or the longest) in its settings."; }
}
document.addEventListener("visibilitychange",()=>{ if(document.visibilityState==="visible"&&!wake) keepAwake(); });
document.addEventListener("pointerdown",()=>{ if(!wake) keepAwake(); },{once:true});
keepAwake();
let st=null, linkDown=false, tab="race", hist=[], histAt=0;
// ---- find the kit on another address (home Wi-Fi number, hotspot, name.local, Tailscale) when this one stops answering ----
// a sign-in carried across the jump (cookies belong to one address): ?irbt=<token>, then removed from the address bar
(function(){ const m=/[?&]irbt=([0-9a-f]{8,64})/.exec(location.search); if(!m) return;
  if(!/irb_token=/.test(document.cookie)) document.cookie="irb_token="+m[1]+"; Max-Age=31536000; Path=/; SameSite=Strict";
  try{ history.replaceState(null,"",location.pathname+location.hash); }catch(e){} })();
let failN=0, findAt=0, finding=false, findMsg="";
function kitSaved(){ try{ return JSON.parse(localStorage.getItem("irb_kit")||"null")||{}; }catch(e){ return {}; } }
function kitRemember(){ if(!st||!st.kit_id||!st.addrs) return; const o=kitSaved();
  const old=o.id===st.kit_id?(o.addrs||[]):[], a=st.addrs.concat(old.filter(x=>st.addrs.indexOf(x)<0)).slice(0,10);
  if(o.id!==st.kit_id||JSON.stringify(a)!==JSON.stringify(o.addrs)){ try{ localStorage.setItem("irb_kit",JSON.stringify({id:st.kit_id,addrs:a})); }catch(e){} } }
async function findKit(){
  if(finding||/^(localhost|127\.0\.0\.1)$/.test(location.hostname)) return;
  const o=kitSaved(), here=location.origin, c=(o.addrs||[]).filter(u=>u!==here);
  if(!o.id||!c.length) return;
  finding=true; findAt=Date.now(); findMsg="Looking for the kit on its other addresses…";
  const probe=u=>new Promise((ok,no)=>{ const ab=new AbortController(), t=setTimeout(()=>ab.abort(),2500);
    fetch(u+"/api/hi",{cache:"no-store",signal:ab.signal}).then(r=>r.json()).then(j=>{ clearTimeout(t); j&&j.kit===o.id?ok(u):no(); }).catch(()=>{ clearTimeout(t); no(); }); });
  try{ const u=await Promise.any(c.map(probe)); const m=/(?:^|; )irb_token=([0-9a-f]+)/.exec(document.cookie);
    findMsg="Found the kit at "+u.replace(/^https?:\/\//,"")+" – moving there…"; render();
    location.replace(u+"/"+(m?"?irbt="+m[1]:"")+location.hash); return; }
  catch(e){ findMsg="Not found on its other addresses yet – still trying."; }
  finding=false; }
// phones that opened the link inside Messenger/Facebook/Instagram etc. often lose the connection: offer the real browser
function inAppBrowser(){ const ua=navigator.userAgent||""; return /FBAN|FBAV|FB_IAB|FBIOS|Instagram|Messenger|Line\/|Snapchat|TikTok|musical_ly|; wv\)/.test(ua); }
function copyLink(){ const i=document.createElement("input"); i.value=location.href; document.body.appendChild(i); i.select(); let ok=false;
  try{ ok=document.execCommand("copy"); }catch(e){} i.remove(); toast(ok?"Link copied – paste it into Chrome or Safari":"Copy this address: "+location.href); }
function iabBanner(){ if(!inAppBrowser()||document.getElementById("iab")) return; const and=/Android/i.test(navigator.userAgent), d=document.createElement("div"); d.id="iab";
  d.innerHTML=`<b>Open this in your phone's browser</b><span>You're inside another app (like Messenger), which can drop the connection to the timing desk.</span>
    <div class="row" style="margin-top:6px">${and?`<a class="btn pri" href="intent://${location.host}${location.pathname}${location.hash}#Intent;scheme=http;package=com.android.chrome;end">Open in Chrome</a>`:""}
    <button class="btn" onclick="copyLink()">Copy link</button><button class="btn" onclick="this.closest('#iab').remove()">Close</button></div>
    ${and?"":`<span class="mute">iPhone: tap the share button or ••• and choose Open in Safari.</span>`}<span class="mute" style="font-size:14px">${esc(location.host)}</span>`;
  document.body.prepend(d); }
document.addEventListener("DOMContentLoaded",iabBanner); setTimeout(iabBanner,50);
const TOO_CLOSE_US=10000;
const $=id=>document.getElementById(id);
const esc=s=>String(s).replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
function ft(us){ if(us==null) return "—"; const cs=Math.floor(us/10000), m=Math.floor(cs/6000),     // hundredths, cut not rounded
  s=Math.floor(cs/100)%60, r=cs%100; return (m?m+":"+String(s).padStart(2,"0"):s)+"."+String(r).padStart(2,"0"); }
const cs_=us=>us==null?null:us-us%10000;
// a draw shows "=" on every crew sharing the place (=5, =5, 7)
function drawList(r){ const c={}; ((r&&r.rows)||[]).forEach(x=>{ if(x.place) c[x.place]=(c[x.place]||0)+1; }); return ((r&&r.rows)||[]).filter(x=>x.place&&c[x.place]>1).map(x=>x.lane); }
const drawn=(r,l)=>drawList(r).includes(l);
// F1 style: the leader shows a time, everyone else how far behind
function winT(res){ const w=((res&&res.rows)||[]).filter(r=>r.place&&r.t_us!=null).sort((a,b)=>a.place-b.place||a.t_us-b.t_us)[0]; return w?cs_(w.t_us):null; }
function f1(t,w){ if(t==null) return ""; t=cs_(t); return w==null||t<=w?ft(t):"+"+ft(t-w); }
// live timing tower: most presses first; same number of presses – whoever pressed first.
// Gap = behind the leader at the same press; "+1 lap" once the leader has pressed again before this crew caught up
function tower(){
  const L=st.lanes.map(l=>({lane:l,h:(st.live[String(l)]||[]).map(cs_)}));
  const p=L.filter(x=>x.h.length).sort((a,b)=>b.h.length-a.h.length||a.h[a.h.length-1]-b.h[b.h.length-1]||a.lane-b.lane), ld=p[0];
  return {pressed:p.map((x,i)=>{ const n=x.h.length, last=x.h[n-1]; let txt;
      if(!i) txt=ft(last);
      else { let k=0; for(let j=n;j<ld.h.length;j++) if(ld.h[j]<last) k++;
        txt=k?`+${k} lap${k>1?"s":""}`:"+"+ft(last-ld.h[n-1]); }
      return {lane:x.lane,pos:i+1,txt}; }),
    waiting:L.filter(x=>!x.h.length).map(x=>x.lane)};
}
// rows slide to their new places (FLIP) – a redraw part-way through carries on to the same end time
let slideEnd=0, slideCtx={};
function slideCtxNow(){ const s=st.state; return s==="RACING"?"r"+(st.race+1):s==="DONE"&&st.results?"r"+st.results.race:""; }
function slideRender(sel,key,draw){
  const ctx=slideCtxNow(), before={}, same=ctx&&ctx===slideCtx[key];
  if(same) document.querySelectorAll(sel).forEach(e=>{ const r=e.getBoundingClientRect(); before[e.dataset.lane]=[r.left,r.top]; });
  slideCtx[key]=ctx;
  draw();
  if(!same||matchMedia("(prefers-reduced-motion: reduce)").matches) return;
  const mv=[];
  document.querySelectorAll(sel).forEach(e=>{ const o=before[e.dataset.lane];
    if(o==null){ e.classList.add("arrive"); return; }
    const r=e.getBoundingClientRect(), dx=o[0]-r.left, dy=o[1]-r.top; if(Math.abs(dx)<2&&Math.abs(dy)<2) return;
    e.style.transition="none"; e.style.transform=`translate(${dx}px,${dy}px)`; mv.push(e); });
  if(!mv.length) return;
  document.body.offsetHeight;
  const now=Date.now(); if(now>=slideEnd) slideEnd=now+1000; const ms=Math.max(150,slideEnd-now);
  mv.forEach(e=>{ e.classList.add("moving"); e.style.transition=`transform ${ms}ms cubic-bezier(.4,0,.2,1)`; e.style.transform="";
    setTimeout(()=>{ e.classList.remove("moving"); e.style.transition=""; },ms+80); });
}
function clock(sec){ const m=Math.floor(sec/60), s=Math.floor(sec%60), t=Math.floor(sec*10)%10;
  return m+":"+String(s).padStart(2,"0")+"."+t; }
function toast(t,ms){ const e=$("toast"); e.textContent=t; e.style.display="block"; clearTimeout(e._t);
  e._t=setTimeout(()=>e.style.display="none",ms||2500); }
function myName(){ try{ return localStorage.getItem("irb_name")||""; }catch(e){ return ""; } }
function setMyName(v){ try{ localStorage.setItem("irb_name",v.trim()); }catch(e){} }
async function post(url,data){ try{ const r=await fetch(url,{method:"POST",headers:{"Content-Type":"application/json"},
  body:JSON.stringify(Object.assign({who:myName()||(st&&st.local?"Timing desk":"?")},data))}); const j=await r.json(); if(j.result!=="ok") toast(j.result); return j.result; }catch(e){ toast("No link to the timing Pi"); } }
function cmd(c,expect){ return post("/api/cmd",{cmd:c,expect:expect}); }
document.querySelectorAll(".tab").forEach(b=>b.onclick=()=>{ tab=b.dataset.t;
  document.querySelectorAll(".tab").forEach(x=>x.classList.toggle("on",x===b));
  ["race","results","program","marshal","history","system"].forEach(s=>$(s).hidden=(s!==tab)); closeSheet(); lastKey=""; render(); rememberTab(); });
function rememberTab(){ if(!location.hash&&tabRestored) try{ sessionStorage.setItem("irb_tab",JSON.stringify({tab:tab,sys:sysPage||"today",rv:rView})); }catch(e){} }
const TABS={master:["race","history","program","marshal","system"],admin:["history","program","system"],
  starter:["race","system"],marshal:["marshal","system"],viewer:["race"]};
let tabRole="", tabRestored=false;
let justLogged=false;
function applyTabs(){
  // each access level sees only its own tabs; Master and Admin reach the Marshal screen from System
  const role=st&&st.role||"viewer", ok=role==="master"&&st.mode==null?["race"]:role==="master"&&st.mode==="basic"?["race","system"]:(TABS[role]||TABS.viewer);
  const tk=role+(st&&st.mode); if(tk===tabRole) return; tabRole=tk;
  document.querySelectorAll(".tab").forEach(b=>b.hidden=!ok.includes(b.dataset.t));
  document.querySelector("header").classList.toggle("six",ok.length>4);
  if(backAfterRestart(ok)) return;
  if(justLogged){ justLogged=false; goTab(ok[0]); return; }
  if(!tabRestored){ tabRestored=true;      // a refresh stays on the page you were on
    let b=null; try{ b=JSON.parse(sessionStorage.getItem("irb_tab")||"null"); }catch(e){}
    if(b&&b.tab&&b.tab!==tab&&(ok.includes(b.tab)||(b.tab==="marshal"&&(role==="master"||role==="admin")))){
      if(b.sys) sysView=b.sys; if(b.rv!=null) rView=b.rv; goTab(b.tab); return; }
    if(b&&b.sys) sysView=b.sys; }
  if(!ok.includes(tab)&&!(tab==="marshal"&&(role==="master"||role==="admin")&&st.mode==="full")) goTab(ok[0]);
}

function heatLabel(h){ return h?`${h.div} · ${h.round} · Heat ${h.no}`:""; }
function shownHeat(){
  if(st.state==="DONE"&&st.results) return st.results.heat||null;
  if(st.state==="RACING") return st.race_heat||st.heat;
  return st.heat;
}
function crewOf(h,l){ return h&&h.crews?h.crews[String(l)]||"":""; }
function checkOf(h,l){ return h&&st&&st.checkin&&st.checkin[h.heat_id]?st.checkin[h.heat_id][String(l)]||"":""; }
function banner(){
  if(linkDown||!st) return `<div class="banner b-off"><div><div class="big">No link to the timing Pi</div>
    <div class="sub">Check this device is on the timing Wi-Fi. The timing box keeps timing and saving while the link is down.${findMsg?"<br>"+esc(findMsg):""}</div></div></div>`;
  if(!st.connected) return `<div class="banner b-off"><div><div class="big">Timing box not connected</div>
    <div class="sub">Plug the timing box's USB cable into the Pi.</div></div></div>`;
  if(st.at_prompt) return `<div class="banner b-off"><div><div class="big">Timing program stopped</div>
    <div class="sub">Go to System and press Restart timing program.</div></div></div>`;
  const s=st.state, r=st.race;
  if(s==="RACING") return `<div class="banner b-racing"><div><div class="big">RACING</div>
    <div class="sub">Race ${r+1}${st.race_heat?" · "+esc(heatLabel(st.race_heat)):""}</div></div><div class="clock" id="clock">${clock(st.elapsed||0)}</div></div>`;
  if(s==="ARMED") return `<div class="banner b-armed"><div><div class="big">SET – waiting for GO</div>
    <div class="sub">Race ${r+1}${st.heat&&!isBasic()?" · "+esc(heatLabel(st.heat)):""}</div></div></div>`;
  if(s==="DONE") return `<div class="banner b-done"><div><div class="big">Race ${r} finished</div>
    ${st.confirmed?`<div class="sub">Results confirmed ✓</div>`:""}</div></div>`;
  return `<div class="banner b-idle"><div><div class="big">Ready – press SET</div>
    <div class="sub">${r?("Last race: "+r):"No races yet"}</div></div></div>`;
}
let wizOpen=null, joinDone=false;
function wizSteps(){ return wizStepsAll().filter(x=>!x.skip); }
function wizStepsAll(){
  const pg=st.program||{}, lt=st.last_test, b=st.brand||{}, j=st.join||{};
  return [
    {k:"box",title:"Timing box",ok:st.connected&&!st.faults.length,
     status:!st.connected?"Not connected":st.faults.length?"Check wiring: "+st.faults.join(", "):"Connected · wiring OK",
     body:()=>!st.connected?`<p>Plug the timing box's USB cable into the Pi. The app finds the box by itself.</p>`
       :st.faults.length?`<p>These look unplugged or held down: <b>${esc(st.faults.join(", "))}</b>. Check those cables.</p>`:`<p class="ok">All good – nothing to do.</p>`},
    {k:"lanes",skip:true,title:"Lanes",ok:!!st.lanes_use&&(!st.connected||!st.lanes_cmd||st.lanes.length===st.lanes_use),
     status:st.lanes_use?st.lanes_use+" lane"+(st.lanes_use>1?"s":"")+" in use":"How many lanes are you racing?",
     body:()=>`<p class="mute" style="margin-top:0">Pick how many lanes you're using today. The others are ignored, so they won't show cable warnings.</p>${lanesButtons()}`},
    {k:"club",opt:true,title:"Club and event",ok:!!b.club,status:b.club?b.club+(b.event?" · "+b.event:""):"Shown on the screens and join card",
     body:()=>`<div class="wform"><input type="text" id="bclub" value="${esc(b.club||"")}" placeholder="Club name, e.g. Kurrawa SLSC" maxlength="40">
       <input type="text" id="bevent" value="${esc(b.event||"")}" placeholder="Event, e.g. Club IRB Carnival" maxlength="40"></div>
       <div class="row" style="align-items:center"><button class="btn pri" onclick="saveBrand()">Save</button>
       <label class="btn">${b.logo?"Change logo":"Add logo (optional)"}<input type="file" accept="image/*" style="display:none" onchange="logoPick(this)"></label>
       ${b.logo?`<img src="/logo?v=${b.logo}" alt="" style="height:44px"><button class="btn sm" onclick="brandDo({logo:''},'Logo removed')">Remove logo</button>`:""}</div>`},
    {k:"heats",skip:isBasic(),title:"How heats are run",ok:pg.mode!=null,status:pg.mode==="on"?"Program on":pg.mode==="off"?"No program – heats chosen by hand":"Not chosen yet",
     body:()=>`<div class="choice"><button class="btn" onclick="${st.draw?"goTab('program')":"openLoad()"}">Use LiveHeats<small>${st.draw?"Draw loaded – choose its schedule on the Program tab":"Load the event's draw from LiveHeats (needs internet)"}</small></button>
       <button class="btn" onclick="goTab('program')">Build our own program<small>Type in the events, rounds and heats</small></button>
       <button class="btn" onclick="progDo({mode:'off'},'No program – choose heats one at a time')">No program<small>Pick each heat by hand before SET</small></button></div>`},
    {k:"phones",opt:true,title:"Phones",ok:!!j.ssid,status:j.ssid?"Wi-Fi: "+j.ssid:"Wi-Fi not added",
     body:()=>`<p class="mute" style="margin-top:0">The Wi-Fi officials join – it goes on the join card as a QR code.</p>
       <div class="wform"><input type="text" id="wssid" value="${esc(((st.access||{}).net||{}).ssid||"")}" placeholder="Wi-Fi name"><input type="text" id="wpass" value="${esc(((st.access||{}).net||{}).pass||"")}" placeholder="Wi-Fi password"></div>
       <div class="row"><button class="btn pri" onclick="offDo({net:{ssid:$('wssid').value,pass:$('wpass').value,addr:a_addr()}},'Saved')">Save Wi-Fi</button></div>`},
    {k:"test",title:"Button test",ok:!!(lt&&lt.date===st.today&&!lt.missing.length&&!(lt.clash||[]).length&&!lanesAsk()),
     status:st.learn!=null?"Setting the lane order":st.test?"Running now":lt&&lt.date===st.today?((lt.missing.length||(lt.clash||[]).length)?testProblems()+" – fix and test again":"All buttons worked"):"Not done today",
     body:()=>st.test?`<p>Press every button – each lane, SET, GO, hold FINISH for 1 second, then press the emergency stop and twist it to release. Then end the test.</p><div class="row"><button class="btn pri" onclick="sysView='today';goTab('system')">Show the test</button></div>`
       :`${lanesAskHtml()}<p>Someone at the water presses every button while you watch the screen. It's the only way to find a broken FINISH cable. The lanes pressed become today's lanes.</p>
       <div class="row"><button class="btn pri" ${st.connected&&(st.state==="IDLE"||st.state==="DONE")?"":"disabled"} onclick="cmd('test on').then(()=>{sysView='today';goTab('system')})">Start button test</button></div>`},
    {k:"card",opt:true,title:"Join card",ok:joinDone,status:joinDone?"Done":"Print it, or save the picture to share",
     body:()=>`${joinCodes(110)}<div class="row"><button class="btn pri" onclick="joinDone=true;printCard();lastKey='';render()">Print</button><button class="btn" onclick="joinDone=true;downloadCard();lastKey='';render()">Download</button></div>`}];
}
function wizard(){
  const S_=wizSteps(), need=S_.filter(x=>!x.opt), done=S_.filter(x=>x.ok).length;
  let open=wizOpen; if(!open||!S_.find(x=>x.k===open)) open=(S_.find(x=>!x.ok)||{}).k;
  let h=`<div class="card wiz"><div class="wizhd"><div><h2 style="margin:0">Get started</h2><div class="mute">${done} of ${S_.length} done · steps marked optional can wait</div></div>${brandBar()}</div>`;
  S_.forEach((x,i)=>{ const on=x.k===open;
    h+=`<div class="wst ${x.ok?"wdone":""} ${on?"on":""}"><button class="wsh" onclick="wizOpen='${x.k}';lastKey='';render()"><span class="mk">${x.ok?"✓":i+1}</span>
      <span class="tx">${esc(x.title)}${x.opt?` <span class="mute" style="font-weight:500">(optional)</span>`:""}<small>${esc(x.status)}</small></span><span class="chev">${on?"▾":"›"}</span></button>
      ${on?`<div class="wsb">${x.body()}</div>`:""}</div>`; });
  const ready=need.every(x=>x.ok);
  h+=`<div class="row" style="justify-content:space-between;align-items:center">${ready?`<span class="ok">Ready to race ✓</span>`:`<span class="mute">${need.filter(x=>!x.ok).length} must-do step${need.filter(x=>!x.ok).length===1?"":"s"} left</span>`}
    <span class="row" style="margin:0"><button class="btn ${ready?"pri":""}" onclick="brandDo({setup_done:true},${ready?"'Ready to race'":"'You can come back from System › Event setup'"})">${ready?"Done – go to racing":"Skip for now"}</button></span></div></div>`;
  return h;
}
async function brandDo(d,ok){ try{ const j=await (await fetch("/api/brand",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(d)})).json();
  toast(j.result==="ok"?ok:j.result); if(j.result==="ok"&&st){ if("setup_done" in d){ st.setup_done=d.setup_done; wizOpen=null; } } }catch(e){ toast("No link to the timing Pi"); } lastKey=""; render(); }
function saveBrand(){ brandDo({club:$("bclub").value,event:$("bevent").value},"Saved"); }
function logoPick(inp){ const f=inp.files&&inp.files[0]; if(!f) return; const img=new Image(), url=URL.createObjectURL(f);
  img.onload=()=>{ const s=Math.min(1,400/Math.max(img.width,img.height)), c=document.createElement("canvas"); c.width=Math.max(1,Math.round(img.width*s)); c.height=Math.max(1,Math.round(img.height*s));
    c.getContext("2d").drawImage(img,0,0,c.width,c.height); URL.revokeObjectURL(url); brandDo({logo:c.toDataURL("image/png")},"Logo saved"); };
  img.onerror=()=>toast("That file isn't a picture this browser can read"); img.src=url; }

// ================= BASIC MODE: a finish-line display. No names, no times, no confirm – read the order off the screen =================
function isBasic(){ return !!(st&&st.mode==="basic"); }
let prevView=false;
function nth(n){ const s=["th","st","nd","rd"], v=n%100; return n+(s[(v-20)%10]||s[v]||s[0]); }
function liveOrder(){        // while racing: the timing tower; lanes not pressed yet at the bottom (desk only)
  const tw=tower();
  return tw.pressed.map(x=>({lane:x.lane,place:x.pos,label:"",txt:x.txt})).concat(tw.waiting.map(l=>({lane:l,place:null,label:"–",n:0})));
}
function finishOrder(r,f){   // after FINISH: place + lane, or Checking / DQ / DNF
  const odd=new Set(oddLanes(r,f).map(o=>o.lane)), calls=(f||{}).calls||{};
  const w=winT(r), ties=drawList(r);
  const o=(r.rows||[]).map(x=>{ const c=calls[String(x.lane)];
    const lab=c==="dnf"||c==="dq"?c.toUpperCase():x.status==="DQ"||x.status==="DNF"?x.status:x.place&&!odd.has(x.lane)?"":odd.has(x.lane)?"Checking":"DNF";
    return {lane:x.lane,place:lab?null:x.place,label:lab,eq:ties.includes(x.lane),n:(x.presses_us||[]).length,txt:lab?"":f1(x.t_us,w)}; });
  const rk={Checking:0,DQ:1,DNF:2};
  return o.sort((a,b)=>(a.place==null)-(b.place==null)||(a.place||0)-(b.place||0)||(rk[a.label]??3)-(rk[b.label]??3)||a.lane-b.lane);
}
function oddWhy(r,f){ return oddLanes(r,f).map(o=>`Lane ${o.lane} pressed ${pressWord(o.n)} – the others ${pressWord(r.legs)}`).join(" · "); }
function bRows(order,act,total){
  // the layout comes from the kit's lanes, not how many are showing, so 1–5 stay left and 6–10 right as the tower fills
  const n=Math.max(order.length,total||0), two=n>5;
  return `<div class="bxo ${two?"two":"one"}" style="--r:${two?Math.ceil(n/2):n}">`+order.map(o=>{
    const ck=o.label==="Checking", out=o.label==="DQ"||o.label==="DNF";
    return `<div class="bxr ${ck?"ck":""} ${out?"out":""} ${o.place===1?"lead":""}" data-lane="${o.lane}"><span class="pl">${o.place?(o.eq?"=":"")+nth(o.place):o.label==="–"?"":ck?"":esc(o.label)}</span><span class="ln">Lane ${o.lane}</span>
      <span class="bxe">${o.txt?`<span class="bxtm">${esc(o.txt)}</span>`:""}${ck?(act?`<span class="mini"><button class="btn sm" onclick="cmd('dnf ${o.lane}')">DNF</button><button class="btn sm" onclick="cmd('dq ${o.lane}')">DQ</button><button class="btn sm" onclick="cmd('ok ${o.lane}')">OK</button></span>`:`<span class="ckt">Checking</span>`):o.label==="–"?`<span class="mute">–</span>`:""}</span></div>`; }).join("")+`</div>`;
}
function bHead(n,word,cls,right){ return `<div class="bxh"><div><span class="bxn">Race ${n}</span><span class="bst ${cls}">${word}</span></div>${right||""}</div>`; }
function bPrevLine(p,phone){ if(!p) return "";
  p={race:p.race,order:p.order.filter(o=>o.place||o.n)};      // lanes with no presses (empty, or didn't finish) stay off the TV
  const t=p.order.map(o=>(o.place?(o.eq?"=":"")+nth(o.place)+" L"+o.lane:"L"+o.lane+" "+o.label)).join(" · ");
  return phone?`<div class="bxpv"><div class="mute">Previous – Race ${p.race}</div>${bRows(p.order,false).replace('bxo two','bxo one')}</div>`
    :`<div class="bxpv"><b>Previous – Race ${p.race}:</b> ${esc(t)}</div>`; }
// what's on the screen right now (desk and TV share it)
function bNow(act){
  const s=st.state;
  if(st.test) return st.learn!=null?{head:bHead(st.race+1,"Lane order","a"),body:`<p class="bxmsg">Setting the lane order – lane 1 first.</p>`}
    :{head:bHead(st.race+1,"Button test","a"),body:`<p class="bxmsg">Button test running – press every button.</p>`};
  if(s==="RACING"){ let o=liveOrder(); if(!act) o=o.filter(x=>x.place);       // TV: the tower builds up as crews press
    if(!o.length||(!act&&!o.some(x=>x.place))) return {head:bHead(st.race+1,"Racing","r"),body:`<div class="bxbig"><span class="bxc" id="clock">${clock(st.elapsed||0)}</span></div>`};
    return {head:bHead(st.race+1,"Racing","r",`<span class="bxc" id="clock">${clock(st.elapsed||0)}</span>`),body:bRows(o,act,st.lanes.length)}; }
  if(s==="ARMED") return {head:bHead(st.race+1,"Set","a"),body:`<p class="bxmsg">Waiting for GO…</p>`};
  if(s==="DONE"&&st.results&&!st.results.practice){ const r=st.results, why=oddWhy(r,st.res_flags);
    let o=finishOrder(r,st.res_flags); const tot=o.length; if(!act) o=o.filter(x=>x.place||x.n);    // no presses at all: DNF, not shown on the TV
    return {head:bHead(r.race,"Finish order","d",why?`<span class="bxwhy">${esc(why)}</span>`:""),body:bRows(o,act,tot)}; }
  return {head:bHead(st.race+1,"Ready","i"),body:`<p class="bxmsg">${act?`Press SET to start Race ${st.race+1}.`:"Waiting for the start"}</p>`};
}
function renderBasicRace(){
  if(!st||linkDown||!st.connected||st.at_prompt){ $("race").innerHTML=banner(); return; }
  warnHtml=raceWarnings(); drawWarn();
  const s=st.state, between=s==="IDLE"||s==="DONE";
  if(prevView&&(!between||!st.prev)) prevView=false;
  let h;
  if(prevView){ const p=st.prev;
    h=`<div class="bx">${bHead(p.race,"Previous race","i")}${bRows(p.order,false)}
      <div class="bxbar"><button class="btn bxprev" onclick="prevView=false;lastKey='';render()">‹ Back</button></div></div>`;
  } else { const n=bNow(true);
    h=`<div class="bx">${n.head}${n.body}${coRow(!between)}<div class="bxbar">${between&&st.prev?`<button class="btn bxprev" onclick="prevView=true;lastKey='';render()">Previous race</button>`:""}<div class="ctl bxctl">${controls()}</div></div></div>`; }
  slideRender(".bx .bxo .bxr[data-lane]","bdesk",()=>{ $("race").innerHTML=h; wireControls(); });
}
function renderBasicBoard(){
  if(!st||linkDown||!st.connected){ $("race").innerHTML=banner(); return; }
  const phone=innerWidth<700, n=bNow(false);
  slideRender(".bxtv > .bxo .bxr[data-lane]","btv",()=>{ $("race").innerHTML=`<div class="bx bxtv ${phone?"ph":""} ${st.strip&&stripHtml()?"hasstrip":""}">${brandBar()}${n.head}${n.body}${bPrevLine(st.prev,phone)}${stripHtml()}
    ${st.role==="viewer"&&!st.local?`<div class="bxoff"><a href="#" onclick="openRequest();return false">Officials</a></div>`:""}</div>`; });
}
function modeInfo(m){ return m==="basic"
  ?"Time races and see the finish order on the screen – no names, no times, nothing to set up. Crews press their lane button; the screen shows who finished in what order, and checks everyone did the same number of laps. Phones and a TV can show the same screen. Switch to Full any time in Setup."
  :"Everything: LiveHeats draw and schedule, your own program, marshalling, officials on their own phones, confirming results and entering them in LiveHeats, the Results and Team Manager screens."; }
let modeInfoOpen="";
function renderModePick(){
  const card=(m,t,sub)=>`<div class="card modepick"><button class="btn ${m==="basic"?"pri":""} mbig" onclick="setMode('${m}')">${t}<small>${sub}</small></button>
    <button class="btn sm minfo" aria-label="About ${t}" onclick="modeInfoOpen=modeInfoOpen==='${m}'?'':'${m}';lastKey='';render()">?</button>
    ${modeInfoOpen===m?`<p class="mute" style="margin:10px 2px 0">${modeInfo(m)}</p>`:""}</div>`;
  $("race").innerHTML=`<div class="wizwrap"><div class="card"><h2 style="margin:0 0 4px">How will this kit be used?</h2><p class="mute" style="margin:0">You can change this later in System › Race setup.</p></div>
    ${card("basic","Basic","Time races and see the finish order")}${card("full","Full","LiveHeats, program, marshalling, officials' phones, screens")}</div>`;
}
async function setMode(m,sure){
  if(m==="basic"&&st.mode==="full"&&!sure){ const u=(st.unconfirmed||[]).length, q=st.queue_n||0;
    if(u||q){ askYes(`${u?u+" race"+(u>1?"s":"")+" not confirmed":""}${u&&q?" and ":""}${q?q+" race"+(q>1?"s":"")+" not entered in LiveHeats":""}. They stay saved and come back when you switch to Full. Switch to Basic anyway?`,()=>setMode(m,true),"Switch to Basic"); return; } }
  const r=await post("/api/mode",{mode:m}); if(r!=="ok") return;
  st.mode=m; tabRole=""; prevView=false; toast(m==="basic"?"Basic mode":"Full mode"); lastKey=""; render();
}
function renderRace(){
  if(st&&st.role==="master"&&st.mode==null){ renderModePick(); return; }
  if(st&&st.role==="master"&&st.setup_done===false&&st.state!=="ARMED"&&st.state!=="RACING"&&!st.test){ $("race").innerHTML=`<div class="wizwrap">${wizard()}</div>`; return; }
  if(isBasic()){ renderBasicRace(); return; }
  let h=banner(), right="";
  warnHtml=st&&st.connected?raceWarnings():""; drawWarn();     // warnings sit in the strip under the Next bar
  h=`<div class="top" style="display:flex;flex-direction:column;gap:12px">${h}</div>`;
  if(st&&st.connected){
    const ht=shownHeat(), n=st.lanes.length;
    h+=`<div class="grid" style="--lc:${n<=5?n:Math.ceil(n/2)}">`;
    for(const l of st.lanes){
      let hits=(st.live[String(l)]||[]), txt="—", sub="No presses";
      if(st.state==="DONE"&&st.results){ const row=st.results.rows.find(x=>x.lane===l);
        if(row){ const eq=drawn(st.results,l)?"=":"";
          txt=row.place?ft(row.t_us):row.status==="INCOMPLETE"?"Check presses":row.status; sub=row.place?"Place "+eq+row.place+(row.status!=="TIMED"?" · "+row.status:""):"No place"; } }
      else if(hits.length){ txt=ft(hits[hits.length-1]); sub=hits.length+" press"+(hits.length>1?"es":""); }
      const cn=crewOf(ht,l), mv=ht&&(ht.swaps||[]).filter(s=>s.includes(l)).length, ck=checkOf(ht,l);
      h+=`<div class="lane ${hits.length?"hit":""} ${ck==="scratched"?"scr":""}"><div class="n">Lane ${l}</div>${cn?`<div class="crew">${esc(cn)}</div>`:""}${mv?`<div class="p">lane changed</div>`:""}
        ${ck==="scratched"?`<div class="scrt">SCRATCHED</div>`:ck==="present"?`<div class="chk">✓ checked in</div>`:""}
        <div class="p ps">${esc(sub)}</div><div class="t">${esc(txt)}</div></div>`;
    }
    h+=`</div>`;
    if(ht){ const extra=Object.keys(ht.crews||{}).map(Number).filter(l=>!st.lanes.includes(l)).sort((a,b)=>a-b);
      if(extra.length) h+=`<div class="others">${st.lanes_cmd&&(st.lanes_max||0)>=Math.max(...extra)?"Lane not in use":"Not wired yet"}: ${extra.map(l=>"Lane "+l+" "+esc(ht.crews[String(l)])).join(" · ")}${st.role==="master"&&st.lanes_cmd?` · <a href="#" onclick="lanesSheet();return false">Lanes</a>`:""}</div>`; }
    right+=`<div class="ctl">${controls()}</div>`;
    if(st.state!=="RACING") right+=nextRaceCard();
  }
  $("race").innerHTML=`<div class="cols"><div>${h}</div><div>${right}</div></div>`; wireControls();
}
function raceWarnings(){
  let h="", pre="";
  if(st.box_stuck) h+=`<div class="bad-warn">Timing box not answering – unplug its USB cable from the Pi, wait 3 seconds and plug it back in.</div>`;
  else if(st.silent) h+=`<div class="bad-warn">Timing box not responding – the app is trying to wake it. Check its USB cable. The last few seconds may not have been recorded here.</div>`;
  if(st.practice) pre+=`<div class="practice">PRACTICE MODE – races are not saved${isBasic()?"":" here or sent to the LiveHeats list"}.${st.min_leg_s<15?` Crews can press again after ${st.min_leg_s} s.`:""}</div>`;
  if(st.estop&&st.estop.stopped&&!st.estop.on&&st.state!=="RACING"&&st.official) h+=`<div class="bad-warn">Race ${st.estop.stopped} was stopped by the emergency stop – re-run this heat.</div>`;
  const ms=st.marsh;
  if(ms&&st.official&&st.state!=="RACING"){ if(!ms.late&&ms.seated<ms.target) h+=`<div class="warn">Marshalling behind – ${ms.seated} of ${ms.target} heat${ms.target>1?"s":""} ready${ms.call?` · calling Heat ${ms.call}`:""}</div>`; }
  h+=tempWarn();
  if(st.faults.length&&st.state==="RACING"&&st.faults_racing)
    h+=`<div class="bad-warn">Cable fault during race: ${esc(laneSock(st.faults.join(", ")))}. That lane may have a false press – check its presses after the race.</div>`;
  else if(st.faults.length&&st.state!=="RACING")
    h+=`<div class="warn">Check wiring: ${esc(laneSock(st.faults.join(", ")))} (open circuit or button held)${st.role==="master"&&st.lanes_cmd&&st.faults.some(f=>/^Lane/.test(f))?` · not using ${st.faults.filter(f=>/^Lane/.test(f)).length>1?"those lanes":"that lane"} today? <a href="#" onclick="lanesSheet();return false">Set the lanes in use</a>`:""}</div>`;
  if(st.state==="DONE"&&st.results&&!st.results.practice&&(st.official||st.role==="starter")&&!isBasic()){
    const onBox=rCanAct()&&!st.confirmed; h+=oddHtml(st.results,st.res_flags,onBox,rCanAct()); }
  const ht=shownHeat();
  if(ht&&(st.state==="RACING"||st.state==="DONE")){
    const empty=st.lanes.filter(l=>!crewOf(ht,l)&&(st.live[String(l)]||[]).length);
    const scr=st.lanes.filter(l=>checkOf(ht,l)==="scratched"&&(st.live[String(l)]||[]).length);
    if(scr.length) h+=`<div class="bad-warn">Press in ${scr.map(l=>"lane "+l).join(", ")} – that crew was scratched by the marshals. Judges to check.</div>`;
    if(empty.length) h+=`<div class="warn">Press in ${empty.map(l=>"lane "+l).join(", ")} – no crew is drawn in ${empty.length>1?"those lanes":"that lane"}. Wrong-lane press? Judges to check.</div>`;
  }
  const pg=isBasic()?{}:(st.program||{});
  if(pg.mode==="on"&&st.heat&&st.state!=="RACING"&&!(st.state==="DONE"&&st.results&&st.results.heat&&st.results.heat.heat_id===st.heat.heat_id)){
    const sd=(st.sent||{})[st.heat.heat_id];
    if(!sd) h+=`<div class="bad-warn">Patients for this heat have not been marked as sent by the Marshal. Check before SET.</div>`;
    else if(sd.missing&&sd.missing.length&&Object.keys((st.checkin||{})[st.heat.heat_id]||{}).length) h+=`<div class="warn">Patients sent, but lane ${sd.missing.join(", ")} ${sd.missing.length>1?"were":"was"} not checked in by the Marshal. Check before SET.</div>`;
  }
  if(pg.warn&&st.state!=="RACING")
    h+=`<div class="warn">Only ${pg.left} heat${pg.left===1?"":"s"} left in the program after this one. ${st.official?`<a href="#" onclick="goTab('program');return false">Add more on the Program tab</a>, or turn the program off.`:"Tell the Admin."}</div>`;
  else if(pg.mode==null&&st.official&&st.state!=="RACING"&&!isBasic())
    h+=`<div class="warn">How are heats being run today? <a href="#" onclick="goTab('program');return false">Set up the program</a> (or choose No program).</div>`;
  if(pg.lh_changed&&st.official&&st.state!=="RACING")
    h+=`<div class="warn">The LiveHeats schedule has changed. <a href="#" onclick="goTab('program');return false">Review it on the Program tab</a>.</div>`;
  if(st.state!=="RACING") pre+=lanesAskHtml();      // a question – never folded away
  if(st.test) h+=st.learn!=null?`<div class="warn">Setting the lane order – SET and GO are off until it's done.</div>`:`<div class="warn">Button test running – see the System tab. SET and GO are off until the test ends.</div>`;
  else if(st.has_test&&st.state!=="RACING"&&(!st.last_test||st.last_test.date!==st.today))
    h+=`<div class="warn">Button test not done today. <a href="#" onclick="goTab('system');return false">Do it on the System tab</a>.</div>`;
  else if(st.last_test&&st.last_test.date===st.today&&(st.last_test.missing.length||(st.last_test.clash||[]).length)&&st.state!=="RACING")
    h+=`<div class="warn">Today's button test found ${testProblems()}. <a href="#" onclick="goTab('system');return false">See System</a>.</div>`;
  // serious (red) messages always show; of the reminders, one shows and the rest fold away
  const box=document.createElement("div"); box.innerHTML=h;
  const all=Array.from(box.children), red=all.filter(x=>x.classList.contains("bad-warn")), amb=all.filter(x=>!x.classList.contains("bad-warn"));
  const show=red.concat(red.length?[]:amb.slice(0,1)), fold=amb.slice(red.length?0:1);
  let out=pre+show.map(x=>x.outerHTML).join("");
  if(fold.length) out+=(warnOpen?fold.map(x=>x.outerHTML).join(""):"")+`<button class="btn sm morew" onclick="warnOpen=!warnOpen;lastKey='';render()">${warnOpen?"Hide":"+ "+fold.length+" more"}</button>`;
  return out;
}
let warnOpen=false;

// ---------- help: a few lines on what each screen is for ----------
const HELP={
  race:["This is where races are started and finished.","SET arms the race, GO starts the clock, FINISH (asks twice) ends it. The beach buttons do the same.",
    "The starter's SET and GO buttons work too. After a crew presses, their button is ignored for a few seconds so a double press isn't counted as another leg.",
    "The lane cards show each crew's presses as they come in.","Red messages must be checked before SET. Amber ones are reminders."],
  results:["Shows the race that just finished.","Tap Edit on a crew to accept, place, DQ or DNF them.","When the judges agree, press Confirm results. That locks the result.",
    "Every race goes Raced → Confirmed → Entered (in LiveHeats)."],
  program:["The running order for the day. Races follow this order by themselves.","Tap a heat to move it, run it next, add crew names or remove it.",
    "Add heats and Add break are the everyday buttons. More has next round, times, templates and the rest."],
  history:["Top card: races still to be typed into LiveHeats, one at a time. Press Entered when done.","Below: every race saved today. Tap one to see its full result."],
  marshal:["Pick a heat along the top.","Tap a crew when its patients arrive. Tap again to undo. Scratch is the button on the right.",
    "Press Patients sent when that heat's patients go out on the water."],
  system:["Ready to race: the start-of-day checks in a fixed order (button test, lane order, practice, power…). Anything orange has its fix button.",
    "Below are folders, one topic each: Event setup, Race setup, Timing box and buttons, Wi-Fi, Power, Updates and the rest.",
    "Search at the top finds any setting or fix."]};
// ---------- Troubleshooting: every known problem and its fix (page #fix, the ? sheet, and printed with the guides) ----------
// each item: [title, what you see (or ""), [steps], quick?]  quick = also listed in the ? sheet
const TROUBLE=[
 ["Phones and tablets",[
  ["No internet at the beach (LiveHeats, updates)","The timing works without internet – only LiveHeats and updates need it.",[
    "With a USB Wi-Fi adapter in the Pi: System › Kit owner › Wi-Fi › Internet › Choose, then join the club's Wi-Fi. The timing hotspot stays on.",
    "Says 'needs a sign-in page'? That Wi-Fi wants you to accept terms in a browser – pick a different Wi-Fi, or sign in on the Pi's own screen.",
    "Says 'check the password'? Join again and tick Show password to check it.",
    "No USB Wi-Fi adapter? Switch the Pi to another Wi-Fi under System › Kit owner › Wi-Fi – but phones lose the app until it's back on the hotspot."]],
  ["Forgot the timing desk PIN","Nobody can get in as the timing desk, and the Pi is in its sealed box.",[
    "The kit owner's PIN also works as the timing desk PIN: Officials › Use the timing desk PIN.",
    "No owner nearby? At the timing box, between races: hold FINISH and GO down together for 15 seconds until it beeps 3 times.",
    "That clears the PIN and logs timing desk phones out. Open the app on your phone: it asks you to set a new PIN.",
    "Too many wrong tries? Wait 10 minutes, or use one of the two ways above."]],
  ["A phone can't open the app","\"This site can't be reached\", ERR_TOO_MANY_RETRIES, or the page just spins.",[
    "The phone must be on the timing Wi-Fi – not mobile data. If unsure, turn mobile data off for a moment.",
    "Scan the join card: code 1 joins the Wi-Fi, then code 2 opens the app.",
    "Opened inside Messenger, Facebook or the Google app (an X at the top, no address bar)? Open it in Chrome, Samsung Internet or Safari instead.",
    "Android + Chrome: phone Settings › Apps › Chrome › Permissions › Nearby devices (or Local network) › Allow. Close Chrome fully and open it again. Do the same for the Google app if you scan with Google Lens.",
    "Still not in Chrome? Chrome › Settings › Privacy and security › turn off Always use secure connections. Or use Samsung Internet.",
    "Check the address on the join card matches the one under System. If the Pi's address has changed, print a new join card."],true],
  ["Raspberry Pi: the IRB Timing Wi-Fi isn't there","Phones can't see the timing hotspot, or it was switched to home Wi-Fi.",[
    "Give the Pi a minute after switching on – the hotspot starts by itself.",
    "Still missing? Switch the Pi's power off at the wall, wait 10 seconds, switch it on. It always starts on the timing hotspot.",
    "Then join IRB Timing on the phone and open {HS}.",
    "To switch Wi-Fi or power the Pi off without opening the case: System › Kit owner › Wi-Fi, or Power (timing desk only)."]],
  ["\"No link to the timing Pi\"","A red banner on a phone or tablet.",[
    "The device has dropped off the timing Wi-Fi, gone out of range, or its screen slept.",
    "Move closer to the Wi-Fi router, check Wi-Fi is on, then reload the page.",
    "Timing carries on and nothing is lost – the Pi keeps everything."]],
  ["An official is waiting for access","Their phone shows a 3-digit code.",[
    "At the timing desk: System – their name and code are at the top.",
    "Check the code matches their phone, then tap their job (Starter, Marshal or Admin).",
    "Declined or timed out? They tap Officials and ask again. Access ends when the event is closed."]],
  ["A screen keeps going to sleep","",[
    "Set the screen timeout to Never (or the longest) in that device's settings.",
    "Keep the app page open in front – it asks the device to stay awake while it's showing."],true]]],
 ["Timing box and buttons",[
  ["Every screen says STOP but nobody pressed the emergency stop","The emergency stop is required – the box stops if its circuit is open.",[
    "Check the red button is twisted out (released).",
    "Check its two wires: GP28 (pin 34) and GND (pin 38) on the Pico, on the button's normally-closed contact (usually marked 1-2).",
    "A cut or loose wire looks the same as a press – that's on purpose, so a damaged cable can't leave racing unprotected.",
    "Once the circuit is closed again, STOP clears by itself within a second."],1],
  ["Timing box not connected","\"Timing box not connected\" at the top of the Race tab.",[
    "Check the USB cable at both ends.",
    "Unplug the USB cable, wait 5 seconds, plug it back in. The app finds the box by itself.",
    "Try another USB port on the Pi. Still not? System › Kit owner › Power › Restart."],true],
  ["Two buttons \"went off together\"","A red fault in the button test, e.g. Lane 1 and Lane 2 under 1 ms apart.",[
    "Each button needs its own ground wire straight to the ground block. A ground that runs through another button makes both go off together.",
    "Check the two signal wires aren't touching – at the Pico, Lane 1 (pin 4) and Lane 2 (pin 5) sit side by side: look for a solder bridge or a stray strand.",
    "Fix it, then end the test and start a new one."]],
  ["A button press didn't show","",[
    "Run the button test (System) and press that button – its box should tick.",
    "Check its cable is in the right socket.",
    "Lane, SET and GO buttons are wired COM and NC (normally closed) – nothing on the NO terminal.",
    "During a race, a press within 15 seconds of the same crew's last press is ignored on purpose.",
    "Timing box messages say \"Ignored electrical spikes\"? Those weren't presses – there's noise on that cable. Twisted-pair cable helps."],true],
  ["A press shows on the wrong lane","Lane 3's crew pressed, but the screen shows lane 5.",[
    "The poles are out in a different order to the sockets on the box. System › Race setup › Lane order › Set, then press each pole's button in beach order – lane 1 first.",
    "Each light then flashes its lane number (lane 1 once, lane 2 twice…) – check every pole.",
    "Back to the box's own order: Lane order › As wired."],true],
  ["Wiring fault on a lane, SET or GO","\"Check wiring: Lane 2\" or a lane open during a race.",[
    "At rest every lane, SET and GO button is closed. A fault means the cable is unplugged or broken, or the button is wired to NO instead of NC.",
    "Plug it in or fix the wire – the warning clears by itself.",
    "If it happened during a race, check that crew's presses on the Results tab."]],
  ["FINISH acts up","The race finishes by itself, or FINISH shows as pressed.",[
    "FINISH is a normally-open button straight to ground – nothing else on that terminal (GP6, Pico pin 9).",
    "The FINISH button must be held for 1 second. FINISH on the screen asks you to confirm."]],
  ["Battery: Charge soon / Charge now","",[
    "Charge soon: charge at the next break.",
    "Charge now or Swap the battery now: swap or charge before the next race."]]]],
 ["Racing",[
  ["The wrong heat is on the start","",[
    "With a program on, the program sets the order – nobody picks heats by hand.",
    "The timing desk or Admin changes it on the Program tab: tap the heat you want, then Run it next."],true],
  ["Started by mistake","",[
    "Press GO again within 5 seconds: that's a recall – the race is cancelled and not counted.",
    "SET without GO cancels itself after 60 seconds."]],
  ["SET or GO does nothing","",[
    "A button test is running – end it on the System tab.",
    "The last race hasn't been finished – hold FINISH first.",
    "SET ran out after 60 seconds – press SET again."]],
  ["A time or place is wrong","",[
    "Results tab › open the race › tap the crew: accept a press, move a place, DQ or DNF.",
    "Edit also shows each finish on the Pi's clock, to match against video.",
    "Undo ALL changes (whole race) puts it back exactly as the timing box recorded it."]]]],
 ["The Pi and the app",[
  ["The app isn't running","The page won't load on any phone or the Pi's screen.",[
    "Switch the Pi off at the wall, wait 10 seconds and switch it back on. The app starts by itself in about a minute.",
    "Results and settings are saved on the Pi – it carries on where it left off."]],
  ["The app seems frozen, or an update says \"Already updating\"","",[
    "Wait a minute – the app restarts itself if it stops answering.",
    "Still stuck? System › Kit owner › Power › Restart, or switch the Pi off at the wall, wait 10 seconds and switch it on. Nothing is lost."]],
  ["Can't reach the kit from home","Remote access is on, but the address won't open.",[
    "The kit needs internet – check System › Kit owner › Wi-Fi.",
    "Your phone or laptop needs the Tailscale app switched on, signed in to the same account.",
    "Use the address under Owner and hire › Remote access, e.g. http://irb-kit-1:8080.",
    "Still nothing? connect.raspberrypi.com › your kit › Remote shell, and run:  sudo systemctl restart irb-timing"]],
  ["Updates won't install","\"Couldn't check for updates\" or \"Locked by the owner\".",[
    "The Pi needs internet just while updating – System › Kit owner › Wi-Fi.",
    "Locked by the owner: only the kit owner installs updates.",
    "\"The updates key was refused\": the owner adds a new key under System › Kit owner › Updates.",
    "After an update, Go back (System › Kit owner › Updates) puts the previous version back."]],
  ["LiveHeats won't load","",[
    "The Pi needs internet just while loading – System › Kit owner › Wi-Fi.",
    "Copy the event link from the browser's address bar on liveheats.com.",
    "The last draw loaded stays usable without internet."],true],
  ["Backup failed","",[
    "The USB stick needs a folder called IRB_backup at the top level.",
    "Plug it in, then System › Kit owner › Results and backup › Back up now."]],
  ["Still stuck","",[
    "Tap ? › Send a problem report – it goes to the kit owner. Or System › Kit owner › Email and reports › Problem report › Download.",
    "Send the file to whoever you hired the kit from – it has no passwords in it."],true]]]];
const FIXES=TROUBLE.flatMap(s=>s[1]).filter(x=>x[3]).map(x=>[x[0],x[2].join(" ")]);
// the hotspot's real address (it can be changed on the Pi) for help texts
function hsUrl(){ return "http://"+((st&&st.hs_ip)||"10.42.0.1")+":"+(location.port||80); }
function hsFix(t){ return String(t).replace(/\{HS\}/g,hsUrl()); }
let fixQ="";
function troubleHtml(q,print){ q=(q||"").trim().toLowerCase(); let h="", n=0;
  for(const [sec,items] of TROUBLE){
    const its=items.filter(x=>!q||(x[0]+" "+x[1]+" "+x[2].join(" ")).toLowerCase().includes(q)); if(!its.length) continue; n+=its.length;
    h+=`<h2 class="fxsec">${esc(sec)}</h2>`+its.map(([title,see,steps])=>`<details class="fxi" ${q||print?"open":""}><summary>${esc(title)}</summary>
      ${see?`<p class="fxsee">You see: ${esc(see)}</p>`:""}<ol>${steps.map(s=>`<li>${esc(hsFix(s))}</li>`).join("")}</ol></details>`).join(""); }
  return n?h:`<p class="mute">Nothing matches "${esc(q)}". Try another word, or see Still stuck.</p>`; }
function renderFix(){
  $("race").innerHTML=`<div class="fixp">${brandBar()}<div class="row" style="margin:0 0 6px;align-items:center;justify-content:space-between"><h1 style="margin:0">Troubleshooting</h1>
    <span class="row" style="margin:0"><button class="btn" onclick="printTrouble()">Print</button><button class="btn" onclick="history.length>1?history.back():(location.hash='')">‹ Back</button></span></div>
    <input type="search" id="fixq" value="${esc(fixQ)}" placeholder="Search, e.g. phone, button, battery" oninput="fixQ=this.value;$('fixl').innerHTML=troubleHtml(fixQ)">
    <div id="fixl">${troubleHtml(fixQ)}</div></div>`; }
function troublePages(top){ return `<div class="guide">${top||""}<h1>Troubleshooting</h1><p class="gsub">Find the problem, then work through the steps in order.</p>${troubleHtml("",true)}</div>`; }
function printTrouble(){ let p=$("printcard"); if(!p){ p=document.createElement("div"); p.id="printcard"; document.body.appendChild(p); }
  const b=(st&&st.brand)||{}; p.innerHTML=troublePages(`<div class="gtop">${b.logo?`<img src="/logo?v=${b.logo}" alt="">`:""}<span>${esc(b.club||"IRB Racing")}${b.event?" · "+esc(b.event):""}</span></div>`);
  try{ window.print(); }catch(e){ toast("Printing isn't available here"); } }
function helpFixes(q){ q=(q||"").trim().toLowerCase(); const w=q.split(/\s+/).filter(Boolean);
  const L=FIXES.filter(([a,b])=>w.every(x=>(a+" "+b).toLowerCase().includes(x)));
  return L.length?L.map(([a,b])=>`<details class="fix"><summary>${esc(a)}</summary><p>${esc(hsFix(b))}</p></details>`).join(""):`<p class="mute">Nothing found – try one word, like wifi, battery or button.</p>`; }
function openHelp(){
  const names={race:"Race",results:"Confirm",program:"Program",history:"Results",marshal:"Marshal",system:"System"};
  $("sheetin").innerHTML=`<h2>Something not working?</h2>
    <input type="search" id="hlpq" placeholder="Search, e.g. phone won't connect" oninput="$('hlpl').innerHTML=helpFixes(this.value)" autocomplete="off">
    <div id="hlpl">${helpFixes("")}</div>
    <details class="fix about"><summary>About the ${esc(names[tab]||"")} screen</summary><ul class="helpl">${(HELP[tab]||[]).map(x=>`<li>${esc(x)}</li>`).join("")}</ul>
      <p class="mute">The <b>Next</b> bar at the top always shows the next thing to do.</p></details>
    <div class="card" style="margin-top:12px"><b>Still stuck?</b><p class="mute" style="margin:4px 0 8px">Send a problem report to the kit owner, with the kit's logs.</p>
      <button class="btn pri" onclick="reportSheet(${st&&!st.official?"true":"false"})">${st&&!st.official?"Report a kit problem":"Send a problem report"}</button></div>
    <div class="row"><button class="btn" onclick="closeSheet()">Close</button><button class="btn" onclick="closeSheet();location.hash='#fix'">All troubleshooting ›</button></div>`;
  $("sheet").classList.add("on");
}
// ---------- one status for every race: Raced → Confirmed → Entered ----------
function raceStatus(conf,ent){ return `<span class="rst"><i class="on">Raced ✓</i><i class="${conf?"on":""}">Confirmed${conf?" ✓":""}</i><i class="${ent?"on":""}">Entered${ent?" ✓":""}</i></span>`; }
// ---------- start-of-day checks (Master) ----------
// Ready to race: always the same rows in the same order (people find things by where they are). Fine rows stay one line;
// anything needing attention turns orange with its fix button. Every row also lives in its own folder.
function powerProblems(){ const P=[], b=st.batt, p=st.pi_temp, bx=st.box, d=st.storage, w=st.pwr;
  if(w&&w.d10) P.push("power dipped "+w.d10+"× in 10 min");
  if(b!=null){ const x=battWord(b); if(x[1]!=="good") P.push("battery "+b.toFixed(1)+" V – "+x[0].toLowerCase()); }
  if(p){ const x=tempWord(p); if(x&&x[1]!=="good") P.push("Pi "+p.temp.toFixed(0)+" °C"); if(p.volt!=null&&voltWord(p)[1]==="bad") P.push("Pi supply "+p.volt.toFixed(2)+" V"); }
  if(bx&&bx.temp!=null&&boxWord(bx.temp)[1]!=="good") P.push("box "+bx.temp.toFixed(0)+" °C");
  if(d&&diskWord(d)[1]!=="good") P.push("storage "+d.free_gb.toFixed(1)+" GB free");
  if(st.now_ms&&clockBad()) P.push("clock is wrong");
  return P; }
function powerOkLine(){ const b=st.batt, p=st.pi_temp, w=st.pwr, x=[];
  if(b!=null) x.push("battery "+b.toFixed(1)+" V"); if(p) x.push("Pi "+Math.round(p.temp)+" °C"); if(w) x.push(w.today?w.today+" dips today":"no dips");
  return x.length?x.join(" · "):"No readings"; }
function dayChecks(){
  const pg=st.program||{}, lt=st.last_test, c=[];
  c.push({ok:st.connected&&!st.faults.length&&!st.silent,label:"Timing box",hint:!st.connected?"Not connected – plug the timing box's USB cable into the Pi":st.box_stuck?"Not answering – unplug its USB cable, wait 3 seconds, plug it back in":st.silent?"Not answering – trying to wake it…":st.faults.length?"Check wiring: "+laneSock(st.faults.join(", ")):"Connected · wiring OK",home:"Timing box and buttons"});
  { const e=st.estop||{};
    c.push({ok:!!(st.connected&&e.req&&!e.on),label:"Emergency stop",hint:!st.connected?"Waiting for the timing box":!e.req?"Update the timing box program to v3.12 – the emergency stop is required to race"
      :e.on?"STOP – pressed or not connected. Twist to release, or check GP28 (pin 34) to GND":"Connected and released",btn:st.connected&&!e.req?"Updates":"",act:"sysGo('upd')",home:"Timing box and buttons"}); }
  if(st.has_test){ const today=lt&&lt.date===st.today, bad=today&&(lt.missing.length||(lt.clash||[]).length);
    const can=st.connected&&(st.state==="IDLE"||st.state==="DONE")&&!st.test;
    c.push({ok:today&&!bad,label:"Button test",hint:st.learn!=null?"Setting the lane order now":st.test?"Running now – press every button, then end the test":!today?"Not done today – the only way to find a broken FINISH cable"
      :bad?"Found "+lt.missing.map(x=>x+" – no press").concat((lt.clash||[]).map(x=>x+" – went off together")).join(" · ")+". Fix and test again":"Done at "+lt.at+" · all buttons working",
      btn:can?(today?"Test again":"Start"):"",act:"cmd('test on')",always:true,home:"Timing box and buttons"});
    if(st.order_cmd&&st.connected) c.push({opt:true,ok:true,label:"Lane order",hint:st.learn!=null?"Setting now – press each pole's button, lane 1 first"
      :orderOn()?"Set on the beach – "+orderWords():"As wired – socket 1 is lane 1. Set it to put the poles out in any order",btn:st.learn!=null?"":"Set",act:"orderStart()",always:true,home:"Race setup"});
    const la=lanesAsk();
    if(la&&!st.test) c.push({ok:false,label:"Lanes for today",hint:la.top<la.n?`Only lanes 1–${la.top} responded in the button test`:`Lanes up to ${la.top} were pressed in the button test`,btn:`Use ${la.top} lanes`,act:`setLanes(${la.top})`,home:"Race setup"}); }
  if(!isBasic()) c.push({ok:pg.mode!=null,label:"Heats for today",hint:pg.mode==="on"?"Program on":pg.mode==="off"?"No program – heats chosen by hand":"Choose the program, or No program",btn:"Program",act:"goTab('program')",always:true,home:"Event setup"});
  c.push({ok:!st.practice,label:"Practice",hint:st.practice?"On – races aren't saved":"Off – results saved",btn:st.state==="ARMED"||st.state==="RACING"?"":st.practice?"Turn off":"Turn on",act:`post('/api/practice',{on:${!st.practice}})`,always:true,home:"Race setup"});
  c.push({opt:true,ok:!!(st.join&&st.join.ssid),label:"Join card",hint:st.join&&st.join.ssid?"Ready · Wi-Fi "+st.join.ssid:"Add the Wi-Fi name and password",btn:st.join&&st.join.ssid?"QR":"Add",act:st.join&&st.join.ssid?"joinSheet()":"sysGo('net')",always:true,home:"Screens and QR codes"});
  { const pp=powerProblems(); c.push({ok:!pp.length,label:"Power",hint:pp.length?pp.join(" · "):powerOkLine(),btn:"Open",act:"sysGo('power')",home:"Power"}); }
  c.push({opt:true,ok:!!(st.backup&&st.backup.ok),label:"Backup stick",hint:st.backup?(st.backup.ok?"Copied to "+st.backup.where:st.backup.msg):"Not checked yet",btn:st.backup&&st.backup.ok?"":"Check",act:"post('/api/backup',{}).then(()=>{lastKey='';render()})",home:"Results and backup"});
  return c;
}
function dayReady(){ return dayChecks().filter(x=>!x.opt).every(x=>x.ok); }
function racedToday(){ return !!(st.results||Object.keys(st.raced||{}).length); }
// ---------- the one next thing to do ----------
function nextStep(){
  if(!st||linkDown) return null;
  const role=st.role, pg=st.program||{}, s=st.state;
  if(role==="viewer"||location.hash==="#board"||location.hash==="#team"||location.hash==="#marshalling"||location.hash==="#fix") return null;
  if(role==="marshal"){
    if(!mUp||!mUp.heats.length) return {text:"No heats to marshal yet",calm:true};
    const sentOf=id=>(mUp.sent||{})[id], hs=mUp.heats;     // includes the heat on the start
    const late=hs.slice(0,3).find(x=>!sentOf(x.heat_id)), nx=late||hs.find(x=>!sentOf(x.heat_id));
    if(!nx) return {text:"All patients are sent for the heats coming up",calm:true};
    const ck=mUp.checkin[nx.heat_id]||{}, left=mLanes(nx).filter(([l])=>!ck[l]).length;
    return {text:late?`Send patients: Heat ${nx.no} · ${nx.div}`:left?`Check in patients: Heat ${nx.no} · ${left} to come`:`All here – send Heat ${nx.no} when it's time`,tab:"marshal",btn:"Heat "+nx.no,act:`mSel='${nx.heat_id}';mPicked=true`,same:mSel===nx.heat_id};
  }
  if(!st.connected) return {text:"Timing box not connected – plug its USB cable into the Pi",tab:"system",btn:"System"};
  if(role==="master"&&st.setup_done===false&&s!=="ARMED"&&s!=="RACING"&&!st.test){ const w=wizSteps(); return {text:`Get started – ${w.filter(x=>x.ok).length} of ${w.length} steps done`,tab:"race",btn:"Get started"}; }
  if(role==="master"&&st.access&&st.access.requests.length) return {text:`${st.access.requests[0].name} is waiting for access${st.access.requests.length>1?" (+"+(st.access.requests.length-1)+" more)":""}`,tab:"system",btn:"Approve",act:"sysView='today'"};
  if(s==="RACING") return st.can_start?{text:"Racing – press FINISH when every crew is in",tab:"race",btn:"Race",dup:true}:{text:"Race in progress",calm:true};
  if(s==="ARMED") return st.can_start?{text:"Armed – press GO to start",tab:"race",btn:"Race",dup:true}:{text:"Race about to start",calm:true};
  if(st.test&&st.learn!=null) return (role==="master"||role==="starter")?{text:"Setting the lane order – press each pole's button, lane 1 first",tab:"system",btn:"Open",act:"testMin=false;fsKey=''"}:null;
  if(st.test) return (role==="master"||role==="starter")?{text:"Button test running – press every button, then end the test",tab:"system",btn:"Test",act:"sysView='today'"}:null;
  if(role==="master"&&st.mode==null) return null;
  if(isBasic()){ if(role==="master"&&!racedToday()&&!dayReady()){ const n=dayChecks().filter(x=>!x.opt&&!x.ok).length; return {text:`Ready to race – ${n} to fix`,tab:"system",btn:"Open",act:"sysView='today'"}; }
    if(st.faults.length) return {text:"Fix wiring before SET: "+laneSock(st.faults.join(", ")),tab:"system",btn:"System"};
    return null; }
  if(st.official&&s==="DONE"&&st.results&&!st.confirmed&&!st.results.practice) return tab==="history"&&rView===st.results.race
    ?{text:`Race ${st.results.race} finished – check it, then Confirm results`}
    :{text:`Race ${st.results.race} finished – check the result, then Confirm results`,tab:"results",btn:"Check",same:false};
  if((role==="master"||role==="admin")&&(st.unconfirmed||[]).length&&s!=="ARMED"&&s!=="RACING"){ const u=st.unconfirmed;
    return tab==="history"&&rView===u[0]?{text:`Race ${u[0]} not confirmed yet${u.length>1?` (+${u.length-1} more)`:""}`}
      :{text:`Race ${u[0]} results not confirmed${u.length>1?` (+${u.length-1} more)`:""} – check and confirm`,tab:"history",btn:tab==="history"?"Show":"Catch up",act:`rView=${u[0]}`,same:false}; }
  if(role==="master"&&!racedToday()&&!dayReady()){ const n=dayChecks().filter(x=>!x.opt&&!x.ok).length; return {text:`Ready to race – ${n} to fix`,tab:"system",btn:"Open",act:"sysView='today'"}; }
  if(st.official&&pg.mode==null) return {text:"Choose how heats are run today",tab:"program",btn:"Program"};
  if(role==="admin"){
    if((st.queue_n||0)>0) return {text:`${st.queue_n} race${st.queue_n===1?"":"s"} to enter in LiveHeats`,tab:"history",btn:"Enter"};
    if(pg.warn) return {text:`Only ${pg.left} heat${pg.left===1?"":"s"} left in the program – add more`,tab:"program",btn:"Program"};
    return {text:"All up to date – waiting for the next race",calm:true};
  }
  if(role==="starter"&&st.has_test&&(!st.last_test||st.last_test.date!==st.today)) return {text:"Do the button test before the first race",tab:"system",btn:"Test"};
  if(st.faults.length) return {text:"Fix wiring before SET: "+laneSock(st.faults.join(", ")),tab:"system",btn:"System"};
  if(pg.mode==="on"&&!st.heat) return {text:"The program is finished"+(st.official?" – add more heats":" – tell the Admin"),tab:st.official?"program":"race",btn:st.official?"Program":"Race"};
  // small carnival with no Marshal approved: the Master does the marshalling too
  if(role==="master"&&pg.mode==="on"&&st.heat&&!(st.sent||{})[st.heat.heat_id]&&!((st.access||{}).officials||[]).some(o=>o.role==="marshal"))
    return {text:`Patients not marked as sent for Heat ${st.heat.no} – no Marshal is logged in`,tab:"marshal",btn:"Marshal",act:`mSel='${st.heat.heat_id}'`};
  const q=role==="master"&&(st.queue_n||0)>0?` · ${st.queue_n} to enter in LiveHeats`:"";
  return {text:`Ready – press SET${st.heat&&!isBasic()?" for "+heatLabel(st.heat):""}${q}`,tab:"race",btn:"Race",dup:!q};
}
let nextKey="";
let warnHtml="";
function drawWarn(){ const w=$("racewarn"); if(!w) return; const on=tab==="race"&&!!warnHtml&&!!st&&!(st.role==="master"&&st.setup_done===false&&st.state!=="ARMED"&&st.state!=="RACING"&&!st.test);
  if(!on){ if(!w.hidden){ w.hidden=true; w.innerHTML=""; } return; } if(w.innerHTML!==warnHtml) w.innerHTML=warnHtml; w.hidden=false; }
function drawNext(){
  drawWarn();
  const b=$("nextbar"), n=nextStep(); if(!b) return;
  const k=JSON.stringify([n,tab]); if(k===nextKey) return; nextKey=k;
  if(!n||(n.dup&&tab==="race")){ b.hidden=true; return; }      // the race screen already says it
  const here=!n.tab||(n.tab===tab&&n.same!==false);
  b.hidden=false; b.className=n.calm?"calm":"";
  b.innerHTML=`<span class="nx">${n.calm?"OK":"NEXT"}</span><span class="nt">${esc(n.text)}</span>${here?"":`<button class="btn sm pri" id="nxgo">${esc(n.btn||"Go")} ›</button>`}`;
  const g=$("nxgo"); if(g) g.onclick=()=>{ if(n.act) (new Function(n.act))(); goTab(n.tab); lastKey=""; render(); };
}
function goTab(n){ if(n==="results"){ rView=(st&&st.results&&st.state==="DONE")?st.results.race:rView; histAt=0; n="history"; } const b=document.querySelector('.tab[data-t="'+n+'"]'); if(b) b.click(); }
const ROLE_NAME={master:"Timing desk",admin:"Admin",starter:"Starter",marshal:"Marshal",viewer:"Viewer"};
function setWarnings(){
  const w=[];
  const ph=st.program&&st.program.mode==="on";
  if(isBasic()){ if(st.state==="DONE"&&st.results){ const odd=oddLanes(st.results,st.res_flags); if(odd.length) w.push(`Lane ${odd.map(o=>o.lane).join(", ")} still Checking – the laps don't match. Answer DNF, DQ or OK first.`); } return w; }
  if(st.state==="DONE"&&st.results&&!st.confirmed) w.push(`Race ${st.results.race} results aren't confirmed yet.`);
  if(st.state==="DONE"&&st.results){ const odd=oddLanes(st.results,st.res_flags); if(odd.length) w.push(`Lane ${odd.map(o=>o.lane).join(", ")}: presses don't match the other crews – answer DNF, DQ or It's fine first.`); }
  if((st.draw||ph)&&!st.heat) w.push("No heat chosen – lanes will show without crew names.");
  if(st.heat&&!isBasic()&&st.raced[st.heat.heat_id]!=null) w.push(`${heatLabel(st.heat)} was already raced (race ${st.raced[st.heat.heat_id]}).`);
  return w;
}
let setAsk=0;
// changeovers switch (Teams / Taplin): the timing desk and the Starter, between races only
function coRow(racing){ if(!st.co_cmd&&!st.co) return "";
  if(racing) return st.co?`<div class="copill">Changeovers on</div>`:"";
  const name=st.heat?(st.heat.div||"")+" "+(st.heat.event||""):"";
  const nudge=!st.co&&!isBasic()&&/team|relay|taplin/i.test(name)?`<div class="conudge"><span>Teams or relay race – turn changeovers on?</span><button class="btn sm amber" onclick="setCo(true)">Turn on</button></div>`:"";
  return nudge+`<div class="cosw ${st.co?"on":""}"><span><b>Changeovers</b><small>${st.co?"On – light 1 s on, 2 s off, then on until the next driver presses":"Off – one press per arrival"}</small></span>
    <button class="btn sm ${st.co?"amber":""}" onclick="setCo(${!st.co})">${st.co?"Turn off":"Turn on"}</button></div>`; }
async function setCo(on){ const r=await post("/api/co",{on:on}); if(r!=="ok"){ toast(r); return; } toast(on?"Changeovers on":"Changeovers off"); await poll(); }
function controls(){
  const s=st.state, app=st.app_start;
  let h="";
  if(!st.can_start) return st.role==="admin"?`<div class="viewonly"><div><b>Admin</b><div class="mute">SET, GO and FINISH are on the Starter's screen.</div></div></div>`
    :`<div class="viewonly"><div><b>View only</b><div class="mute">Officials: ask the timing desk for access.</div></div>
    <button class="btn pri" onclick="openRequest()">Officials</button></div>`;
  if(st.test) return "";
  if(st.at_prompt||(!app&&s!=="RACING"&&s!=="ARMED")){
    return h;
  }
  if(s==="IDLE"||s==="DONE"){
    if(st.faults.length) return h+`<div class="start"><button class="btn amber" disabled>SET – fix wiring first</button></div>`;
    const what=st.heat&&!isBasic()?heatLabel(st.heat):"Race "+(st.race+1);     // Basic has no program: just the race number
    const w=setWarnings();
    if(setAsk&&Date.now()-setAsk<15000&&w.length)
      return h+`<div class="card confirm"><h2>Check before SET</h2>${w.map(x=>`<p style="margin:6px 0">• ${esc(x)}</p>`).join("")}
        <div class="row"><button class="btn amber" id="bsetok">SET anyway</button><button class="btn" id="bsetno">Cancel</button></div></div>`;
    setAsk=0;
    return h+(isBasic()?"":coRow(false))+`<div class="start"><button class="btn amber" id="bset">SET<small>${esc(what)}${st.co?" · changeovers on":""}</small></button></div>`;
  }
  if(!isBasic()) h+=coRow(true);        // Basic shows it above its buttons instead
  if(s==="ARMED"){
    if(app) h+=`<div class="start"><button class="btn green" id="bgo">GO</button></div>`;
    return h+`<div class="card"><button class="btn hold" id="hold"><i></i><span>Hold to cancel (before GO)</span></button></div>`;
  }
  // RACING
  if(app&&(st.elapsed||0)<5) h+=`<div class="start"><button class="btn red" id="brecall">Recall</button></div>`;
  if(finishSent&&Date.now()-finishSent<5000){
    h+=`<div class="card confirm"><button class="btn hold done" disabled><span>✓ Finished – saving…</span></button></div>`;
  } else if(finishAsk&&Date.now()-finishAsk<10000){
    const n=st.lanes.filter(l=>(st.live[String(l)]||[]).length).length;
    h+=`<div class="card confirm"><h2>Finish race ${st.race+1}?</h2>
      <p>${n} of ${st.lanes.length} crews have pressed. Crews still racing will show as incomplete.</p>
      <button class="btn hold" id="hold"><i></i><span>Hold to CONFIRM finish</span></button>
      <div class="row"><button class="btn" id="bkeep">Keep racing</button></div></div>`;
  } else {
    finishAsk=0;
    h+=`<div class="card"><button class="btn pri" id="bfin" style="width:100%;font-size:22px;min-height:64px">Finish race…</button>
      <div class="mute" style="margin-top:8px">Asks again before it finishes. The FINISH button on the beach still works.</div></div>`;
  }
  return h;
}
function heatInner(){
  const lab=st.heat?`<div><b>${esc(st.heat.div)}</b></div><div class="mute">${esc(st.heat.round)} · Heat ${st.heat.no}</div>`:"";
  if(st.program&&st.program.mode==="on"){       // the program decides the heat
    return (st.heat?lab:`<p class="warn">The program is finished – ${st.official?"add more heats on the Program tab":"the Admin adds more heats"}.</p>`)
      +(st.official?`<div class="row">${st.heat?`<button class="btn sm" onclick="openSwap()">Swap lanes</button>`:""}<button class="btn sm" onclick="goTab('program')">Program ›</button></div>`:"");
  }
  if(!st.official) return lab||`<p class="mute" style="margin:0">${st.role==="starter"?"The Admin chooses the heat.":"No heat chosen yet."}</p>`;
  if(!st.draw&&!(st.program&&st.program.manual)) return `<p class="mute" style="margin:0">No heats loaded – lanes show without crew names.</p>
    <div class="row"><button class="btn sm" onclick="openLoad()">Load LiveHeats draw</button><button class="btn sm" onclick="goTab('program')">Program</button></div>`;
  return (lab||`<p class="mute" style="margin:0">No heat chosen – lanes show without names.</p>`)
    +`<div class="row"><button class="btn sm pri" onclick="openHeats()">${st.heat?"Change heat":"Choose heat"}</button>${st.heat?`<button class="btn sm" onclick="post('/api/heat',{next:true})">Next heat ›</button><button class="btn sm" onclick="openSwap()">Swap lanes</button>`:""}</div>`;
}
function nextRaceCard(){
  let h=`<div class="card nrc"><h2>Next race</h2>${heatInner()}`;
  return h+`</div>`;
}
async function reloadDraw(){
  const b=$("reload"); if(b){ b.disabled=true; b.textContent="Loading…"; }
  toast("Getting the latest draw from LiveHeats…");
  try{ const r=await fetch("/api/draw/load",{method:"POST",headers:{"Content-Type":"application/json"},
      body:JSON.stringify({url:"https://www.liveheats.com/events/"+st.draw.id})}); const j=await r.json();
    if(j.result==="ok"){ drawData=null; toast("Draw updated"); } else toast(j.result);
  }catch(e){ toast("No link to the timing Pi"); }
  lastKey=""; render();
}
async function getDraw(){
  if(!drawData||drawData.loaded_at!==((st.draw&&st.draw.loaded_at)+"/"+(st.program&&st.program.ver))){
    try{ drawData=await (await fetch("/api/draw")).json(); }catch(e){ toast("No link to the timing Pi"); return null; } }
  return drawData;
}
let pickDiv=null;
async function openHeats(){
  const d=await getDraw(); if(!d||!d.divisions) return;
  if(!pickDiv) pickDiv=(st.heat&&st.heat.div_id)||d.divisions[0].id;
  const dv=d.divisions.find(x=>x.id===pickDiv)||d.divisions[0];
  let h=`<h2>Choose heat</h2><div class="row" style="margin:0 0 10px">${st.draw?`<button class="btn sm" id="reload" onclick="closeSheet();reloadDraw()">Reload draw from LiveHeats</button>`:""}
    ${st.heat?`<button class="btn sm" onclick="closeSheet();post('/api/heat',{clear:true})">Clear heat (no names)</button>`:""}</div><select id="divsel">${d.divisions.map(x=>`<option value="${x.id}" ${x.id===dv.id?"selected":""}>${esc(x.name)}</option>`).join("")}</select>`;
  let round=null;
  for(const ht of dv.heats){
    if(ht.round!==round){ if(round!==null) h+=`</div>`; round=ht.round; h+=`<div style="margin-top:12px;font-weight:700">${esc(round)}</div><div class="heatbtns">`; }
    const on=st.heat&&st.heat.heat_id===ht.id, done=st.raced[ht.id]!=null;
    h+=`<button class="btn ${on?"pri":""} ${done?"done":""}" onclick="pickHeat('${dv.id}','${ht.id}')">${done?"✓ ":""}Heat ${ht.no}<small style="display:block;font-weight:500;font-size:13px">${
      done?"raced (race "+st.raced[ht.id]+")":ht.crews.length?ht.crews.length+" crews":"not drawn yet"}</small></button>`;
  }
  h+=`</div><div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`;
  $("sheetin").innerHTML=h; $("sheet").classList.add("on");
  $("divsel").onchange=e=>{ pickDiv=e.target.value; openHeats(); };
}
let swapFrom=null;
function openSwap(){
  const ht=st.heat, n=Math.max(10,...st.lanes,...Object.keys(ht.crews||{}).map(Number));
  let h=`<h2>Swap lanes</h2><p class="mute">${swapFrom?`Move lane ${swapFrom} (${esc(crewOf(ht,swapFrom)||"empty")}) to which lane? A crew already there swaps across.`
    :"Which crew is moving? (e.g. their lane's button is broken)"}</p><div class="heatbtns">`;
  for(let l=1;l<=n;l++) h+=`<button class="btn ${swapFrom===l?"pri":""}" onclick="swapPick(${l})">Lane ${l}<small style="display:block;font-weight:500;font-size:12px">${esc(crewOf(ht,l)||"empty")}</small></button>`;
  h+=`</div><div class="row"><button class="btn" onclick="swapFrom=null;closeSheet()">Cancel</button></div>`;
  $("sheetin").innerHTML=h; $("sheet").classList.add("on");
}
async function swapPick(l){
  if(!swapFrom){ swapFrom=l; openSwap(); return; }
  if(l===swapFrom){ swapFrom=null; openSwap(); return; }
  const a=swapFrom; swapFrom=null; closeSheet(); await post("/api/heat",{swap:[a,l]}); toast(`Lane ${a} and lane ${l} swapped`);
}
async function pickHeat(div,heat){ await post("/api/heat",{div:div,heat:heat}); closeSheet(); }
function openLoad(){
  let h=`<h2>Load LiveHeats draw</h2><p class="mute">Paste the event link. The Pi needs internet for this step only –
    the draw is kept for use at the beach.</p><input type="text" id="lhurl" placeholder="https://www.liveheats.com/events/505147"
    value="${st.draw?"https://www.liveheats.com/events/"+esc(st.draw.id):""}">
    <div class="row"><button class="btn pri" id="lhgo">Load draw</button><button class="btn" onclick="closeSheet()">Close</button></div>
    <p class="mute" id="lhmsg"></p>`;
  $("sheetin").innerHTML=h; $("sheet").classList.add("on");
  $("lhgo").onclick=async()=>{ $("lhgo").disabled=true; $("lhmsg").textContent="Loading from LiveHeats…";
    try{ const r=await fetch("/api/draw/load",{method:"POST",headers:{"Content-Type":"application/json"},
        body:JSON.stringify({url:$("lhurl").value})}); const j=await r.json();
      if(j.result==="ok"){ drawData=null; pickDiv=null; closeSheet(); toast("Draw loaded"); } else { $("lhmsg").textContent=j.result; }
    }catch(e){ $("lhmsg").textContent="No link to the timing Pi"; }
    $("lhgo").disabled=false; };
}
async function startCmd(c,expect){ if(startBusy) return; startBusy=true;
  document.querySelectorAll(".start .btn").forEach(b=>b.disabled=true);
  await cmd(c,expect); setTimeout(()=>{ startBusy=false; lastKey=""; render(); },800); }
function wireControls(){
  const on=(id,f)=>{ const b=$(id); if(b) b.onclick=f; };
  on("bset",()=>{ if(setWarnings().length){ setAsk=Date.now(); lastKey=""; render(); setTimeout(()=>{ lastKey=""; render(); },15100); }
    else startCmd("set","IDLE|DONE"); });
  on("bsetok",()=>{ setAsk=0; startCmd("set","IDLE|DONE"); });
  on("bsetno",()=>{ setAsk=0; lastKey=""; render(); });
  on("bgo",()=>startCmd("go","ARMED"));
  on("brecall",()=>startCmd("go","RACING"));
  on("bfin",()=>{ finishAsk=Date.now(); lastKey=""; render(); setTimeout(()=>{ lastKey=""; render(); },10100); });
  on("bkeep",()=>{ finishAsk=0; lastKey=""; render(); });
  wireHold();
}
let holdT=null, holding=false;
// on-screen keyboard: lift bottom sheets above it, and keep the box being typed in visible
(function(){ const vv=window.visualViewport; if(!vv) return;
  const fit=()=>{ const kb=Math.max(0,Math.round(innerHeight-vv.height-vv.offsetTop)); document.documentElement.style.setProperty("--kb",(kb>60?kb:0)+"px"); };
  vv.addEventListener("resize",fit); vv.addEventListener("scroll",fit); })();
// Enter / Go on the phone keyboard presses the panel's main button (Unlock, Save, Join...)
document.addEventListener("keydown",e=>{
  const t=e.target; if(e.key!=="Enter"||e.defaultPrevented||!t||!t.matches||!t.matches("input")||t.onkeydown) return;
  if(/^(checkbox|radio|button|submit|file|range|color)$/i.test(t.type)) return;
  const box=t.closest(".sheet,.card,.req,.hbox,main"); const b=box&&[...box.querySelectorAll(".btn.pri,.btn.green")].find(x=>!x.disabled&&x.offsetParent);
  if(b){ e.preventDefault(); t.blur(); b.click(); } });
document.addEventListener("focusin",e=>{ const t=e.target; if(!t||!t.matches||!t.matches("input,textarea,select")) return;
  setTimeout(()=>{ try{ t.scrollIntoView({block:"center",behavior:"smooth"}); }catch(x){} },320); });
function wireHold(){ const b=$("hold"); if(!b) return; const bar=b.querySelector("i");
  const lab=b.querySelector("span"), txt=lab.textContent, fin=/CONFIRM/.test(txt);
  let tick=0, t0=0;
  const start=e=>{ e.preventDefault(); if(b.classList.contains("done")) return; const want=st.state; holding=true; t0=Date.now(); b.classList.add("held");
    bar.style.transition="width 1s linear"; bar.style.width="100%"; try{ navigator.vibrate&&navigator.vibrate(30); }catch(x){}
    const show=()=>{ const left=Math.max(0,1-(Date.now()-t0)/1000); lab.innerHTML=`Keep holding…<b class="hpct">${left.toFixed(1)} s</b>`; };
    show(); tick=setInterval(show,100);
    holdT=setTimeout(()=>{ holding=false; finishAsk=0; if(fin) finishSent=Date.now(); clearInterval(tick); try{ navigator.vibrate&&navigator.vibrate(150); }catch(x){}
      b.classList.remove("held"); b.classList.add("done"); lab.textContent=fin?"✓ Finished":"✓ Cancelled"; cmd("f",want); },1000); };
  const stop=()=>{ if(b.classList.contains("done")) return; holding=false; clearTimeout(holdT); clearInterval(tick); bar.style.transition="none"; bar.style.width="0"; b.classList.remove("held"); lab.textContent=txt; };
  b.onpointerdown=start; b.onpointerup=stop; b.onpointerleave=stop; b.onpointercancel=stop; b.oncontextmenu=e=>e.preventDefault(); }

function wall(go,us){ const d=new Date(go*1000+us/1000), p=(n,w)=>String(n).padStart(w||2,"0");
  return p(d.getHours())+":"+p(d.getMinutes())+":"+p(d.getSeconds())+"."+p(d.getMilliseconds(),3); }
// a lane whose press count differs from the most common one (the race's legs) – fewer or more.
// It stays flagged until the judges answer: DNF, DQ or It's fine (before SET on the timing box; after SET as a call)
function oddLanes(r,f){
  if(!r||!r.rows) return [];
  const ch=r.changes||{}, calls=((f||r.flags||{}).calls)||{};
  return r.rows.filter(x=>{ const n=(x.presses_us||[]).length;
    if(String(x.lane) in ch||calls[String(x.lane)]||["DQ","DNF","PLACED"].includes(x.status)) return false;
    if(x.early_tag_us!=null) return true;          // changeovers: the next driver pressed before the go light
    return !!r.legs&&n>0&&n!==r.legs; })
    .map(x=>({lane:x.lane,n:(x.presses_us||[]).length,row:x,early:x.early_tag_us!=null}));
}
function pressWord(n){ return n===1?"once":n===2?"twice":n+" times"; }
function oddHtml(r,f,onBox,act){
  const odd=oddLanes(r,f); if(!odd.length) return "";
  return odd.map(o=>{ const cn=crewOf(r.heat,o.lane), fewer=o.n<r.legs, x=o.row;
    if(o.early){ const e=x.early_tag_us, arr=Math.max(...(x.presses_us||[]).filter(t=>t<=e),0);
      const b=(what,lab)=>`<button class="btn sm" onclick="${onBox&&what==="dq"?`cmd('dq ${o.lane}')`:`rCall(${r.race},${o.lane},'${what}')`}">${lab}</button>`;
      return `<div class="bad-warn oddl">Lane ${o.lane}${cn?" ("+esc(cn)+")":""}: early tag-out? The next driver pressed ${ft(e-arr)} s after the arrival, before the go light${r.go_wall?" – video "+wall(r.go_wall,e):""}.
        ${act?`<div class="row">${b("dq","DQ")}${b("fine","It's fine")}</div>`:`<div>Judges to check.</div>`}</div>`; }
    const how=fewer?"Not placed yet.":`Timed at press ${r.legs}${x.t_us!=null?" ("+ft(x.t_us)+")":""}; its last press was ${ft(x.presses_us[x.presses_us.length-1])}.`;
    const b=(what,lab)=>`<button class="btn sm" onclick="${onBox?`cmd('${what==="fine"?"ok":what} ${o.lane}')`:`rCall(${r.race},${o.lane},'${what}')`}">${lab}</button>`;
    return `<div class="bad-warn oddl">Lane ${o.lane}${cn?" ("+esc(cn)+")":""} pressed ${pressWord(o.n)} – the others pressed ${pressWord(r.legs)}. ${how}
      ${act?`<div class="row">${b("dnf","DNF")}${b("dq","DQ")}${b("fine","It's fine")}</div>`:`<div>Judges to check.</div>`}</div>`; }).join("");
}
async function rCall(race,lane,what){ const r=await post("/api/rflag",{race:race,call:{lane:lane,what:what},who:myName()||"?"});
  if(r&&r!=="ok"){ toast(r); return; } toast(`Lane ${lane}: ${what==="fine"?"OK":what.toUpperCase()}`); histAt=0; await loadHist(); lastKey=""; render(); }
function ranked(res){
  // same rule as the Pico: gaps run between timed crews; a crew placed by officials breaks the chain
  let prev=null;
  return res.rows.slice().sort((a,b)=>(a.place||99)-(b.place||99)||a.lane-b.lane).map(r=>{
    const counted=r.place&&r.status!=="PLACED"&&r.t_us!=null;
    const gap=(counted&&prev!=null)?r.t_us-prev:null;
    prev=counted?r.t_us:null;
    return Object.assign({},r,{gap:gap,tooClose:gap!=null&&gap<TOO_CLOSE_US});
  });
}
function coNote(res){ if(!res||!res.co) return "";
  const hn=res.heat?((res.heat.div||"")+" "+(res.heat.event||"")).toLowerCase():"", want=/relay|taplin/.test(hn)?"IRB Relay":/team/.test(hn)?"Teams Rescue":/mass/.test(hn)?"Mass Rescue":/tube|rescue|assembly/.test(hn)?"single":"";
  const ev=res.co_event, nice=e=>e==="single"?"a single-leg race":e;
  if(want&&ev&&want!==ev) return `<p class="bad-warn">Changeovers on – the presses look like ${esc(nice(ev))}, but the heat is ${esc(nice(want))}. Check the lanes.</p>`;
  return `<p class="mute" style="margin:4px 0">Changeovers on${ev&&ev!=="single"?" · "+esc(ev):""}</p>`; }
function resultsTable(res, tappable){
  let h=coNote(res)+`<div style="overflow-x:auto"><table><tr><th>Place</th><th>Crew</th><th>Time</th>${tappable?"<th></th>":""}</tr>`;
  for(const r of ranked(res)){
    let splits=""; const nm=res.co_legs&&res.co_legs.length===res.legs?res.co_legs:null;
    if(res.legs>1&&r.presses_us.length>=res.legs&&r.status==="TIMED"){ let last=0;
      splits=r.presses_us.slice(0,res.legs).map((t,i)=>{const x=(nm?nm[i]:"Leg\u00a0"+(i+1))+"\u00a0"+ft(t-last); last=t; return x;}).join(" · "); }
    if((r.co_us||[]).length) splits+=(splits?" · ":"")+"Changeover"+(r.co_us.length>1?"s":"")+"\u00a0"+r.co_us.map(x=>ft(x)).join(", ");
    const ch=res.changes[String(r.lane)];
    const extra="";      // a lane with extra presses is flagged above the table instead
    const vid=res.go_wall&&r.t_us!=null&&r.tooClose?`<div class="vid">video ${wall(res.go_wall,r.t_us)}</div>`:"";
    const dqc=r.status==="DQ"&&res.flags&&(res.flags.dq||{})[String(r.lane)]?` · ${esc(res.flags.dq[String(r.lane)])}`:"";
    h+=`<tr class="${tappable?"tap":""}" data-lane="${r.lane}"><td><b>${r.place?(drawn(res,r.lane)?"=":"")+r.place:""}</b></td><td class="cr"><span style="white-space:nowrap">Lane ${r.lane}</span>${crewOf(res.heat,r.lane)?`<div class="crew">${esc(crewOf(res.heat,r.lane))}</div>`:""}</td>
      <td class="tm">${ft(r.t_us)}${r.gap!=null?`<div><span class="gap">+${ft(r.gap)}</span>${r.tooClose?`<span class="close">TOO CLOSE</span>`:""}</div>`:""}${splits?`<div class="split">${splits}</div>`:""}${extra}${r.status!=="TIMED"?`<div><span class="tag t-${r.status}">${r.status==="INCOMPLETE"?"CHECK PRESSES":r.status}${dqc}</span></div>`:""}${vid}${ch?`<div class="split">officials: ${esc(ch)}</div>`:""}</td>${
      tappable?`<td class="ed"><button class="btn sm">Edit</button></td>`:""}</tr>`;
  }
  return h+`</table></div>`;
}
function earlierCard(){ const u=((st&&st.unconfirmed)||[]).slice().sort((a,b)=>a-b); if(!u.length||!(st.role==="master"||st.role==="admin")) return "";
  return `<div class="card earlier"><h2>Earlier races not confirmed <span class="badge">${u.length}</span></h2>
    <p class="mute" style="margin:0 0 6px">The next race went ahead before ${u.length>1?"these were":"this was"} confirmed: Race ${u.join(", ")}.
      On the Results tab you can check, confirm and tick off each one in LiveHeats in one go.</p>
    <button class="btn pri" style="width:100%" onclick="entGo(${u[0]})">Catch up – Race ${u[0]}${u.length>1?" first":""} ›</button></div>`; }
async function entGo(race){ histAt=0; await loadHist(); const i=queue.findIndex(x=>x.race===race); if(i>=0) entIdx=i; lastKey=""; goTab("history"); }
function renderResults(){
  const res=st&&st.results&&Object.assign({},st.results,{flags:st.res_flags||{}});
  if(!res){ $("results").innerHTML=`<div class="card"><h2>No results yet</h2><p class="mute">Results show here after FINISH.</p></div>`+earlierCard(); return; }
  const live=st.state==="DONE"&&st.race===res.race&&st.connected&&st.official;
  const can=live&&!st.confirmed;
  const adj=Object.keys(res.changes).length||res.legs_set;
  let w="";
  let h=`<div class="card"><h2>Race ${res.race}${res.heat?" – "+esc(heatLabel(res.heat)):res.event?" – "+esc(res.event):""} – ${res.legs} leg${res.legs===1?"":"s"}</h2>
    ${res.practice?"":`<div style="margin:-2px 0 8px">${raceStatus(live?st.confirmed:!!(res.flags||{}).confirmed,!!(res.flags||{}).entered)}</div>`}
    ${res.practice?`<div class="practice" style="margin-bottom:8px">Practice race – not saved</div>`:""}
`;
  if(adj) w+=`<div class="warn">ADJUSTED BY OFFICIALS</div>`;
  const close=ranked(res).filter(r=>r.tooClose).length;
  if(close) w+=`<div class="warn">Finish under 0.010 s apart – judges to review before confirming places.</div>`;
  const counts=res.rows.map(r=>r.presses_us.length).filter(n=>n>0);
  const inc=res.rows.filter(r=>r.status==="INCOMPLETE").length;
  // one warning, not two: incomplete crews are the usual reason press counts differ
  if(inc&&can) w+=`<div class="warn">${inc} crew${inc>1?"s":""} incomplete (fewer presses) – admin check, then Edit to accept or place them.</div>`;
  else if(counts.length&&Math.min(...counts)!==Math.max(...counts)) w+=`<div class="warn">Crews have different press counts – admin check.</div>`;
  h+=`<div class="narrowonly">${w}</div>`+resultsTable(res, can);
  h+=can?`<p class="mute narrowonly" style="margin-bottom:0">Press Edit to accept, place, DQ or DNF a crew.</p>`
    :live?`<p class="mute">Confirmed – press Reopen results to change anything.</p>`
    :!st.official?`<p class="mute">View only.</p>`:`<p class="mute">Adjustments are only possible straight after FINISH, before the next SET.</p>`;
  h+=`</div>`;
  let right="";
  if(live) right+=st.confirmed?`<div class="card"><h2><span class="tick">✓</span> Results confirmed</h2>
      <p class="mute">Locked. Next heat is ready. Reopen only if a change is still needed.</p>
      <div class="row"><button class="btn" onclick="post('/api/confirm',{race:${res.race},undo:true})">Reopen results</button></div></div>`
    :`<div class="card"><button class="btn pri" style="width:100%;font-size:20px;min-height:64px" onclick="post('/api/confirm',{race:${res.race}})">Confirm results ✓</button>
      <p class="mute" style="margin:8px 0 0">When the judges agree. Locks the results and shows them as Final.</p>
      ${myName()?"":`<div class="log">Tip: add your name on the System tab so changes show who made them.</div>`}</div>`;
  if(w) right+=`<div class="wideonly" style="display:flex;flex-direction:column;gap:12px">${w}</div>`;
  const fl=res.flags||{};
  if(live) right+=`<div class="card"><div class="row" style="margin:0;align-items:center;justify-content:space-between"><h2 style="margin:0">Race note</h2>
      <button class="btn sm" onclick="openNote(${res.race})">${fl.note?"Edit note":"Add note"}</button></div>
      ${fl.note?`<p style="margin:6px 0 0">${esc(fl.note)}</p>`:""}${fl.note_by?`<div class="log">Saved by ${esc(fl.note_by)}</div>`:""}</div>`;
  else if(fl.note) right+=`<div class="card"><h2>Race note</h2><p>${esc(fl.note)}</p></div>`;
  if((fl.log||[]).length) right+=`<div class="card"><h2>Changes</h2>${fl.log.map(x=>`<div class="log">${esc(x[0])} ${esc(x[1])}: ${esc(x[2])}</div>`).join("")}</div>`;
  if(can){
    right+=`<div class="card"><div class="row"><button class="btn" onclick="askYes('Undo every change made to this race?',()=>cmd('clear'),'Yes, undo all')">Undo ALL changes (whole race)</button></div></div>`;
  }
  right=earlierCard()+right;
  $("results").innerHTML=`<div class="cols"><div>${h}</div><div>${right}</div></div>`;
  if(can) document.querySelectorAll("#results tr.tap").forEach(tr=>tr.onclick=()=>openSheet(+tr.dataset.lane));
}
function openSheet(l){ const n=st.lanes.length; const row=st.results.rows.find(x=>x.lane===l);
  const ch=st.results.changes[String(l)];
  const cn=crewOf(st.results.heat,l);
  const vt=(row&&row.presses_us.length?`<p class="vid">Presses: ${row.presses_us.map((x,i)=>"#"+(i+1)+" "+ft(x)).join(" · ")}</p>`:"")+
    (st.results.go_wall&&row&&row.t_us!=null?`<p class="vid">Video: finish at ${wall(st.results.go_wall,row.t_us)} (GO ${wall(st.results.go_wall,0)})</p>`:"");
  let h=`<h2>Edit lane ${l}${cn?" – "+esc(cn):""} – ${row?row.status:""}</h2>${vt}${ch?`<p class="mute">Current change: ${esc(ch)}</p>`:""}<div class="row">
    <button class="btn pri" onclick="act('ok ${l}')">Accept – missed a press</button>
    <button class="btn" onclick="act('dnf ${l}')">DNF</button>
    <button class="btn red" onclick="askDq(${l})">DQ…</button></div>
    ${st.ties&&row&&row.place>1&&!(st.results.ties||[]).includes(l)?`<div class="row"><button class="btn" onclick="act('tie ${l}')">Dead heat with the crew ahead (equal place)</button></div>`:""}
    <div style="margin-top:12px" class="mute">Move to place (no time needed):</div><div class="places">`;
  for(let p=1;p<=n;p++) h+=`<button class="btn" onclick="act('place ${l} ${p}')">${p}</button>`;
  h+=`</div><div class="row">${ch?`<button class="btn" onclick="act('clear ${l}')">Undo lane ${l}'s change only</button>`:""}
    <button class="btn" onclick="closeSheet()">Close</button></div>`;
  $("sheetin").innerHTML=h; $("sheet").classList.add("on"); }
function undoFor(l){
  // the command that puts lane l back how it was before this change
  const ch=(st.results.changes||{})[String(l)];
  if(!ch||ch.includes(",")||ch==="dead heat") return "clear "+l;
  if(ch.startsWith("place ")) return "place "+l+" "+ch.slice(6);
  return ch+" "+l;
}
const ACT_TXT={ok:"accepted",dq:"DQ",dnf:"DNF",place:"moved",tie:"dead heat",clear:"change undone"};
function recentCodes(){ try{ return JSON.parse(localStorage.getItem("irb_dq")||"[]"); }catch(e){ return []; } }
function askDq(l){
  const cn=crewOf(st.results.heat,l);
  $("sheetin").innerHTML=`<h2>DQ lane ${l}${cn?" – "+esc(cn):""}</h2><p class="mute">DQ code or reason (from the Surf Sports Manual)</p>
    <input type="text" id="dqcode" list="dqlist" placeholder="e.g. code and short reason"><datalist id="dqlist">${recentCodes().map(c=>`<option value="${esc(c)}">`).join("")}</datalist>
    <div class="row"><button class="btn red" id="dqgo">Confirm DQ</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on"); $("dqcode").focus();
  $("dqgo").onclick=()=>{ const c=$("dqcode").value.trim();
    if(c){ try{ localStorage.setItem("irb_dq",JSON.stringify([c].concat(recentCodes().filter(x=>x!==c)).slice(0,12))); }catch(e){} }
    act("dq "+l,c); };
}
function openNote(race){
  const fl=st.res_flags||{};
  $("sheetin").innerHTML=`<h2>Race ${race} note</h2><textarea id="note" placeholder="e.g. Lane 3 protest – dismissed">${esc(fl.note||"")}</textarea>
    <div class="row"><button class="btn pri" id="notego">Save note</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on"); $("note").focus();
  $("notego").onclick=()=>{ saveNote(race); closeSheet(); };
}
async function saveNote(race){ await post("/api/note",{race:race,text:$("note").value}); toast("Note saved"); }
async function act(c,code){
  const w=c.split(" "), l=+w[1], back=undoFor(l), cn=crewOf(st.results.heat,l);
  closeSheet(); await post("/api/cmd",{cmd:c,code:code||""});
  if(w[0]!=="clear") showUndo(`Lane ${l}${cn?" "+cn:""} – ${ACT_TXT[w[0]]}${w[0]==="place"?" to "+w[2]:""}`, back);
}
let undoT=null;
function showUndo(text,back,fn){ const u=$("undo"); $("undotxt").textContent=text; u.classList.add("on");
  $("undobtn").onclick=()=>{ u.classList.remove("on"); if(fn) fn(); else cmd(back); };
  clearTimeout(undoT); undoT=setTimeout(()=>u.classList.remove("on"),7000); }
function closeSheet(){ inetOpen=false; inetPick=null; remOpen=""; vMapGone(); $("sheet").classList.remove("on"); }
let yesFn=null;
function askYes(q,fn,yes,red){ yesFn=fn;
  const m=String(q).match(/^([^?]{1,120}\?)\s+([\s\S]+)$/), t=m?m[1]:q, more=m?m[2]:"";   // the question as the title, the details underneath
  $("sheetin").innerHTML=`<h2>${esc(t)}</h2>${more?`<p class="mute" style="margin-top:0">${esc(more)}</p>`:""}<div class="row"><button class="btn ${red===false?"pri":"red"}" id="yesgo">${esc(yes||"Yes")}</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on"); $("yesgo").onclick=()=>{ const f=yesFn; yesFn=null; closeSheet(); if(f) f(); }; }

// ---------- Program: the running order of heats for the day ----------
let prog=null, progAt=0, progSeen="", addDiv=null, altDiv="", picked=[];
function progState(){ return st?JSON.stringify([st.program&&st.program.ver,st.heat&&st.heat.heat_id,st.state,Object.keys(st.raced||{}).length]):""; }
async function loadProg(){ try{ const k=progState(); prog=await (await fetch("/api/program")).json(); progAt=Date.now(); progSeen=k; }catch(e){} }
function hl(x){ return `${x.div} · ${x.round} · Heat ${x.no}`; }
function hhmm(iso){ try{ const d=new Date(iso); return String(d.getHours()).padStart(2,"0")+":"+String(d.getMinutes()).padStart(2,"0"); }catch(e){ return ""; } }
async function progDo(data,msg){
  let j; try{ j=await (await fetch("/api/program",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(Object.assign({who:myName()},data))})).json(); }
  catch(e){ toast("No link to the timing Pi"); return; }
  if(j.result.startsWith("PATIENTS:")){ closeSheet();
    $("sheetin").innerHTML=`<h2>Patients already out</h2><p>${esc(j.result.slice(9))}</p><p class="mute">Check with the Marshal first.</p>
      <div class="row"><button class="btn red" id="pfgo">Do it anyway</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
    $("sheet").classList.add("on"); $("pfgo").onclick=()=>{ closeSheet(); progDo(Object.assign({},data,{force:true}),msg); }; return; }
  if(j.result!=="ok"&&!j.result.startsWith("ok:")) toast(j.result); else if(msg) toast(msg);
  await loadProg(); lastKey=""; render(); }
let progMore=false;
function renderProgram(){
  if(!st) return;
  if(!prog){ $("program").innerHTML=`<div class="card mute">Loading…</div>`; return; }
  const p=prog, pg=st.program||{}, off=!st.official;
  let left="", right="";
  // --- setup: how will heats be run today? ---
  if(p.mode==null&&!off){
    right+=`<div class="card"><h2>How will heats be run today?</h2><div class="choice">
      ${st.draw?`<button class="btn ${p.lh?"pri":""}" ${p.lh?"":"disabled"} onclick="progDo({import:true},'Program loaded from LiveHeats')">Use the LiveHeats schedule
        <small>${p.lh?esc(p.lh_src)+" – you can still change it during the day":"This event has no schedule in LiveHeats"}</small></button>`
       :`<button class="btn" onclick="openLoad()">Use LiveHeats<small>Load the event's draw (and schedule, if it has one) from LiveHeats</small></button>`}
      <button class="btn ${p.lh?"":"pri"}" onclick="openAdd()">Build our own program<small>${st.draw?"From the LiveHeats heats, or type heats in":"Type in the events, rounds and heats – no LiveHeats needed"}</small></button>
      ${(p.templates||[]).length?`<button class="btn" onclick="openTemplates()">Load a saved template<small>${esc(p.templates.join(", "))}</small></button>`:""}
      <button class="btn" onclick="progDo({mode:'off'},'No program – choose heats one at a time')">No program<small>Choose each heat by hand on the Race tab</small></button>
    </div></div>`;
  } else {
    const n=p.items.length, done=p.items.filter(x=>x.raced!=null).length;
    let s=`<div class="card"><h2>${p.mode==="on"?"Program on":"No program"}</h2>`;
    s+=p.mode==="on"?`<p style="margin:4px 0">${n} heats · ${done} raced · ${pg.left} to go after the current heat</p>`
      :`<p class="mute" style="margin:4px 0">Heats are chosen one at a time. ${n?"The program below is kept but not followed.":""}</p>`;
    if(pg.behind!=null&&Math.abs(pg.behind)>=2&&p.mode==="on") s+=`<p class="${pg.behind>0?"bad":"ok"}" style="margin:4px 0">Running ${Math.abs(pg.behind)} min ${pg.behind>0?"behind":"ahead of"} schedule</p>`;
    if(pg.warn) s+=`<div class="warn">Fewer than 2 heats left after this one – add more below, or turn the program off.</div>`;
    if(pg.lh_changed&&!off) s+=`<div class="warn">The LiveHeats schedule has changed since it was loaded.
      <div class="row"><button class="btn sm" onclick="progDo({import:true},'Program updated from LiveHeats')">Use the new LiveHeats order</button></div>
      <div class="log">Heats already raced stay at the top. Your own changes to the rest are replaced.</div></div>`;
    if(!off){
      s+=`<div class="row"><button class="btn pri" onclick="openAdd()">Add heats</button><button class="btn" onclick="openBreak()">Add break</button>
        <button class="btn" id="pmore" onclick="progMore=!progMore;lastKey='';render()">${progMore?"Less ▴":"More ▾"}</button></div>`;
      s+=`<div class="row" ${progMore?"":"hidden"}><button class="btn" onclick="openNextRound()">Next round</button>
        <button class="btn" onclick="openTimes()">Times</button><button class="btn" onclick="openTemplates()">Templates</button>
        ${(prog.items||[]).some(x=>x.manual)?`<button class="btn" onclick="openProgress()">Fill next round from results</button>`:""}`;
      if(p.lh) s+=`<button class="btn" onclick="askYes('Replace the program with the LiveHeats schedule? Heats already raced stay.',()=>progDo({import:true},'Program loaded from LiveHeats'),'Yes, replace',false)">Load LiveHeats schedule</button>`;
      s+=p.mode==="on"?`<button class="btn" onclick="progDo({mode:'off'},'Program off')">Turn program off</button>`
        :`<button class="btn" onclick="progDo({mode:'on'},'Program on')">Turn program on</button>`;
      if(n) s+=`<button class="btn" onclick="askYes('Remove every heat not yet raced from the program?',()=>progDo({clear:true,keep_done:true},'Program cleared'),'Yes, remove them')">Clear unraced</button>`;
      s+=`</div>`;
    }
    right+=s+`<p class="mute" style="margin:8px 0 0">Tap a heat to run it next, move it or remove it. Races follow this order by themselves.</p></div>`;
  }
  // --- the list ---
  if(p.items.length){
    left+=`<div class="card"><h2>Running order</h2>`;
    p.items.forEach((x,i)=>{
      if(x.brk){ left+=`<div class="prow brk" data-i="${i}"><span class="pn">${i+1}</span><div><div class="pl">${esc(x.label)}</div>
        <div class="ps">${x.est&&x.est.plan?x.est.plan+" · ":""}${x.until?"racing resumes "+esc(x.until):x.mins?x.mins+" min":""}</div></div><span class="chip done">break</span></div>`; return; }
      const tt=x.est?(x.est.exp&&x.est.exp!==x.est.plan&&x.raced==null?`<span class="tm2">${x.est.exp}</span> <span class="mute" style="text-decoration:line-through">${x.est.plan}</span> · `
        :x.est.plan?`<span class="tm2">${x.est.plan}</span> · `:""):"";
      const ck=x.checkin||{}, nin=Object.values(ck).filter(v=>v==="present").length, nout=Object.values(ck).filter(v=>v==="scratched").length;
      const chip=x.missing?`<span class="chip gone">not in draw</span>`:x.raced!=null?`<span class="chip done">✓ ${String(x.raced).startsWith("P")?"practice":"race "+x.raced}</span>`
        :x.now?`<span class="chip now">ON NOW</span>`:x.next===1?`<span class="chip next">NEXT</span>`:x.next===2?`<span class="chip next">THEN</span>`:"";
      left+=`<div class="prow ${x.raced!=null?"done":""} ${x.now?"now":""}" data-i="${i}"><span class="pn">${i+1}</span>
        <div><div class="pl">${x.missing?"Heat no longer in LiveHeats":esc(hl(x))}</div>
        <div class="ps">${tt||(x.time?hhmm(x.time)+" · ":"")}${x.crews?x.crews+" crews":x.manual?"no crew names":"not drawn yet"}${x.manual?" · added here":""}${nin||nout?` · ${nin} in${nout?", "+nout+" out":""}`:""}</div></div>${chip}</div>`;
    });
    left+=`</div>`;
  } else if(p.mode!=null) left+=`<div class="card"><h2>Running order</h2><p class="mute">No heats in the program yet.</p></div>`;
  $("program").innerHTML=`<div class="cols"><div>${left||right}</div><div>${left?right:""}</div></div>`;
  if(!off) document.querySelectorAll("#program .prow").forEach(r=>r.onclick=()=>progSheet(+r.dataset.i));
}
function progSheet(i){
  const x=prog.items[i], n=prog.items.length;
  if(x.brk){ $("sheetin").innerHTML=`<h2>${esc(x.label)}</h2><p class="mute">Position ${i+1} of ${n}</p><div class="row">
      <button class="btn" ${i?"":"disabled"} onclick="closeSheet();progDo({move:'${x.id}',to:${i-1}})">Move up</button>
      <button class="btn" ${i<n-1?"":"disabled"} onclick="closeSheet();progDo({move:'${x.id}',to:${i+1}})">Move down</button>
      <button class="btn red" onclick="closeSheet();progDo({remove:'${x.id}'},'Break removed')">Remove</button><button class="btn" onclick="closeSheet()">Close</button></div>`;
    $("sheet").classList.add("on"); return; }
  $("sheetin").innerHTML=`<h2>${x.missing?"Heat no longer in LiveHeats":esc(hl(x))}</h2>
    <p class="mute">Position ${i+1} of ${n}${x.raced!=null?" · raced as race "+x.raced:""}</p>
    ${x.manual&&x.raced==null?`<div class="row"><button class="btn" onclick="openCrews('${x.id}')">Crew names…</button>
      <button class="btn" onclick="closeSheet();progDo({delete:'${x.id}'},'Heat deleted')">Delete heat</button></div>`:""}
    <div class="row">${x.missing||x.raced!=null?"":`<button class="btn pri" onclick="closeSheet();post('/api/heat',{div:'${x.div_id}',heat:'${x.id}'}).then(()=>{loadProg();toast('Heat chosen for the next race')})">Run this heat now</button>
      <button class="btn" onclick="closeSheet();progDo({next_up:'${x.id}'},'Runs after the current heat')">Run it next</button>`}
      <button class="btn" ${i?"":"disabled"} onclick="closeSheet();progDo({move:'${x.id}',to:${i-1}})">Move up</button>
      <button class="btn" ${i<n-1?"":"disabled"} onclick="closeSheet();progDo({move:'${x.id}',to:${i+1}})">Move down</button></div>
    <div class="row"><input type="text" id="moveto" inputmode="numeric" placeholder="Move to position…" style="max-width:200px">
      <button class="btn" onclick="const v=parseInt($('moveto').value);if(v>0){closeSheet();progDo({move:'${x.id}',to:v-1})}">Move</button></div>
    <div class="row"><button class="btn red" onclick="closeSheet();progDo({remove:'${x.id}'},'Removed from the program')">Remove from program</button>
      <button class="btn" onclick="closeSheet()">Close</button></div>`;
  $("sheet").classList.add("on");
}
let addMode=null, typed={event:"",evname:"",age:"",agetext:"",gender:"",round:"Round 1",heats:"",alternate:false};
async function openAdd(){
  if(addMode==null) addMode=st.draw?"lh":"type";
  if(addMode==="type"||!st.draw) return openType();
  const d=await getDraw(); if(!d||!d.divisions) return;
  if(!addDiv) addDiv=(st.heat&&st.heat.div_id)||d.divisions[0].id;
  const dv=d.divisions.find(x=>x.id===addDiv)||d.divisions[0];
  const inProg=new Set((prog&&prog.items||[]).map(x=>x.id));
  const opts=(sel,none)=>(none?`<option value="">${none}</option>`:"")+d.divisions.map(x=>`<option value="${x.id}" ${x.id===sel?"selected":""}>${esc(x.name)}</option>`).join("");
  let h=`<h2>Add heats to the program</h2>${addTabs()}
    <div class="row" style="margin-top:0"><select id="adddiv" style="flex:1 1 260px">${opts(dv.id)}</select>
    <select id="altdiv" style="flex:1 1 260px"><option value="">Don't alternate</option>${d.divisions.filter(x=>x.id!==dv.id).map(x=>`<option value="${x.id}" ${x.id===altDiv?"selected":""}>Alternate with ${esc(x.name)}</option>`).join("")}</select></div>
    <p class="mute" style="margin:6px 0">${altDiv?"Whole rounds alternate heat by heat with the second division (gives crews a rest).":"Tap heats to pick them, or add a whole round. Pick a second division to alternate heats between two divisions."}</p>`;
  const rounds=[...new Set(dv.heats.map(x=>x.round))];
  for(const r of rounds){
    const hs=dv.heats.filter(x=>x.round===r);
    h+=`<div class="row" style="align-items:center;justify-content:space-between;margin-top:12px"><b>${esc(r)}</b>
      <button class="btn sm" data-r="${esc(r)}" onclick="addRound(this.dataset.r)">Add whole round${altDiv?" (alternating)":""}</button></div><div class="heatbtns">`;
    for(const x of hs){ const inn=inProg.has(x.id), pk=picked.includes(x.id);
      h+=`<button class="btn ${pk?"picked":""}" ${inn?"disabled":""} onclick="pickToggle('${x.id}')">Heat ${x.no}<small style="display:block;font-weight:500;font-size:12px">${inn?"in program":x.crews.length?x.crews.length+" crews":"not drawn yet"}</small></button>`; }
    h+=`</div>`;
  }
  h+=`<div class="row"><button class="btn pri" ${picked.length?"":"disabled"} onclick="addPicked()">Add ${picked.length||""} picked heat${picked.length===1?"":"s"}</button>
    <button class="btn" onclick="picked=[];closeSheet()">Close</button></div>`;
  $("sheetin").innerHTML=h; $("sheet").classList.add("on");
  $("adddiv").onchange=e=>{ addDiv=e.target.value; if(altDiv===addDiv) altDiv=""; openAdd(); };
  $("altdiv").onchange=e=>{ altDiv=e.target.value; openAdd(); };
}
function addTabs(){
  return st.draw?`<div class="row" style="margin:0 0 10px"><button class="btn sm ${addMode==="lh"?"pri":""}" onclick="addMode='lh';openAdd()">From LiveHeats</button>
    <button class="btn sm ${addMode==="type"?"pri":""}" onclick="addMode='type';openAdd()">Type in heats</button></div>`:"";
}
function typedDiv(T){
  // e.g. "Open Male", "Masters 40+ Female", "U19 Mixed"
  const age=T.age==="Masters"?("Masters "+T.agetext.trim()).trim():T.age==="Other"?T.agetext.trim():T.age;
  return (age+" "+T.gender).trim();
}
function chips(list,cur,set){ return list.map(v=>`<button class="btn sm ${cur===v?"pri":""}" onclick="${set}='${v}';openType()">${v}</button>`).join(""); }
function openType(){
  const T=typed, evs=st.events.filter(e=>e.legs);
  const ageBox=T.age==="Masters"||T.age==="Other";
  let h=`<h2>Add heats to the program</h2>${addTabs()}
    <div class="mute" style="margin-bottom:4px">Event</div><div class="row" style="margin-top:0">${evs.map(e=>`<button class="btn sm ${T.event===e.id?"pri":""}" onclick="typed.event='${e.id}';openType()">${esc(e.name)}</button>`).join("")}
      <button class="btn sm ${T.event==="other"?"pri":""}" onclick="typed.event='other';openType()">Other</button></div>
    ${T.event==="other"?`<input type="text" id="tevname" value="${esc(T.evname)}" placeholder="Event name, e.g. Board Rescue" oninput="typed.evname=this.value" style="margin-top:8px">
      <div class="log">Legs for an Other event are worked out from the presses.</div>`:""}
    <div class="mute" style="margin:10px 0 4px">Age group</div><div class="row" style="margin-top:0">${chips(["U19","U23","Open","Masters","Other"],T.age,"typed.age")}</div>
    ${ageBox?`<input type="text" id="tage" value="${esc(T.agetext)}" placeholder="${T.age==="Masters"?"Masters age group, e.g. 40+ or 30-39":"Age group, e.g. U17"}" oninput="typed.agetext=this.value" style="margin-top:8px">`:""}
    <div class="mute" style="margin:10px 0 4px">Male / Female / Mixed</div><div class="row" style="margin-top:0">${chips(["Male","Female","Mixed"],T.gender,"typed.gender")}</div>
    <div class="mute" style="margin:10px 0 4px">Round</div><div class="row" style="margin-top:0">${chips(["Round 1","Round 2","Quarter final","Semi final","Final"],T.round,"typed.round")}</div>
    <div class="mute" style="margin:10px 0 4px">Number of heats</div>
    <input type="text" id="theats" inputmode="numeric" value="${esc(T.heats)}" placeholder="e.g. 4" style="max-width:140px" oninput="typed.heats=this.value">
    <label style="display:flex;gap:8px;align-items:center;margin-top:10px;font-weight:600"><input type="checkbox" id="talt" ${T.alternate?"checked":""} onchange="typed.alternate=this.checked" style="width:22px;height:22px">
      Alternate with the heats I added last</label>
    <p style="margin:10px 0 0;font-weight:700" id="tprev"></p>
    <p class="bad" id="tmsg" style="margin:6px 0 0"></p>
    <div class="row"><button class="btn pri" id="tgo">Add heats</button><button class="btn" onclick="closeSheet()">Close</button></div>`;
  $("sheetin").innerHTML=h; $("sheet").classList.add("on");
  const evName=()=>T.event==="other"?T.evname.trim():((st.events.find(e=>e.id===T.event)||{}).name||"");
  const preview=()=>{ const d=typedDiv(T), n=parseInt(T.heats)||0, en=evName();
    $("tprev").textContent=d&&en?`Adds: ${d} ${en} · ${T.round}${n?" · "+n+" heat"+(n===1?"":"s"):""}`:""; };
  ["tevname","tage","theats"].forEach(id=>{ const el=$(id); if(el) el.addEventListener("input",preview); }); preview();
  $("tgo").onclick=async()=>{
    // read what's on screen now
    if($("tevname")) T.evname=$("tevname").value; if($("tage")) T.agetext=$("tage").value;
    T.heats=$("theats").value.trim(); T.alternate=$("talt").checked;
    const miss=!T.event?"Choose the event":T.event==="other"&&!T.evname.trim()?"Type the event name":!T.age?"Choose the age group"
      :(T.age==="Other"&&!T.agetext.trim())?"Type the age group":!T.gender?"Choose Male, Female or Mixed":!(parseInt(T.heats)>0)?"Enter the number of heats":"";
    if(miss){ $("tmsg").textContent=miss; return; }
    $("tgo").disabled=true;
    const r=await (await fetch("/api/program",{method:"POST",headers:{"Content-Type":"application/json"},
      body:JSON.stringify({who:myName(),create:{event:T.event,event_name:T.evname,div:typedDiv(T),round:T.round,heats:T.heats,alternate:T.alternate}})})).json();
    if(r.result!=="ok"){ $("tmsg").textContent=r.result; $("tgo").disabled=false; return; }
    toast(`${T.heats} heat${T.heats==1?"":"s"} added: ${typedDiv(T)} ${evName()} · ${T.round}`);
    typed.heats=""; typed.alternate=false; drawData=null; await loadProg(); lastKey=""; render(); openType();
  };
}
function openCrews(id){
  const x=prog.items.find(i=>i.id===id); if(!x) return;
  getDraw().then(d=>{
    let h0=null; for(const dv of d.divisions) for(const hh of dv.heats) if(hh.id===id) h0=hh;
    const cur={}; (h0&&h0.crews||[]).forEach(([l,n])=>cur[l]=n);
    const n=Math.max(10,...st.lanes);
    let h=`<h2>Crew names – ${esc(hl(x))}</h2><p class="mute">Optional. Leave a lane empty if no crew is in it.</p><div style="display:grid;gap:6px">`;
    for(let l=1;l<=n;l++) h+=`<div class="row" style="margin:0;align-items:center;flex-wrap:nowrap"><b style="width:4.2em;flex:none">Lane ${l}</b>
      <input type="text" id="cn${l}" value="${esc(cur[l]||"")}" placeholder="Club or crew name"></div>`;
    h+=`</div><details style="border:0;padding:8px 0 0"><summary>Paste a list</summary><p class="mute" style="margin:6px 0">One crew per line, in lane order (lane 1 first). Blank lines leave a lane empty.</p>
      <textarea id="cnpaste" placeholder="Kurrawa Team A&#10;Noosa Heads Blue&#10;…"></textarea>
      <div class="row"><button class="btn" id="cnfill">Fill lanes from list</button></div></details>
      <div class="row"><button class="btn pri" id="cngo">Save names</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
    $("sheetin").innerHTML=h; $("sheet").classList.add("on");
    $("cnfill").onclick=()=>{ const lines=$("cnpaste").value.replace(/\r/g,"").split("\n");
      while(lines.length&&!lines[lines.length-1].trim()) lines.pop();
      for(let l=1;l<=n;l++) $("cn"+l).value=(lines[l-1]||"").replace(/^\s*\d+[.)\-:]?\s+/,"").trim();
      toast("Lanes filled – check them, then Save names"); };
    $("cngo").onclick=async()=>{ const c={}; for(let l=1;l<=n;l++){ const v=$("cn"+l).value.trim(); if(v) c[l]=v; }
      closeSheet(); drawData=null; await progDo({crews:{heat:id,crews:c}},"Crew names saved"); };
  });
}
function sheet(h){ $("sheetin").innerHTML=h; $("sheet").classList.add("on"); }
async function progMsg(data,okText){
  try{ const j=await (await fetch("/api/program",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(Object.assign({who:myName()},data))})).json();
    await loadProg(); drawData=null; lastKey=""; render();
    if(j.result==="ok"||j.result.startsWith("ok:")){ toast(j.result.startsWith("ok:")?j.result.slice(3):okText); return true; }
    toast(j.result); return false; }catch(e){ toast("No link to the timing Pi"); return false; }
}
let nrRound="Final";
function openNextRound(){
  sheet(`<h2>Add the next round</h2><p class="mute">Adds the next round for the divisions you added last, alternating the same way.
    LiveHeats divisions use their next round from the draw. For heats added here, choose the round and number of heats per division.</p>
    <div class="row" style="margin-top:0">${["Round 2","Quarter final","Semi final","Final"].map(r=>`<button class="btn sm ${nrRound===r?"pri":""}" onclick="nrRound='${r}';openNextRound()">${r}</button>`).join("")}</div>
    <div class="mute" style="margin:10px 0 4px">Heats per division</div><input type="text" id="nrn" inputmode="numeric" value="1" style="max-width:120px">
    <div class="row"><button class="btn pri" onclick="progMsg({next_round:{round:nrRound,heats:$('nrn').value}},'Next round added').then(ok=>{if(ok)closeSheet()})">Add next round</button>
    <button class="btn" onclick="closeSheet()">Close</button></div>`);
}
let brLabel="Lunch";
function openBreak(){
  sheet(`<h2>Add a break</h2><div class="row" style="margin-top:0">${["Lunch","Break","Presentation","Other"].map(r=>`<button class="btn sm ${brLabel===r?"pri":""}" onclick="brLabel='${r}';openBreak()">${r}</button>`).join("")}</div>
    ${brLabel==="Other"?`<input type="text" id="brname" placeholder="e.g. Rescue demo" style="margin-top:8px">`:""}
    <div class="row"><div><div class="mute">Racing resumes at</div><input type="text" id="bruntil" placeholder="12:30" style="max-width:120px"></div>
      <div><div class="mute">or minutes</div><input type="text" id="brmins" inputmode="numeric" placeholder="30" style="max-width:120px"></div></div>
    <div class="row"><button class="btn pri" onclick="addBreak(true)">Add after the current heat</button><button class="btn" onclick="addBreak(false)">Add at the end</button>
    <button class="btn" onclick="closeSheet()">Close</button></div>`);
}
function addBreak(after){ const label=brLabel==="Other"?($("brname").value.trim()||"Break"):brLabel;
  progMsg({add_break:{label:label,until:$("bruntil").value.trim(),mins:$("brmins").value.trim(),after_current:after}},label+" added").then(ok=>{if(ok)closeSheet()}); }
function openTimes(){
  const tm=prog.timing||{};
  sheet(`<h2>Times</h2><p class="mute">Gives every heat an expected time and shows when racing is behind. LiveHeats heat times are used where they exist.</p>
    <div class="row"><div><div class="mute">First heat at</div><input type="text" id="tmstart" value="${esc(tm.start||"")}" placeholder="09:00" style="max-width:120px"></div>
      <div><div class="mute">Minutes per heat</div><input type="text" id="tmmins" inputmode="numeric" value="${esc(tm.mins||4)}" style="max-width:120px"></div></div>
    <div class="row"><button class="btn pri" onclick="progMsg({timing:{start:$('tmstart').value.trim(),mins:$('tmmins').value.trim()}},'Times saved').then(ok=>{if(ok)closeSheet()})">Save</button>
    <button class="btn" onclick="progMsg({timing:{start:'',mins:$('tmmins').value.trim()||4}},'Times cleared').then(ok=>{if(ok)closeSheet()})">Clear start time</button>
    <button class="btn" onclick="closeSheet()">Close</button></div>`);
}
async function openTemplates(){
  if(!prog) await loadProg();
  const list=prog.templates||[];
  sheet(`<h2>Templates</h2><p class="mute">Save today's program to reuse – heats, breaks and times. Loading keeps heats already raced at the top.</p>
    ${list.length?list.map(n=>`<div class="row" style="align-items:center;justify-content:space-between"><b>${esc(n)}</b><span style="display:flex;gap:8px">
      <button class="btn sm pri" data-n="${esc(n)}" onclick="tplLoad(this.dataset.n)">Load</button>
      <button class="btn sm" data-n="${esc(n)}" onclick="tplDel(this.dataset.n)">Delete</button></span></div>`).join(""):`<p class="mute">No templates saved yet.</p>`}
    ${(prog.items||[]).length?`<div class="row"><input type="text" id="tplname" placeholder="Name, e.g. Club carnival" style="flex:1 1 200px">
      <button class="btn" onclick="progTpl({save:true,name:$('tplname').value},'Template saved')">Save this program</button></div>`:""}
    <div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`);
}
function tplLoad(n){ askYes(`Replace the program with ${n}?`,()=>progTpl({load:true,name:n},"Template loaded"),"Yes, load it",false); }
function tplDel(n){ askYes("Delete this template?",()=>progTpl({delete:true,name:n},"Template deleted"),"Yes, delete"); }
async function progTpl(data,okText){
  try{ const j=await (await fetch("/api/template",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(Object.assign({who:myName()},data))})).json();
    if(j.result!=="ok"){ toast(j.result); return; } toast(okText); closeSheet(); await loadProg(); drawData=null; lastKey=""; render(); }catch(e){ toast("No link to the timing Pi"); }
}
let pgDiv=null;
async function openProgress(){
  const d=await getDraw(); if(!d) return;
  const divs=d.divisions.filter(x=>x.manual); if(!divs.length) return;
  if(!pgDiv||!divs.find(x=>x.id===pgDiv)) pgDiv=divs[0].id;
  const dv=divs.find(x=>x.id===pgDiv), rounds=[...new Set(dv.heats.map(h=>h.round))];
  const sel=(id,list,v)=>`<select id="${id}">${list.map(x=>`<option ${x===v?"selected":""}>${esc(x)}</option>`).join("")}</select>`;
  sheet(`<h2>Fill next round from results</h2><p class="mute">For heats added here. Takes the top crews from each heat, then the fastest of the rest,
    and seeds them across the next round's heats (best first, centre lanes first). It's a draft – check it against the Surf Sports Manual before racing.</p>
    <div class="mute">Division</div><select id="pgdiv" onchange="pgDiv=this.value;openProgress()">${divs.map(x=>`<option value="${x.id}" ${x.id===pgDiv?"selected":""}>${esc(x.name)}</option>`).join("")}</select>
    <div class="row"><div style="flex:1 1 140px"><div class="mute">From</div>${sel("pgfrom",rounds,rounds[0])}</div><div style="flex:1 1 140px"><div class="mute">Into</div>${sel("pgto",rounds,rounds[1]||rounds[0])}</div></div>
    <div class="row"><div><div class="mute">Top from each heat</div><input type="text" id="pgtop" inputmode="numeric" value="2" style="max-width:110px"></div>
      <div><div class="mute">Plus fastest others</div><input type="text" id="pgfast" inputmode="numeric" value="0" style="max-width:110px"></div>
      <div><div class="mute">Crews per heat</div><input type="text" id="pgper" inputmode="numeric" value="9" style="max-width:110px"></div></div>
    ${rounds.length<2?`<p class="warn">Add the next round's heats for this division first (Add heats or Next round).</p>`:""}
    <div class="row"><button class="btn pri" onclick="progMsg({progress:{div:pgDiv,from:$('pgfrom').value,to:$('pgto').value,top:$('pgtop').value,fastest:$('pgfast').value,per:$('pgper').value}},'Done').then(ok=>{if(ok)closeSheet()})">Fill lanes</button>
    <button class="btn" onclick="closeSheet()">Close</button></div>`);
}
function pickToggle(id){ picked=picked.includes(id)?picked.filter(x=>x!==id):picked.concat([id]); openAdd(); }
async function addPicked(){ const ids=picked; picked=[]; closeSheet(); await progDo({add:true,ids:ids},ids.length+" heat"+(ids.length===1?"":"s")+" added"); }
async function addRound(r){
  const d=drawData, dv=d.divisions.find(x=>x.id===addDiv), a=dv.heats.filter(x=>x.round===r).map(x=>x.id);
  let ids=a;
  if(altDiv){ const dv2=d.divisions.find(x=>x.id===altDiv);
    // same round of the second division (by name, else by position)
    const rounds2=[...new Set(dv2.heats.map(x=>x.round))], ri=[...new Set(dv.heats.map(x=>x.round))].indexOf(r);
    const r2=rounds2.includes(r)?r:rounds2[ri];
    const b=r2?dv2.heats.filter(x=>x.round===r2).map(x=>x.id):[];
    ids=[]; for(let i=0;i<Math.max(a.length,b.length);i++){ if(a[i]) ids.push(a[i]); if(b[i]) ids.push(b[i]); } }
  closeSheet(); await progDo({add:true,ids:ids},ids.length+" heats added");
}
// ---------- Marshal: next heats, tick crews present or scratched ----------
let mUp=null, mAt=0;
async function loadMarshal(){ try{ mUp=await (await fetch("/api/upcoming")).json(); mAt=Date.now(); }catch(e){} }
let mSel=null, mScrolled=null, mPicked=false;
async function mark(hid,lane,status){
  // show it straight away (phones on beach Wi-Fi can be slow), then save
  const ck=mUp.checkin[hid]=mUp.checkin[hid]||{}; if(status) ck[String(lane)]=status; else delete ck[String(lane)];
  lastKey=""; render(); if(navigator.vibrate) try{ navigator.vibrate(20); }catch(e){}
  await post("/api/marshal",{heat:hid,lane:lane,status:status});
  await loadMarshal(); lastKey=""; render(); }
function calledAt(hid,l){ const c=((mUp&&mUp.calls)||{})[hid]; return c&&c[String(l)]?c[String(l)].at:""; }
async function mCall(hid,l){ const r=await post("/api/marshal",{heat:hid,lane:l,call:true}); toast(r==="ok"?"Called – lane "+l+"'s team manager is alerted on their team page":r,3500); await loadMarshal(); lastKey=""; render(); }
async function doSend(hid,on){ mUp.sent=mUp.sent||{}; if(on) mUp.sent[hid]={at:"now",missing:[]}; else delete mUp.sent[hid]; lastKey=""; render();
  await post("/api/marshal",{heat:hid,sent:on}); await loadMarshal(); lastKey=""; render();
  if(on){ mPicked=false; const nx=mUp.heats.find(x=>!(mUp.sent||{})[x.heat_id]); if(nx){ mSel=nx.heat_id; lastKey=""; render(); }
    window.scrollTo({top:0,behavior:"smooth"}); document.scrollingElement&&(document.scrollingElement.scrollTop=0); const mn=document.querySelector("main"); if(mn) mn.scrollTop=0;      // back to the top, ready for the next heat
    showUndo("Patients sent",null,()=>doSend(hid,false)); } }
function sendPatients(hid,on){
  if(!on){ doSend(hid,false); return; }
  const ht=mUp.heats.find(x=>x.heat_id===hid), ck=mUp.checkin[hid]||{}, miss=mLanes(ht).filter(([l])=>!ck[l]).map(([l])=>l);
  if(!miss.length){ doSend(hid,true); return; }
  $("sheetin").innerHTML=`<h2>Send anyway?</h2><p>Not checked in: <b>lane ${miss.join(", ")}</b>.</p><p class="mute">Those lanes will be flagged on the Starter's screen.</p>
    <div class="row"><button class="btn pri" id="sendgo">Yes, patients sent</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on"); $("sendgo").onclick=()=>{ closeSheet(); doSend(hid,true); }; }
// people in a crew (from LiveHeats): patients for marshalling, everyone for team managers
function crewMembers(ht,l){ const crew=((ht&&ht.crews)||{})[String(l)]||"", fx=(st&&st.role_fix)||{};
  return (((ht&&ht.members)||{})[String(l)]||[]).map(x=>{ const f=fx[(crew+"|"+x[0]).toLowerCase()]; return [x[0],f||x[1]||"",!!f&&f!==x[1],x[1]||""]; }); }
// can this device change roles for this club? (its club code, or the timing desk / admin)
function canRoles(club){ return !!st&&(st.role==="master"||st.role==="admin"||(!!st.coach&&!!club&&st.coach.toLowerCase()===club.toLowerCase())); }
function pats(ht,l){ const m=crewMembers(ht,l); const p=m.filter(x=>x[1]==="Patient"), u=m.filter(x=>!x[1]);
  return p.map(x=>x[0]).concat(u.map(x=>x[0]+" (role not set)")); }
// a crew member with no role in LiveHeats: the team manager picks one (suggested from what's missing)
function roleFixer(ht,l,club){
  const m=crewMembers(ht,l), crew=(ht.crews||{})[String(l)]||"", miss=m.filter(x=>!x[1]); if(!miss.length) return "";
  if(!canRoles(club)) return `<div class="rolefix"><b>Role not set in LiveHeats</b> for ${miss.map(x=>esc(x[0])).join(", ")} – <a href="#" onclick="clubUnlock();return false">unlock with your club code</a> to set it.</div>`;
  const have=r=>m.filter(x=>x[1]===r).length, need=have("Driver")<1?"Driver":have("Crew")<1?"Crew":"Patient";
  const q=s=>esc(s).replace(/'/g,"&#39;").replace(/\\/g,"");
  return `<div class="rolefix"><b>Role not set in LiveHeats</b> – choose for the marshal:${miss.map(x=>`<div class="rfrow"><span>${esc(x[0])}</span>
    ${["Driver","Crew","Patient"].map(r=>`<button class="btn sm ${r===need?"pri":""}" onclick="setRole(this,'${q(crew)}','${q(x[0])}','${r}')">${r}</button>`).join("")}</div>`).join("")}
    <div class="mute" style="font-size:13px;margin-top:4px">Saved for today's timing only – please also fix it in LiveHeats.</div></div>`;
}
async function setRole(btn,crew,person,role){
  const tx=s=>{ const d=document.createElement("textarea"); d.innerHTML=s; return d.value; };
  const r=await post("/api/role",{crew:tx(crew),person:tx(person),role:role}); if(r!=="ok") return r;
  if(st){ st.role_fix=st.role_fix||{}; const k=(tx(crew)+"|"+tx(person)).toLowerCase(); if(role) st.role_fix[k]=role; else delete st.role_fix[k]; }
  toast(role?tx(person)+" set as "+role:tx(person)+" back to the LiveHeats role"); lastKey=""; render(); return r; }
// team manager: unlock their club with the code from the timing desk
function clubUnlock(){ const c=tmClub();
  $("sheetin").innerHTML=`<h2>Unlock changes for ${esc(c)}</h2><p class="mute">Enter your club code from the timing desk. Then you can set Driver, Crew and Patient for ${esc(c)}'s crews – until their patients are sent out.</p>
    <input type="text" id="ccode" inputmode="numeric" autocomplete="off" maxlength="4" placeholder="4-digit club code" style="max-width:220px;font-size:24px;letter-spacing:4px">
    <div class="row"><button class="btn pri" id="ccgo">Unlock</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="mute" id="ccmsg"></p>`;
  $("sheet").classList.add("on"); $("ccode").focus();
  const go=async()=>{ try{ const j=await (await fetch("/api/club_unlock",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({club:c,code:$("ccode").value.trim()})})).json();
      if(j.result==="ok"){ closeSheet(); toast(c+" unlocked"); if(st) st.coach=c; lastKey=""; render(); } else $("ccmsg").textContent=j.result; }catch(e){ $("ccmsg").textContent="No link to the timing Pi"; } };
  $("ccgo").onclick=go; $("ccode").onkeydown=e=>{ if(e.key==="Enter") go(); }; }
async function clubLock(){ await post("/api/club_lock",{}); if(st) st.coach=""; toast("Changes locked on this phone"); lastKey=""; render(); }
// change a crew's roles (team manager with the club code, or officials)
let roleAt=null;
function roleSheet(i){ roleAt=i; const u=tmData&&tmData.upcoming[i]; if(!u) return; const m=crewMembers(u.heat,u.lane), off=st.role==="master"||st.role==="admin";
  const shut=u.patients==="sent"&&!off;
  $("sheetin").innerHTML=`<h2>${esc(u.crew)} – roles</h2><p class="mute">${esc(heatLabel(u.heat))} · Lane ${u.lane}</p>
    ${shut?`<div class="warn">Patients for this heat are already on the water – ask the marshal or timing desk to change roles.</div>`:""}
    ${m.map((x,j)=>`<div class="rfrow" style="flex-wrap:wrap"><span style="flex:1 1 100%;font-weight:700">${esc(x[0])}</span>
      ${["Driver","Crew","Patient"].map(r=>`<button class="btn sm ${x[1]===r?"pri":""}" ${shut?"disabled":""} onclick="roleSet(${j},'${r}')">${r}</button>`).join("")}
      ${x[2]?`<span class="mute" style="font-size:13px;flex-basis:100%">Changed – LiveHeats says ${esc(x[3]||"not set")} · <a href="#" onclick="roleSet(${j},'');return false">put back</a></span>`:""}</div>`).join("")}
    <p class="mute" style="font-size:13px">Every change is logged with your club's name, and the marshal sees it. Please fix LiveHeats too.</p><p class="warn" id="rsmsg" style="display:none"></p>
    <div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`;
  $("sheet").classList.add("on"); }
async function roleSet(j,role){ const u=tmData&&tmData.upcoming[roleAt]; if(!u) return; const x=crewMembers(u.heat,u.lane)[j]; if(!x) return;
  const r=await setRole(null,esc(u.crew),esc(x[0]),role); if(r==="ok") roleSheet(roleAt); }
function crewPeople(ht,l){ const m=crewMembers(ht,l); if(!m.length) return "";
  const by=r=>m.filter(x=>x[1]===r).map(x=>esc(x[0])+(x[2]?` <span class="chgd" title="Changed by the team manager or officials – LiveHeats says ${esc(x[3]||"not set")}">changed</span>`:"")), parts=[];
  if(by("Driver").length) parts.push("<b>Driver</b> "+by("Driver").join(", "));
  if(by("Crew").length) parts.push("<b>Crew</b> "+by("Crew").join(", "));
  if(by("Patient").length) parts.push("<b>Patient"+(by("Patient").length>1?"s":"")+"</b> "+by("Patient").join(", "));
  const other=m.filter(x=>!["Driver","Crew","Patient"].includes(x[1])).map(x=>esc(x[0])+(x[1]?" ("+esc(x[1])+")":" (role not set)"));
  if(other.length) parts.push(other.join(", "));
  return parts.join(" · "); }
function shortName(n){ const role=n.endsWith(" (role not set)")?" (?)":""; n=n.replace(" (role not set)","");
  const p=n.trim().split(/\s+/); return (p.length>1?p[0]+" "+p[p.length-1][0]:p[0])+role; }
function mLanes(ht){ const crews=Object.entries(ht.crews||{}).sort((a,b)=>a[0]-b[0]); return crews.length?crews:st.lanes.map(l=>[String(l),""]); }
let mBuzz=0;
// how marshalling is keeping up: 3 heats of patients seated (all reported, not yet sent), and the heat about to race already sent
function mStatus(){
  if(!mUp||!mUp.heats.length||!st) return null;
  const sentOf=id=>(mUp.sent||{})[id], hs=mUp.heats;
  const about=["IDLE","ARMED","DONE"].includes(st.state)&&st.heat?hs.find(x=>x.heat_id===st.heat.heat_id):null;
  const run=st.state==="RACING"&&st.race_heat?st.race_heat.heat_id:null;
  const done=x=>{ const ck=(mUp.checkin||{})[x.heat_id]||{}, ln=mLanes(x); return ln.length&&ln.every(([l])=>ck[l]); };
  // heats after the one about to race: ready = patients sent out, or every crew reported
  const U=hs.filter(x=>x.heat_id!==(about&&about.heat_id)&&x.heat_id!==run), ready=x=>!!sentOf(x.heat_id)||done(x);
  const target=Math.min(3,U.length), seated=U.slice(0,3).filter(ready).length;
  return {late:about&&!sentOf(about.heat_id)?about:null,target,seated,call:U.find(x=>!ready(x))||null};
}
function renderMarshal(){
  if(!mUp){ $("marshal").innerHTML=`<div class="card mute">Loading…</div>`; return; }
  const can=st.role==="marshal"||st.official;
  if(!mUp.heats.length){ $("marshal").innerHTML=`<div class="card"><h2>Marshalling</h2><p class="mute">No heats coming up yet. Heats show here once the program is set up.</p>
    ${st.official?`<div class="row"><button class="btn pri" onclick="goTab('program')">Set up the program</button></div>`:""}</div>`; return; }
  const sentOf=id=>(mUp.sent||{})[id];
  if(!mPicked||!mUp.heats.some(x=>x.heat_id===mSel)) mSel=(mUp.heats.find(x=>!sentOf(x.heat_id))||mUp.heats[0]).heat_id;   // open on the first heat whose patients haven't gone
  const onStart=(st.heat||{}).heat_id;
  const ms=mStatus(); let warn="";
  if(ms){ if(ms.late) warn=`<div class="mwarn red" role="alert"><b>Heat ${ms.late.no} is about to race</b><span>Its patients haven't been sent – send them now.</span><button class="btn sm" onclick="mSel='${ms.late.heat_id}';mPicked=true;lastKey='';render()">Heat ${ms.late.no}</button></div>`;
    else if(ms.seated<ms.target) warn=`<div class="mwarn amb" role="alert"><b>Behind – only ${ms.seated} of ${ms.target} heat${ms.target>1?"s":""} ready</b><span>${ms.call?`Call Heat ${ms.call.no} now.`:""}</span>${ms.call?`<button class="btn sm" onclick="mSel='${ms.call.heat_id}';mPicked=true;lastKey='';render()">Heat ${ms.call.no}</button>`:""}</div>`;
    else if(ms.target) warn=`<div class="mwarn ok"><b>${ms.seated} of ${ms.target} heat${ms.target>1?"s":""} ready ✓</b><span>On top of it${ms.call?` – Heat ${ms.call.no} is next to call when you're ready`:" – no need to call more yet"}.</span></div>`;
    const lvl=ms.late?2:ms.seated<ms.target?1:0; if(lvl>mBuzz&&st.role==="marshal"){ try{ navigator.vibrate&&navigator.vibrate(lvl>1?[250,120,250]:200); }catch(e){} } mBuzz=lvl; }
  // heat picker: one heat on screen at a time
  let h=warn+`<div class="mpick">${mUp.heats.map((ht,i)=>{ const ck=mUp.checkin[ht.heat_id]||{}, ln=mLanes(ht), n=ln.filter(([l])=>ck[l]).length;
    return `<button class="${ht.heat_id===mSel?"on":""} ${n===ln.length||sentOf(ht.heat_id)?"done":""}" onclick="mSel='${ht.heat_id}';mPicked=true;lastKey='';render()">
      <small>${ht.heat_id===onStart?"On the start":i===0||(i===1&&mUp.heats[0].heat_id===onStart)?"Next":"Then"}</small>Heat ${ht.no}<small class="mpd">${esc(ht.div)}</small><b>${sentOf(ht.heat_id)?"Sent ✓":n+"/"+ln.length}</b></button>`; }).join("")}</div>`;
  const ht=mUp.heats.find(x=>x.heat_id===mSel), ck=mUp.checkin[ht.heat_id]||{}, lanes=mLanes(ht);
  const inn=lanes.filter(([l])=>ck[l]==="present").length, out=lanes.filter(([l])=>ck[l]==="scratched").length, left=lanes.length-inn-out;
  const tm=mUp.times[ht.heat_id]||{}, when=tm.exp||tm.plan;
  h+=`<div class="card mcard"><div class="mhead"><div><div class="mdiv">${esc(ht.div)}</div><div class="mmeta">${esc(ht.round)} · Heat ${ht.no}${when?" · "+when:""}</div></div>
    ${sentOf(ht.heat_id)?`<div class="mcount sent">Sent ${esc(sentOf(ht.heat_id).at)}</div>`:`<div class="mcount ${left?"":"all"}">${left?left+" to come":"All here"}</div>`}</div>
    <div class="mbar"><i style="width:${100*inn/lanes.length}%"></i><i class="x" style="width:${100*out/lanes.length}%"></i></div>
    <div class="mmeta" style="margin:4px 0 6px">${inn} in${out?" · "+out+" scratched":""}${can?" · tap a crew when they arrive":""}</div>`;
  h+=`<div class="mlanes" style="--mr:${Math.ceil(lanes.length/2)}">`;
  for(const [l,c] of lanes){ const s=ck[l]||"";
    h+=`<div class="mlane ${s}"><button class="mtap" ${can?`onclick="mark('${ht.heat_id}',${l},'${s==="present"?"":"present"}')"`:"disabled"}>
        <span class="mno">${l}</span><span class="mnm"><span class="nmx">${esc(c||"Lane "+l)}</span>${pats(ht,l).length?`<span class="mpat">${esc(pats(ht,l).join(" · "))}</span>`:""}${s==="scratched"?`<small>SCRATCHED</small>`:""}${!s&&calledAt(ht.heat_id,l)?`<small class="mcalled">Called ${esc(calledAt(ht.heat_id,l))} – team manager alerted</small>`:""}</span>
        <span class="mtick">${s==="present"?"✓":""}</span></button>
      ${can?`<div class="mside">`:""}${can&&!s&&!sentOf(ht.heat_id)?`<button class="mcall ${calledAt(ht.heat_id,l)?"on":""}" aria-label="Call lane ${l}'s patients" onclick="mCall('${ht.heat_id}',${l})"><svg aria-hidden="true" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 11v2a1 1 0 0 0 1 1h3l5 4V6L7 10H4a1 1 0 0 0-1 1zM16 8.5a5 5 0 0 1 0 7M19 6a8.5 8.5 0 0 1 0 12"/></svg><small>${calledAt(ht.heat_id,l)?"Again":"Call"}</small></button>`:""}
      ${can?`<button class="mscr" aria-label="${s==="scratched"?"Undo scratch":"Scratch lane "+l}" onclick="mark('${ht.heat_id}',${l},'${s==="scratched"?"":"scratched"}')">${s==="scratched"?"Undo":"✕<small>Scratch</small>"}</button></div>`:""}</div>`; }
  h+=`</div>`;
  const sd=sentOf(ht.heat_id);
  if(can) h+=sd?`<div class="msent"><b>✓ Patients sent at ${esc(sd.at)}</b>${sd.missing&&sd.missing.length?`<span>Not checked in: lane ${sd.missing.join(", ")}</span>`:""}
      <button class="btn sm" onclick="sendPatients('${ht.heat_id}',false)">Undo</button></div>`
    :`<button class="btn pri msend" onclick="sendPatients('${ht.heat_id}',true)">Patients sent ›</button>`;
  h+=`</div><p class="mute mhelp" style="margin:8px 4px">Tap a crew again to undo. Press <b>Patients sent</b> when the heat's patients go out on the water – the heat then shows as closed on the marshalling screen.</p>`;
  const old=document.querySelector(".mpick"), oldX=old?old.scrollLeft:0;
  $("marshal").innerHTML=`<div class="mwrap">${h}</div>`;
  const b=document.querySelector(".mpick .on"), p=document.querySelector(".mpick");
  if(b&&p){ if(mScrolled!==mSel){ mScrolled=mSel; p.scrollLeft=b.offsetLeft-p.offsetLeft-(p.clientWidth-b.clientWidth)/2; } else p.scrollLeft=oldX; }
}

// ---------- Marshalling screen (#marshalling): for a TV or tablet where crews report ----------
function mbLanes(ht,big){
  const ck=(mUp.checkin||{})[ht.heat_id]||{}, ln=mLanes(ht);
  return `<div class="mbl">${ln.map(([l,c])=>{ const s=ck[l]||"";
    return `<div class="ml ${s}"><b class="${s==="present"?"st-in":s==="scratched"?"st-out":""}">${l}</b><span class="${s==="scratched"?"":""}"${s==="scratched"?' style="text-decoration:line-through;color:#6b2226"':""}>${esc(c||"Lane "+l)}${big&&pats(ht,l).length?`<em class="mbp"> – ${esc(pats(ht,l).map(shortName).join(", "))}</em>`:""}</span>
      <i class="${s==="present"?"st-in":s==="scratched"?"st-out":"st-none"}">${s==="present"?"✓ HERE":s==="scratched"?"SCRATCHED":""}</i></div>`; }).join("")}</div>`;
}
function renderMBoard(){
  if(!mUp){ $("race").innerHTML=`<p class="mute">Loading…</p>`; return; }
  const hs=mUp.heats||[], sentOf=id=>(mUp.sent||{})[id];
  const onId=(st&&(st.state==="RACING"?st.race_heat:st.heat)||{}).heat_id, onStart=hs.find(x=>x.heat_id===onId), rest=hs.filter(x=>x.heat_id!==onId);
  const tm=id=>{ const x=(mUp.times||{})[id]||{}; return x.exp||x.plan||""; };
  const now=new Date(), clk=String(now.getHours()).padStart(2,"0")+":"+String(now.getMinutes()).padStart(2,"0");
  const lab=x=>`Heat ${x.no} <small>· ${esc(x.div)} · ${esc(x.round)}${tm(x.heat_id)?" · "+tm(x.heat_id):""}</small>`;
  const small=(x,tag,cls)=>`<div class="mbrow"><span class="tg ${cls}">${tag}</span><span class="lab">${lab(x)}</span></div>`;
  let rows="";
  let rowsB="", big=0;
  if(onStart) rows+=small(onStart,st.state==="RACING"?"RACING":"ABOUT TO RACE","race");
  for(const x of rest){
    if(big>=4) break;
    if(sentOf(x.heat_id)){ if(!big) rows+=small(x,"CLOSED","closed"); continue; }
    const ck=(mUp.checkin||{})[x.heat_id]||{}, left=mLanes(x).filter(([l])=>!ck[l]).length, first=!big; big++;
    const card=`<div class="mbbig ${first?"":"nx"}"><div class="hd"><span class="tg ${first?"req":"next"}">${first?"MARSHALLING":"NEXT"}</span><span>Heat ${x.no} · ${esc(x.div)}</span></div>
      <div class="mbm">${esc(x.round)}${tm(x.heat_id)?" · "+tm(x.heat_id):""} · ${left?left+" still to report":"all patients here"}</div>${mbLanes(x,true)}</div>`;
    if(first) rows+=card; else rowsB+=card;
  }
  if(!hs.length){ rows=`<div class="mbbig"><div class="hd">No heats coming up yet</div></div>`; rowsB=""; }
  let h=`<div class="mb ${big>=3?"tight":""}"><div class="mbtop"><span class="mbb">${st&&st.brand&&st.brand.logo?`<img src="/logo?v=${st.brand.logo}" alt="">`:""}${st&&st.brand&&st.brand.club?esc(st.brand.club)+" · ":""}Marshalling – patients</span><span class="mbclock">${clk}</span></div>`;
  if(st&&st.next_break) h+=`<div class="mbbreak">Next: ${esc(st.next_break.label)}${st.next_break.until?" – racing resumes "+esc(st.next_break.until):st.next_break.mins?" – "+st.next_break.mins+" minutes":""}</div>`;
  h+=`<div class="mbgrid"><div class="mbrows"><div class="mbca">${rows}</div><div class="mbcb">${rowsB}</div></div><div class="mbaside"><div class="mbnote">Patients: report to marshalling 5 races before your heat.</div>${boardQr().replace('class="bqr"','class="bqr inl"')}</div></div></div>`;
  $("race").innerHTML=h+homeBtn();
  fitMB();
}
// TV / laptop / tablet: the board fills the screen exactly – shrink a little, then drop the last heats, never scroll
function fitMB(){
  const mb=document.querySelector("#race .mb"); if(!mb) return;
  mb.classList.remove("fit","t1","t2"); if(innerWidth<700) return;
  mb.classList.add("fit"); const pb=parseFloat(getComputedStyle(mb.closest("main")||document.body).paddingBottom)||0; mb.style.height=Math.max(300,innerHeight-mb.getBoundingClientRect().top-pb-4)+"px";
  const cols=[...mb.querySelectorAll(".mbca,.mbcb")], over=()=>cols.some(c=>c.scrollHeight>c.clientHeight+1)||mb.scrollWidth>mb.clientWidth+1;
  if(!over()) return;
  mb.classList.add("t1");
  let nx=[...mb.querySelectorAll(".mbbig.nx")];
  while(over()&&nx.length){ nx.pop().remove(); }
  if(over()) mb.classList.add("t2");
}
let fitT=0; addEventListener("resize",()=>{ clearTimeout(fitT); fitT=setTimeout(()=>{ if(location.hash==="#marshalling"){ lastKey=""; render(); } },200); });

// ---------- Team Manager (#team): one club's heats and results, no PIN ----------
let tmData=null, tmAt=0, tmClubs=[];
function tmClub(){ try{ return localStorage.getItem("irb_club")||""; }catch(e){ return ""; } }
async function loadTeam(){ try{ if(!tmClubs.length) tmClubs=await (await fetch("/api/clubs")).json();
  const c=tmClub(); tmData=c?await (await fetch("/api/team?club="+encodeURIComponent(c))).json():null; tmAt=Date.now(); }catch(e){} }
let tmView="club";
// ---------- patients called to marshalling: alert the team manager while their team page is open ----------
// (offline Wi-Fi can't send real phone notifications - the page has to be open; it beeps, vibrates and flashes)
let tmSeen=new Set(), tmAudio=null, tmAwake=null, tmFlash=0;   // tmAwake keeps the screen wake lock
function tmAlertsOn(){
  try{ tmAudio=tmAudio||new (window.AudioContext||window.webkitAudioContext)(); tmAudio.resume(); }catch(e){}
  try{ if(navigator.wakeLock) navigator.wakeLock.request("screen").then(w=>{tmAwake=w}).catch(()=>{}); }catch(e){}
  try{ let v=$("tmawake"); if(!v){ v=document.createElement("video"); v.id="tmawake"; v.src="/awake.mp4"; v.loop=true; v.playsInline=true; v.setAttribute("playsinline","");
      v.style.cssText="position:fixed;width:1px;height:1px;opacity:.01;left:0;bottom:0;pointer-events:none"; document.body.appendChild(v); } v.play().catch(()=>{}); }catch(e){}
  tmBeep(1); lastKey=""; render();
}
function tmBeep(n){
  if(!tmAudio) return;
  try{ const t=tmAudio.currentTime; for(let i=0;i<n;i++){ const o=tmAudio.createOscillator(), g=tmAudio.createGain(); o.type="square"; o.frequency.value=i%2?660:990;
    g.gain.setValueAtTime(.0001,t+i*.32); g.gain.exponentialRampToValueAtTime(.35,t+i*.32+.02); g.gain.exponentialRampToValueAtTime(.0001,t+i*.32+.26);
    o.connect(g); g.connect(tmAudio.destination); o.start(t+i*.32); o.stop(t+i*.32+.28); } }catch(e){}
}
function tmAlarm(){ tmBeep(6); try{ navigator.vibrate&&navigator.vibrate([400,150,400,150,400]); }catch(e){} tmFlash=Date.now(); }
function tmAlerts(){
  const al=((tmData&&tmData.upcoming)||[]).filter(u=>u.alert).sort((a,b)=>({call:0,late:1,now:2}[a.alert])-({call:0,late:1,now:2}[b.alert]));
  let fresh=false;
  for(const u of al){ if(u.alert==="now") continue; const k=u.heat.heat_id+"|"+u.lane+"|"+u.alert+"|"+(u.call_ts||""); if(!tmSeen.has(k)){ tmSeen.add(k); fresh=true; } }
  if(fresh) tmAlarm();
  const sound=tmAudio&&tmAudio.state==="running";
  let h=sound?"":`<button class="btn tmon" onclick="tmAlertsOn()"><b>Turn on marshalling alerts</b><span>Beeps and keeps this screen on when your patients are called</span></button>`;
  if(!al.length) return h;
  return h+al.map(u=>{ const p=crewPats(u.heat,u.lane);
    return `<div class="tmal ${u.alert} ${Date.now()-tmFlash<12000&&u.alert!=="now"?"flash":""}" role="alert">
      <div class="tmalh">${u.alert==="call"?"MARSHAL IS CALLING – GO NOW":u.alert==="late"?"REPORT TO MARSHALLING NOW":"REPORT TO MARSHALLING"}</div>
      <div class="tmalb">Heat ${u.heat.no} · Lane ${u.lane} · ${esc(u.crew)}</div>
      ${p?`<div class="tmalp">Patient${p.includes(",")?"s":""}: ${esc(p)}</div>`:""}
      <div class="tmals">${esc(u.heat.div)} · ${esc(u.heat.round)}${u.called?` · called ${esc(u.called)}`:u.alert==="late"?" · this heat is being marshalled":u.time?` · races about ${esc(u.time)}`:""}</div></div>`; }).join("");
}
function crewPats(ht,l){ try{ return (typeof pats==="function"?pats(ht,l):[]).join(", "); }catch(e){ return ""; } }
function tmTabs(){ return `<div class="rseg tmseg" role="tablist">${[["club","My club"],["program","Program"],["results","All results"]].map(([k,n])=>
  `<button role="tab" aria-selected="${tmView===k}" class="${tmView===k?"on":""}" onclick="tmView='${k}';tmAt=0;histAt=0;progAt=0;lastKey='';render();poke()">${n}</button>`).join("")}</div>`; }
function poke(){ if(tmView==="program") loadProg().then(()=>{lastKey="";render()}); else if(tmView==="results") loadHist().then(()=>{lastKey="";render()}); else loadTeam().then(()=>{lastKey="";render()}); }
function homeBtn(){ return st&&st.role==="viewer"&&!st.local?`<button class="btn homebtn" onclick="location.hash='';lastKey='';render()">‹ Home</button>`:""; }
function renderTeamProgram(){
  let h=`<div class="card" style="margin:0"><h2>Program</h2>`;
  const p=prog; if(!p||p.mode!=="on"||!(p.items||[]).length) return h+`<p class="mute">No program yet – heats are called one at a time.</p></div>`;
  for(const x of p.items){
    if(x.brk){ h+=`<div class="prow brk" style="cursor:default"><span class="tm2">${x.est&&x.est.plan||""}</span><div><div class="pl">${esc(x.label)}</div><div class="ps">${x.until?"racing resumes "+esc(x.until):x.mins?x.mins+" min":""}</div></div></div>`; continue; }
    const tm=x.est?(x.est.exp||x.est.plan):(x.time?hhmm(x.time):"");
    h+=`<div class="prow ${x.now?"now":""}" style="cursor:default"><span class="tm2">${tm||""}</span><div><div class="pl">${x.missing?"Heat no longer in LiveHeats":esc(hl(x))}</div>
      <div class="ps">${x.crews?x.crews+" crews":"not drawn yet"}</div></div>${x.raced!=null?`<span class="chip done">raced</span>`:x.now?`<span class="chip now">ON NOW</span>`:""}</div>`; }
  return h+`</div>`;
}
function renderTeamResults(){
  let h=`<div class="card" style="margin:0"><h2>All results</h2>`;
  if(!(hist||[]).length) return h+`<p class="mute">No results yet.</p></div>`;
  for(const r of hist){ const pl=r.rows.filter(x=>x.place).sort((a,b)=>a.place-b.place), out=r.rows.filter(x=>!x.place&&x.status);
    h+=`<div style="padding:10px 0;border-bottom:1px solid var(--line)"><div style="display:flex;justify-content:space-between;gap:8px"><b>${esc(r.heat&&r.heat.div?heatLabel(r.heat):"Race "+r.race)}</b>
      ${(r.flags||{}).protest?`<span class="chip prot">Under protest</span>`:`<span class="chip ${(r.flags||{}).confirmed?"now":"next"}">${(r.flags||{}).confirmed?"Final":"Provisional"}</span>`}</div>
      ${pl.map(x=>`<div style="display:flex;gap:10px"><span class="pn">${(drawn(r,x.lane)?"=":"")+x.place}</span><span style="flex:1">${esc(crewOf(r.heat,x.lane)||"Lane "+x.lane)}</span><span class="tm2">${ft(x.t_us)}</span></div>`).join("")}
      ${out.length?`<div class="mute">${out.map(x=>esc(crewOf(r.heat,x.lane)||"Lane "+x.lane)+" "+x.status).join(" · ")}</div>`:""}</div>`; }
  return h+`</div>`;
}
function tmReport(){ return `<p class="mute" style="text-align:center;margin:18px 0 6px;font-size:14px"><a href="#" onclick="reportSheet(true);return false">Report a kit problem</a></p>`; }
function renderTeam(){
  const c=tmClub();
  if(tmView!=="club"){ $("race").innerHTML=`<div class="tmv">${brandBar()}${tmTabs()}${tmView==="program"?renderTeamProgram():renderTeamResults()}${tmReport()}</div>${homeBtn()}`; return; }
  const typeIt=`<div class="row" style="margin-top:0"><input type="text" id="tmclub" list="tmlist" value="${esc(c)}" placeholder="Your club, e.g. Kurrawa" style="flex:1 1 220px">
    <datalist id="tmlist">${tmClubs.map(x=>`<option value="${esc(x)}">`).join("")}</datalist>
    <button class="btn pri" onclick="try{localStorage.setItem('irb_club',$('tmclub').value.trim())}catch(e){};tmAt=0;loadTeam().then(()=>{lastKey='';render()})">Show</button></div>`;
  let h=`<div class="tmv">${brandBar()}${tmTabs()}${!(c&&tmClubs.length)&&tmClubs.length?`<div class="rhead"><h2>Team Manager</h2><span class="mute">Pick your club to see its heats, lanes and results</span></div>`:`<div class="card" style="margin:0">${c&&tmClubs.length?`<div class="row" style="margin:0;align-items:center;justify-content:space-between"><h2 style="margin:0">${esc(c)}</h2>
    <button class="btn sm" onclick="try{localStorage.removeItem('irb_club')}catch(e){};tmData=null;lastKey='';render()">Change club</button></div>`
    :`<h2>Team Manager</h2>${tmClubs.length?"":typeIt}`}</div>`}`;
  const pick=()=>`try{localStorage.setItem('irb_club',this.dataset.c)}catch(e){};tmAt=0;tmData=null;loadTeam().then(()=>{lastKey='';render()})`;
  if(!c||!tmData){ if(tmClubs.length&&!c) h+=`<div class="card" style="margin:0"><h2>Tap your club</h2><div class="row" style="margin-top:0">${tmClubs.map(x=>
      `<button class="btn" data-c="${esc(x)}" onclick="${pick()}">${esc(x)}</button>`).join("")}</div></div>`; }
  if(!c){ $("race").innerHTML=h+`<p class="mute">Choose your club to see your crews' heats, lanes and results.</p></div>`+homeBtn(); return; }
  if(!tmData){ $("race").innerHTML=h+`<p class="mute">Loading…</p></div>`+homeBtn(); return; }
  const edit=canRoles(c), offl=st&&(st.role==="master"||st.role==="admin");
  h+=tmAlerts();
  h+=`<div class="card" style="margin:0"><h2>Coming up for ${esc(c)}</h2>
    <div class="tmlock">${offl?`<span class="mute">You can change any crew's roles (${st.role==="admin"?"Admin":"timing desk"})</span>`
      :edit?`<span class="ok">✓ Changes unlocked for ${esc(c)}</span><button class="btn sm" onclick="clubLock()">Lock</button>`
      :`<span class="mute">Team manager? Unlock to set Driver, Crew and Patient</span><button class="btn sm pri" onclick="clubUnlock()">Unlock changes</button>`}</div>`;
  if(!tmData.upcoming.length) h+=`<p class="mute">No heats coming up.</p>`;
  tmData.upcoming.forEach((u,i)=>h+=`<div class="prow ${u.now?"now":""}" style="cursor:default"><span class="tm2">${u.time||""}</span>
    <div><div class="pl">${esc(u.crew)} – Lane ${u.lane}</div><div class="ps">${esc(heatLabel(u.heat))}${u.check==="present"?" · ✓ checked in":u.check==="scratched"?" · SCRATCHED":""}</div>
    ${crewPeople(u.heat,u.lane)?`<div class="ps tmppl">${crewPeople(u.heat,u.lane)}</div>`:""}${roleFixer(u.heat,u.lane,c)}
    ${edit&&crewMembers(u.heat,u.lane).length?`<button class="btn sm" style="margin-top:4px" onclick="roleSheet(${i})">Change roles</button>`:""}
    ${u.patients?`<div class="ps" style="font-weight:800;color:${u.patients==="now"?"var(--red)":u.patients==="sent"?"var(--green)":"var(--ink)"}">Patients: ${u.patients==="now"?"report to marshalling now":u.patients==="sent"?"sent out":"report by "+esc(u.patients)}</div>`:""}</div>
    ${u.now?`<span class="chip now">ON NOW</span>`:u.away===1?`<span class="chip next">NEXT</span>`:u.away>1?`<span class="chip done">in ${u.away} heats</span>`:""}</div>`);
  h+=`</div><div class="card" style="margin:0"><h2>Results for ${esc(c)}</h2>`;
  if(!tmData.results.length) h+=`<p class="mute">No results yet.</p>`;
  for(const r of tmData.results) h+=`<div class="prow" style="cursor:default"><span class="pn">${r.place?(r.tie?"=":"")+r.place:"–"}</span>
    <div><div class="pl">${esc(r.crew||"Lane "+r.lane)}</div><div class="ps">${esc(r.heat&&r.heat.div?heatLabel(r.heat):"Race "+r.race)}</div></div>
    <span style="text-align:right"><span class="tm2">${r.place?ft(r.t_us):esc(r.status)}</span><br>${r.protest?`<span class="chip prot">Under protest</span>`:`<span class="chip ${r.final?"now":"next"}">${r.final?"Final":"Provisional"}</span>`}</span></div>`;
  $("race").innerHTML=h+`</div>${tmReport()}</div>`+homeBtn();
}
let queue=[];
async function loadHist(){ try{ hist=await (await fetch("/api/history")).json(); queue=await (await fetch("/api/queue")).json(); histAt=Date.now(); }catch(e){} }
let enterAsk=null;
let entBusy=false;
async function entered(race,undo){
  if(entBusy) return; entBusy=true;
  try{ await post("/api/entered",{race:race,undo:!!undo}); histAt=0; await loadHist(); } finally{ entBusy=false; }
  lastKey=""; render();
  if(!undo) showUndo(`Race ${race} ticked off as entered in LiveHeats`+(queue.length?` – next: Race ${(queue[Math.min(entIdx,queue.length-1)]||{}).race}`:" – all done ✓"), null, ()=>entered(race,true));
}
// catching up: confirm and tick off in one tap (the admin/timing desk has just checked the places)
let entIdx=0;
// ---------- Results: every finished race goes Finished -> Confirmed -> In LiveHeats, in one list ----------
let rView=null, rDoneOpen=false, rBy=(()=>{ try{ return localStorage.getItem("irb_entby")||"place"; }catch(e){ return "place"; } })();
let rFilter=(()=>{ try{ return localStorage.getItem("irb_rfilter")||"all"; }catch(e){ return "all"; } })();
function rSetFilter(f){ rFilter=f; try{ localStorage.setItem("irb_rfilter",f); }catch(e){} lastKey=""; render(); }
function rCanAct(){ return st&&(st.role==="master"||st.role==="admin"); }
function rLive(r){ return st&&st.state==="DONE"&&st.results&&st.results.race===r.race&&!st.results.practice; }
function rRec(r){ return rLive(r)?Object.assign({},st.results,{flags:Object.assign({},r.flags||{},st.res_flags||{})}):r; }
function rStatus(r){ const f=(rLive(r)?Object.assign({},r.flags||{},st.res_flags||{}):r.flags)||{};
  if(f.skip) return "skip"; if(f.entered) return "done"; if(f.protest) return "protest"; if(f.changed) return "changed";
  return (rLive(r)?st.confirmed:f.confirmed)?"enter":"confirm"; }
const R_TODO={all:["confirm","protest","enter","changed"],confirm:["confirm","protest"],enter:["enter","changed"]};
function rAll(){ // hist is newest first; make sure the race just finished is in it
  let a=(hist||[]).slice();
  if(st&&st.state==="DONE"&&st.results&&!st.results.practice&&!a.some(x=>x.race===st.results.race)) a.unshift(Object.assign({},st.results,{flags:st.res_flags||{}}));
  return a; }
function rTodo(f){ const ok=R_TODO[f||rFilter]||R_TODO.all; return rAll().filter(r=>ok.includes(rStatus(r))).sort((a,b)=>a.race-b.race); }
function rNext(race){ const t=rTodo().filter(r=>r.race!==race); if(!t.length) return null; return (t.find(r=>r.race>race)||t[0]).race; }
function rGo(race){ rView=race; lastKey=""; render(); try{ window.scrollTo({top:0}); }catch(e){} }
function rMoveOn(race,msg){ const n=rNext(race); rView=n; lastKey=""; render(); try{ window.scrollTo({top:0}); }catch(e){}
  toast(msg+(n?` – next: Race ${n}`:rTodo().length?"":" – nothing else waiting ✓"),3500); }
function rTime(r){ return (r.saved_at||"").slice(11,16); }
function rPill(s){ return {confirm:`<span class="rpill bl">To confirm</span>`,protest:`<span class="rpill am"><svg aria-hidden="true" width="12" height="12" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"><path d="M5 21V4M5 4h11l-2 4 2 4H5"/></svg>Under protest</span>`,
  enter:`<span class="rpill am">To enter</span>`,changed:`<span class="rpill rd">Update LiveHeats</span>`,done:`<span class="rpill gr">Entered ✓</span>`,skip:`<span class="rpill gy">Not needed</span>`}[s]; }
function rSub(r,s){ const f=r.flags||{};
  if(s==="protest"){ const p=f.protest; return `${p.lanes&&p.lanes.length?p.lanes.map(x=>"Lane "+x).join(", "):"Whole race"}${p.reason?" – "+esc(p.reason.toLowerCase()):""} · lodged ${esc(p.at)}`; }
  if(s==="changed") return `Changed after it was entered (${esc(f.changed)}) – LiveHeats has the old result`;
  if(s==="enter"){ const by=((f.log||[]).filter(x=>/final/.test(x[2])).pop()||[])[1]; return `Confirmed ${esc((f.confirmed||"").slice(0,5))}${by&&by!=="?"?" by "+esc(by):""}`; }
  if(s==="skip") return `Not needed${f.skip.why?" – "+esc(f.skip.why):""} · ${esc(f.skip.by)} ${esc(f.skip.at)}`;
  if(s==="done") return `Entered ${esc((f.entered||"").slice(11))}`;
  return `Finished ${esc(rTime(r))}${rLive(r)?" · just now":""}`; }
function rHeat(r){ return r.heat?`Heat ${esc(r.heat.no)} · ${esc(r.heat.div)}`:r.event?esc(r.event):"No heat chosen"; }
function rRow(r){ const s=rStatus(r), sel=rView===r.race, act=rCanAct();
  const lab={confirm:act?"Check":"View",protest:"View",enter:act?"Enter":"View",changed:act?"Fix":"View",done:"View",skip:"View"}[s];
  return `<div class="rrow st-${s} ${sel?"sel":""}" onclick="rGo(${r.race})"><div class="rrm"><div class="rrt"><b>Race ${r.race}</b>${rPill(s)}</div>
    <div class="rrh">${rHeat(r)}</div><div class="rrs">${rSub(r,s)}</div></div>
    <button class="btn ${s==="confirm"&&act?"pri":""} sm" onclick="event.stopPropagation();rGo(${r.race})">${lab}</button></div>`; }
function rList(){
  const all=rAll(), st0=all.map(rStatus), n=k=>st0.filter(x=>k.includes(x)).length;
  const nc=n(["confirm","protest"]), ne=n(["enter","changed"]), nd=n(["done","skip"]);
  let h=`<div class="rhead"><h2>Results</h2><span class="mute">${esc(((st.brand||{}).event)||((st.draw||{}).name)||"")}</span></div>
    <div class="rtally"><div><b class="c-bl">${nc}</b><span>To confirm</span></div><div><b class="c-am">${ne}</b><span>To enter in LiveHeats</span></div><div><b class="c-gr">${nd}</b><span>Done</span></div></div>`;
  if(rCanAct()) h+=`<div class="rseg" role="tablist" aria-label="Show">${[["all","Everything"],["confirm","Confirm"],["enter","LiveHeats entry"]].map(([k,t])=>
    `<button role="tab" aria-selected="${rFilter===k}" class="${rFilter===k?"on":""}" onclick="rSetFilter('${k}')">${t}</button>`).join("")}</div>`;
  const todo=rTodo();
  if(rFilter==="enter"&&n(["confirm","protest"])) h+=`<p class="mute rnote">${n(["confirm"])?`${n(["confirm"])} race${n(["confirm"])>1?"s are":" is"} still being confirmed – ${n(["confirm"])>1?"they appear":"it appears"} here as soon as ${n(["confirm"])>1?"they're":"it's"} confirmed. `:""}${n(["protest"])?`${n(["protest"])} under protest – shown once decided.`:""}</p>`;
  h+=`<div class="rlab">To do · oldest first</div>`;
  h+=todo.length?todo.map(rRow).join(""):`<div class="card rempty">${all.length?"Nothing to do here ✓":"No races yet – results show here after FINISH."}</div>`;
  const done=all.filter(r=>["done","skip"].includes(rStatus(r)));
  h+=`<button class="rdone" onclick="rDoneOpen=!rDoneOpen;lastKey='';render()"><span><svg aria-hidden="true" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="var(--green)" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><path d="M5 12.5l4.5 4.5L19 7.5"/></svg>Done – ${done.length} race${done.length===1?"":"s"}</span><span class="mute">${rDoneOpen?"Hide ▾":"Show ▸"}</span></button>`;
  if(rDoneOpen){ h+=done.map(rRow).join("");
    h+=`<div class="row"><a class="btn" href="/history.csv" style="text-decoration:none">Download all results (CSV for Excel)</a></div>`; }
  return h; }
function rSteps(s){ const c=s==="confirm"||s==="protest"?1:s==="enter"||s==="changed"?2:3;
  const dot=(i,t)=>`<span class="rst2 ${c>i?"dn":c===i?"on":""}"><i>${c>i?"✓":i}</i>${t}</span>`;
  return `<div class="rsteps">${dot(1,"Confirm")}<span class="rsl ${c>1?"dn":""}"></span>${dot(2,"LiveHeats")}</div>`; }
function rDetail(race){
  const r0=rAll().find(x=>x.race===race); if(!r0) return `<div class="card"><p class="mute">That race isn't in today's results any more.</p></div>`;
  const r=rRec(r0), s=rStatus(r0), f=r.flags||{}, live=rLive(r0), act=rCanAct()&&st.official!==false;
  const todo=rTodo(), pos=todo.findIndex(x=>x.race===race);
  let h=`<div class="rdh"><div class="rdtop"><button class="rback" onclick="rView=null;lastKey='';render()">‹ Results</button><span class="mute">${pos>=0?`${pos+1} of ${todo.length} to do`:""}</span></div>
    <h2>Race ${r.race}${r.heat?` · Heat ${esc(r.heat.no)}`:""}</h2><div class="mute">${r.heat?esc(r.heat.div)+" · "+esc(r.heat.round)+" · ":r.event?esc(r.event)+" · ":""}finished ${esc(rTime(r0))||"just now"}</div>${(()=>{ const c=r.cond||((hist||[]).find(x=>x.race===r.race)||{}).cond; return c&&!isBasic()?`<div class="mute rcond">${esc(condLine(c))}</div>`:""; })()}${rSteps(s)}</div>`;
  // why it's waiting
  if(s==="protest"){ const p=f.protest;
    h+=`<div class="rban am"><b>Under protest</b><div>${p.lanes&&p.lanes.length?p.lanes.map(x=>"Lane "+x+(crewOf(r.heat,x)?" ("+esc(crewOf(r.heat,x))+")":"")).join(", "):"Whole race"}${p.reason?" – "+esc(p.reason):""}</div>
      ${p.note?`<div>${esc(p.note)}</div>`:""}<div class="mute">Lodged ${esc(p.at)} · marked by ${esc(p.by)}</div>
      ${act?`<div class="row"><button class="btn pri" onclick="rProtestEnd(${r.race},'dismissed')">Dismissed – confirm as it is</button><button class="btn" onclick="rProtestEnd(${r.race},'upheld')">Upheld – result changes</button><button class="btn sm" onclick="rProtest(${r.race})">Edit</button></div>`:""}</div>`; }
  if(s==="changed") h+=`<div class="rban rd"><b>Changed after it was entered</b><div>LiveHeats still has the old result. Update it there, then tap Entered again.</div></div>`;
  if(s==="skip") h+=`<div class="rban gy"><b>Not needed in LiveHeats</b><div>${f.skip.why?esc(f.skip.why)+" · ":""}${esc(f.skip.by)} ${esc(f.skip.at)}</div>${act?`<div class="row"><button class="btn" onclick="rSkip(${r.race},false)">Put it back on the list</button></div>`:""}</div>`;
  const later=act&&s!=="done"&&s!=="skip"?`<div class="rsec"><button class="btn" onclick="rMoveOn(${r.race},'Race ${r.race} left for later')">Later</button>${s!=="protest"?`<button class="btn amb" onclick="rProtest(${r.race})">Protest…</button>`:""}<button class="btn ghost" onclick="rSkip(${r.race},true)">Not needed</button></div>`:"";
  if(s==="confirm"||s==="protest"){
    const can=live&&act&&!st.confirmed;
    let w="";
    if(live&&Object.keys(r.changes||{}).length) w+=`<div class="warn">ADJUSTED BY OFFICIALS</div>`;
    if(ranked(r).filter(x=>x.tooClose).length) w+=`<div class="warn">Finish under 0.010 s apart – judges to review before confirming places.</div>`;
    w=oddHtml(r,f,can,act)+w;
    h+=w+`<div class="card rtab">${resultsTable(r,can)}</div>`;
    h+=can?`<p class="mute rnote">Tap a crew to accept a missed press, change a place, DQ or DNF.</p>`
      :live?"":`<p class="mute rnote">This race can't be changed here any more (the next race has been SET). If a place is wrong, fix it in LiveHeats and note it.</p>`;
    if(act&&s==="confirm") h+=`<div class="ract"><button class="btn pri big rbig" onclick="rConfirm(${r.race})">Confirm results</button>${later}</div>`;
    else if(act) h+=`<div class="ract">${later}</div>`;
    if(can){ h+=`<details class="rmore"><summary>More – race note, undo all</summary><div class="row"><button class="btn" onclick="openNote(${r.race})">${f.note?"Edit race note":"Add race note"}</button><button class="btn" onclick="askYes('Undo every change made to this race?',()=>cmd('clear'),'Yes, undo all')">Undo ALL changes</button></div></details>`; }
  } else {
    // enter in LiveHeats (or read it back once done)
    const ties=drawList(r), dq=f.dq||{};
    const rows=(r.rows||[]).slice().sort(rBy==="lane"?(a,b)=>a.lane-b.lane:(a,b)=>(a.place||99)-(b.place||99)||a.lane-b.lane);
    const calls=f.calls||{};
    const out=x=>{ const c=calls[String(x.lane)]; if(c==="dnf") return "DNF"; if(c==="dq") return "DQ";
      return x.place?(ties.includes(x.lane)?"=":"")+x.place:x.status==="DQ"?"DQ":x.status==="DNF"?"DNF":x.status==="INCOMPLETE"?(c==="fine"?"Judges: OK":"DNF?"):"–"; };
    h+=`<div class="rcop"><b>${s==="done"?"In LiveHeats":"Type these into LiveHeats"}</b><span>${[["place","By place"],["lane","By lane"]].map(([k,t])=>`<button class="btn sm ${rBy===k?"pri":""}" onclick="rBy='${k}';try{localStorage.setItem('irb_entby','${k}')}catch(e){};lastKey='';render()">${t}</button>`).join("")}<button class="btn sm" onclick="rCopy(${r.race})">Copy all</button></span></div>`;
    h+=`<div class="card rtab rent"><div class="ren hd"><span>Place</span><span>Lane</span><span>Crew</span><span>Time</span></div>${rows.map(x=>`<div class="ren ${x.place?"":"out"}"><b>${esc(out(x))}</b><span>${x.lane}</span><span class="rc">${esc(crewOf(r.heat,x.lane)||"–")}${!x.place&&dq[String(x.lane)]?`<small>${esc(dq[String(x.lane)])}</small>`:""}</span><span>${x.place&&x.t_us!=null?ft(x.t_us):""}</span></div>`).join("")}</div>`;
    if((r.rows||[]).some(x=>!x.place&&x.status==="INCOMPLETE")) h+=`<p class="mute rnote">"DNF?" = not every leg was recorded. Check with the finish judges before entering.</p>`;
    if(f.note) h+=`<p class="rnote"><b>Race note:</b> ${esc(f.note)}</p>`;
    const lh=st.draw?`<a class="btn" href="https://liveheats.com/events/${esc(st.draw.id)}" target="_blank" rel="noopener" style="text-decoration:none">Open LiveHeats</a>`:"";
    if(act&&(s==="enter"||s==="changed")){
      const nx=rNext(r.race);
      h+=`<div class="ract"><button class="btn green big rbig" onclick="rEntered(${r.race})">✓ Entered in LiveHeats</button>${later}<div class="rsec">${lh}${live&&st.confirmed?`<button class="btn ghost" onclick="rReopen(${r.race})">Reopen to change</button>`:""}</div></div>`;
      if(nx) h+=`<button class="rnext" onclick="rGo(${nx})"><span class="mute">NEXT</span><span>Race ${nx} · ${(()=>{ const z=rAll().find(x=>x.race===nx); return z?rHeat(z)+" – "+({confirm:"to confirm",protest:"under protest",enter:"to enter",changed:"update LiveHeats"}[rStatus(z)]||""):""; })()}</span><span>›</span></button>`;
    } else if(act&&s==="done") h+=`<div class="ract"><div class="rsec"><button class="btn" onclick="rEnteredUndo(${r.race})">Not entered after all</button>${lh}</div></div>`;
  }
  if((f.log||[]).length) h+=`<details class="rmore"><summary>History of this race (${f.log.length})</summary>${f.log.map(x=>`<div class="log">${esc(x[0])} ${esc(x[1])}: ${esc(x[2])}</div>`).join("")}</details>`;
  return h; }
async function rConfirm(race,sure){
  const z=rAll().find(x=>x.race===race), zr=z&&rRec(z), odd=zr?oddLanes(zr,zr.flags):[];
  if(odd.length&&!sure){ askYes(`Lane ${odd.map(o=>o.lane).join(", ")} ${odd.length>1?"aren't":"isn't"} answered yet (presses don't match). Confirm anyway?`,()=>rConfirm(race,true),"Confirm anyway"); return; }
  const r=await post("/api/confirm",{race:race,who:myName()||"?"}); if(r&&r!=="ok"){ toast(r); return; }
  histAt=0; await loadHist();
  if(rFilter==="confirm"){ rMoveOn(race,`Race ${race} confirmed`); return; }
  rView=race; lastKey=""; render(); toast(`Race ${race} confirmed – now enter it in LiveHeats`); }
async function rReopen(race){ await post("/api/confirm",{race:race,undo:true,who:myName()||"?"}); histAt=0; await loadHist(); rView=race; lastKey=""; render(); }
async function rEntered(race){ if(entBusy) return; entBusy=true;
  try{ await post("/api/entered",{race:race}); histAt=0; await loadHist(); } finally{ entBusy=false; }
  rMoveOn(race,`Race ${race} entered`);
  showUndo(`Race ${race} ticked off as entered in LiveHeats`,null,()=>rEnteredUndo(race)); }
async function rEnteredUndo(race){ await post("/api/entered",{race:race,undo:true}); histAt=0; await loadHist(); rView=race; lastKey=""; render(); }
function rSkip(race,on){
  if(!on){ post("/api/rflag",{race:race,skip:false,who:myName()||"?"}).then(async()=>{ histAt=0; await loadHist(); rView=race; lastKey=""; render(); }); return; }
  $("sheetin").innerHTML=`<h2>Race ${race} not needed in LiveHeats?</h2><p class="mute">Takes it off the to-do list – for example a recalled or stopped race that's being re-run, or one someone else has entered. You can put it back from Done.</p>
    <div class="rchips">${["Re-run","Recalled","Already entered","Practice","Other"].map(x=>`<button class="chipb" onclick="this.parentNode.querySelectorAll('.chipb').forEach(b=>b.classList.remove('on'));this.classList.add('on')">${x}</button>`).join("")}</div>
    <div class="row"><button class="btn pri" id="skgo">Not needed</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on");
  $("skgo").onclick=async()=>{ const c=document.querySelector("#sheetin .chipb.on"); closeSheet();
    const r=await post("/api/rflag",{race:race,skip:true,why:c?c.textContent:"",who:myName()||"?"}); if(r!=="ok"){ toast(r); return; }
    histAt=0; await loadHist(); rMoveOn(race,`Race ${race} – not needed`); }; }
function rProtest(race){
  const r=rRec(rAll().find(x=>x.race===race)||{}), p=((r.flags||{}).protest)||{lanes:[],reason:"",note:""};
  const lanes=(r.rows||[]).map(x=>x.lane).sort((a,b)=>a-b);
  $("sheetin").innerHTML=`<h2>Race ${race} under protest</h2><p class="mute">It stays on the to-do list with an amber PROTEST tag, so everyone knows why it isn't in LiveHeats yet. Team managers see it on their page.</p>
    <b>Which crew?</b><div class="rchips" id="plns"><button class="chipb ${p.lanes.length?"":"on"}" data-l="0">Whole race</button>${lanes.map(l=>`<button class="chipb ${p.lanes.includes(l)?"on":""}" data-l="${l}">Lane ${l}${crewOf(r.heat,l)?" – "+esc(crewOf(r.heat,l)):""}</button>`).join("")}</div>
    <b>Reason</b><div class="rchips" id="prsn">${["Crossed course","False start","Patient pick-up","Equipment","Interference","Other"].map(x=>`<button class="chipb ${p.reason===x?"on":""}">${x}</button>`).join("")}</div>
    <label for="pnote"><b>Note (optional)</b></label><input type="text" id="pnote" value="${esc(p.note||"")}" placeholder="e.g. lodged by Kirra team manager">
    <div class="row"><button class="btn pri amb2" id="prgo">Mark under protest</button><button class="btn" onclick="closeSheet()">Cancel</button></div>
    <p class="mute" style="font-size:14px">When it's decided: <b>Dismissed</b> confirms the race as it is. <b>Upheld</b> means the result changes. Both stay in the race's history.</p>`;
  $("sheet").classList.add("on");
  $("plns").onclick=e=>{ const b=e.target.closest(".chipb"); if(!b) return; const all=$("plns").querySelector('[data-l="0"]');
    if(b===all){ $("plns").querySelectorAll(".chipb").forEach(x=>x.classList.remove("on")); all.classList.add("on"); }
    else { b.classList.toggle("on"); all.classList.toggle("on",!$("plns").querySelector('.chipb.on:not([data-l="0"])')); } };
  $("prsn").onclick=e=>{ const b=e.target.closest(".chipb"); if(!b) return; $("prsn").querySelectorAll(".chipb").forEach(x=>x.classList.remove("on")); b.classList.add("on"); };
  $("prgo").onclick=async()=>{ const ls=[...$("plns").querySelectorAll('.chipb.on')].map(b=>+b.dataset.l).filter(Boolean), rs=$("prsn").querySelector(".chipb.on");
    const res=await post("/api/rflag",{race:race,protest:{lanes:ls,reason:rs?rs.textContent:"",note:$("pnote").value},who:myName()||"?"}); closeSheet();
    if(res!=="ok"){ toast(res); return; } histAt=0; await loadHist(); rMoveOn(race,`Race ${race} marked under protest`); }; }
async function rProtestEnd(race,outcome){
  await post("/api/rflag",{race:race,protest:null,outcome:outcome,who:myName()||"?"});
  const r0=rAll().find(x=>x.race===race), live=r0&&rLive(r0);
  if(outcome==="dismissed"){ await post("/api/confirm",{race:race,who:myName()||"?"}); histAt=0; await loadHist(); rView=race; lastKey=""; render(); toast(`Protest dismissed – Race ${race} confirmed`); return; }
  if(live){ if(st.confirmed) await post("/api/confirm",{race:race,undo:true,who:myName()||"?"}); histAt=0; await loadHist(); rView=race; lastKey=""; render(); toast("Protest upheld – tap the crew to change their result, then Confirm"); return; }
  await post("/api/note",{race:race,text:"Protest upheld – result changed in LiveHeats",who:myName()||"?"});
  await post("/api/confirm",{race:race,who:myName()||"?"}); histAt=0; await loadHist(); rView=race; lastKey=""; render();
  toast("Protest upheld – change the places in LiveHeats when you enter it",5000); }
function rCopy(race){ const r=rRec(rAll().find(x=>x.race===race)||{}), ties=drawList(r);
  const rows=(r.rows||[]).slice().sort((a,b)=>(a.place||99)-(b.place||99)||a.lane-b.lane);
  const t=`Race ${race}${r.heat?" – "+heatLabel(r.heat):""}\n`+rows.map(x=>`${x.place?(ties.includes(x.lane)?"=":"")+x.place:x.status}\tLane ${x.lane}\t${crewOf(r.heat,x.lane)||""}\t${x.place&&x.t_us!=null?ft(x.t_us):""}`).join("\n");
  const done=()=>toast("Copied – paste it where you need it");
  try{ if(navigator.clipboard&&window.isSecureContext){ navigator.clipboard.writeText(t).then(done); return; } }catch(e){}
  const a=document.createElement("textarea"); a.value=t; a.style.cssText="position:fixed;left:-9999px"; document.body.appendChild(a); a.select();
  try{ document.execCommand("copy"); done(); }catch(e){ toast("Couldn't copy on this device"); } a.remove(); }
function renderHistory(){
  if(!st) return;
  const wide=innerWidth>=1100;
  if(rView!=null&&!rAll().some(x=>x.race===rView)) rView=null;
  if(wide){ const pick=rView!=null?rView:((rTodo()[0]||{}).race);
    $("history").innerHTML=`<div class="rsplit"><div class="rcol">${rList()}</div><div class="rcol rdet">${pick!=null?rDetail(pick):`<div class="card rempty">Pick a race on the left.</div>`}</div></div>`; }
  else $("history").innerHTML=rView!=null?`<div class="rdet">${rDetail(rView)}</div>`:rList();
  if(st.state==="DONE") document.querySelectorAll("#history tr.tap").forEach(tr=>tr.onclick=()=>openSheet(+tr.dataset.lane));
}
// ---------- club codes: team managers unlock role changes for their own club ----------
let ccOpen=false;
function clubCard(){ const cl=st.clubs||[]; if(!cl.length) return "";
  const log=(st.role_log||[]).slice(-8).reverse();
  return `<div class="card"><h2>Club codes</h2><p class="mute">Team managers need their club's code to set Driver, Crew and Patient – only for their own club, and only until patients are sent. New codes each event.</p>
    <div class="row" style="margin-top:0"><button class="btn pri" onclick="printCodes()">Print club codes</button><button class="btn" onclick="ccOpen=!ccOpen;lastKey='';render()">${ccOpen?"Hide":"Show"} codes</button></div>
    ${ccOpen?cl.map(c=>`<div class="ccrow"><span class="cn">${esc(c.club)}${c.coaches?`<span class="mute" style="font-weight:500"> · ${c.coaches} unlocked</span>`:""}</span><span class="cc">${esc(c.code)}</span>
      <button class="btn sm" onclick="newCode(this.dataset.c)" data-c="${esc(c.club)}">New code</button></div>`).join(""):""}
    ${log.length?`<h3 style="margin:12px 0 4px">Role changes</h3>${log.map(x=>`<div class="ps" style="padding:3px 0;border-bottom:1px solid #eee"><b>${esc(x.t)}</b> ${esc(x.person)} (${esc(x.crew)}): ${esc(x.old)} → <b>${esc(x.new)}</b> <span class="mute">· ${esc(x.who)}</span></div>`).join("")}`:""}</div>`; }
function newCode(c){ askYes(`New code for ${c}? Their team managers will need to unlock again with the new code.`,async()=>{ await post("/api/club_codes",{new_code:c}); ccOpen=true; },"Yes, new code",false); }
function printCodes(){ let p=$("printcard"); if(!p){ p=document.createElement("div"); p.id="printcard"; document.body.appendChild(p); }
  const b=st.brand||{}, url=(st.join||{}).url||"";
  p.innerHTML=`<div class="guide"><div class="cslips">${(st.clubs||[]).map(c=>`<div class="cslip"><p><b>${esc(b.club||"IRB Racing")}${b.event?" · "+esc(b.event):""}</b> – team manager code</p>
    <h3>${esc(c.club)}</h3><div class="big">${esc(c.code)}</div>
    <p>1. Join the ${esc((st.join||{}).ssid||"timing")} Wi-Fi and open ${esc(url)}</p><p>2. Team Manager › ${esc(c.club)} › Unlock changes › enter this code</p>
    <p>Lets you set Driver, Crew and Patient for ${esc(c.club)}'s crews until their patients are sent. Keep it to your team managers.</p></div>`).join("")}</div></div>`;
  try{ window.print(); }catch(e){ toast("Printing isn't available here"); } }
// ---------- officials: request, approve, close event ----------
const LV=["starter","marshal","admin"];
function pinCard(){
  const role=st.role;
  if(role==="master"&&st.access) return officialsCard()+joinCard();
  if(role!=="viewer") return `<div class="card"><h2>This device: ${ROLE_NAME[role]}${st.me?" · "+esc(st.me.name):""}</h2>
    <p class="mute">Approved by the timing desk for today. Access ends when the timing desk closes the event.</p>
    <div class="row"><button class="btn" onclick="lockDevice()">Log out</button></div></div>`;
  return `<div class="card"><h2>View only</h2><div class="row"><button class="btn pri" onclick="openRequest()">Officials – ask for access</button></div></div>`;
}
let offOpen=false;
function officialsCard(){
  const a=st.access, n={starter:0,marshal:0,admin:0,master:0};
  a.officials.forEach(o=>n[o.role]=(n[o.role]||0)+1);
  let h=`<div class="card"><h2>Officials${a.requests.length?` <span class="badge">${a.requests.length}</span>`:""}</h2>`;
  for(const r of a.requests) h+=`<div class="req"><div><b style="font-size:20px">${esc(r.name)}</b><span class="code">${esc(r.code)}</span>
      <div class="mute">Check the code on their phone matches · asked ${r.mins?r.mins+" min ago":"just now"}${r.usual?" · usually "+ROLE_NAME[r.usual]:""}</div></div>
    <div class="row" style="margin-top:8px">${LV.map(l=>`<button class="btn ${r.usual===l?"pri":""}" onclick="approve('${r.id}','${l}')">${ROLE_NAME[l]}</button>`).join("")}
      <button class="btn red" onclick="offDo({decline:'${r.id}'},'Declined')">Decline</button></div>
    <label style="display:flex;gap:8px;align-items:center;margin-top:6px"><input type="checkbox" id="rem_${r.id}" ${r.usual?"checked":""} style="width:auto"> Remember ${esc(r.name)} for next time</label></div>`;
  if(!a.requests.length) h+=`<p class="mute" style="margin-top:0">Officials scan the join card and tap <b>Officials</b>. Requests show here.</p>`;
  h+=`<p style="font-weight:800;margin:10px 0 4px">${LV.map(l=>ROLE_NAME[l]+" "+n[l]).join(" · ")}${n.master?" · Timing desk phone "+n.master:""}</p>`;
  if(n.starter>2) h+=`<p class="warn">${n.starter} Starters approved – usually one plus a backup. Check this is right.</p>`;
  const fold=a.officials.length>3&&!offOpen;
  if(a.officials.length>3) h+=`<button class="btn sm" style="margin:2px 0 6px" onclick="offOpen=!offOpen;lastKey='';render()">${offOpen?"Hide the list ▾":"Show all "+a.officials.length+" officials ▸"}</button>`;
  if(!fold) for(const o of a.officials) h+=`<div class="ofrow"><span class="nm">${esc(o.name)}${o.regular?" ★":""}</span><span class="chip ${o.role==="starter"?"now":"next"}">${ROLE_NAME[o.role]}</span>
    <span class="mute ofs"><span class="dot ${o.mins>=2?"off":""}"></span>${o.mins<2?"<span class='ofc'>connected</span>":"not seen "+(o.mins>=60?Math.floor(o.mins/60)+" h":o.mins+" min")}</span>
    <button class="btn sm" onclick="offSheet('${o.id}')">Change</button></div>`;
  if(a.officials.length) h+=`<div class="row"><button class="btn red" onclick="askClose()">Close event</button></div>`;
  h+=`</div>`;
  return h;
}
async function offDo(d,ok){ try{ const j=await (await fetch("/api/officials",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(d)})).json();
  toast(j.result==="ok"?ok:j.result); }catch(e){ toast("No link to the timing Pi"); } lastKey=""; }
function approve(id,l){ const c=$("rem_"+id); offDo({approve:id,role:l,remember:!!(c&&c.checked)},"Approved as "+ROLE_NAME[l]); }
function offSheet(id){ const o=st.access.officials.find(x=>x.id===id); if(!o) return;
  $("sheetin").innerHTML=`<h2>${esc(o.name)}</h2><p class="mute">Now: ${ROLE_NAME[o.role]}. Changes take effect on their phone straight away.</p>
    ${o.role==="master"?"":`<div class="row">${LV.map(l=>`<button class="btn ${o.role===l?"pri":""}" onclick="closeSheet();offDo({set_role:'${id}',role:'${l}'},'Changed to ${ROLE_NAME[l]}')">${ROLE_NAME[l]}</button>`).join("")}</div>
    <label style="display:flex;gap:8px;align-items:center;margin-top:10px"><input type="checkbox" ${o.regular?"checked":""} style="width:auto" onchange="offDo({remember:'${id}',on:this.checked},this.checked?'Remembered':'Forgotten')"> Remember for next time</label>`}
    <div class="row"><button class="btn red" onclick="closeSheet();offDo({remove:'${id}'},'Removed')">Remove access</button><button class="btn" onclick="closeSheet()">Close</button></div>`;
  $("sheet").classList.add("on"); }
function askClose(){
  const q=st.queue_n||0;
  $("sheetin").innerHTML=`<h2>Close the event?</h2><p>Everyone's access ends now – ${st.access.officials.length} official${st.access.officials.length===1?"":"s"}. Remembered names are kept for next time.</p>
    ${q?`<p class="warn">${q} race${q===1?" is":"s are"} not ticked off as entered in LiveHeats yet (Results tab).</p>`:""}
    <p class="mute">Results are saved on the Pi. A USB backup is made after every race if a stick with an IRB_backup folder is plugged in.</p>
    <div class="row"><button class="btn red" onclick="closeSheet();offDo({close:true},'Event closed – all access removed')">Yes, close the event</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on"); }
// ---------- QR codes ----------
const qrCache={};
function qrSvg(text,px){ const k=text+"|"+px; if(qrCache[k]) return qrCache[k];
  const q=qrcode(0,"M"); q.addData(text,"Byte"); q.make(); const n=q.getModuleCount(), m=3; let d="";
  for(let r=0;r<n;r++) for(let c=0;c<n;c++) if(q.isDark(r,c)) d+=`M${c+m} ${r+m}h1v1h-1z`;
  return qrCache[k]=`<svg viewBox="0 0 ${n+2*m} ${n+2*m}" width="${px}" height="${px}" shape-rendering="crispEdges" role="img"><rect width="${n+2*m}" height="${n+2*m}" fill="#fff"/><path d="${d}" fill="#000"/></svg>`; }
function wifiText(j){ const e=s=>String(s).replace(/([\\;,:"])/g,"\\$1"); return `WIFI:T:${j.pass?"WPA":"nopass"};S:${e(j.ssid)};${j.pass?"P:"+e(j.pass)+";":""};`; }
function joinCodes(px){ const j=st.join||{}; let h=`<div class="qrs">`;
  if(j.ssid) h+=`<div>1. Wi-Fi${qrSvg(wifiText(j),px)}<div class="mute">${esc(j.ssid)}</div></div>`;
  return h+`<div>${j.ssid?"2. ":""}${isBasic()?"Results":"IRB Racing App"}${qrSvg(j.url,px)}<div class="mute">${esc(j.url)}</div></div></div>`; }
let joinOpen=false;
// ================= venue and conditions (Full mode) =================
function compass(d){ return d==null?"":["N","NNE","NE","ENE","E","ESE","SE","SSE","S","SSW","SW","WSW","W","WNW","NW","NNW"][Math.round(((d%360)+360)%360/22.5)%16]; }
function wxWord(c){ if(c==null) return ""; if(c===0) return "Clear"; if(c<=2) return "Partly cloudy"; if(c===3) return "Cloudy"; if(c<=48) return "Fog";
  if(c<=57) return "Drizzle"; if(c<=67) return "Rain"; if(c<=77) return "Snow"; if(c<=82) return "Showers"; if(c<=86) return "Snow showers"; return "Thunderstorm"; }
function hm(ms){ const d=new Date(ms); return String(d.getHours()).padStart(2,"0")+":"+String(d.getMinutes()).padStart(2,"0"); }
function r1(x){ return x==null?"–":(Math.round(x*10)/10).toString(); }
function gpsText(g){ g=g||{}; return g.state==="none"?"No GPS":g.state==="nofix"?`GPS searching${g.sats!=null?" · "+g.sats+" satellites":""}`
  :`GPS ${g.state==="3d"?"fix":"2D fix"} · ${g.sats!=null?g.sats+" satellites · ":""}±${g.acc} m`; }
function uvWord(u){ u=Math.round(u); return u<=2?"Low":u<=5?"Moderate":u<=7?"High":u<=10?"Very high":"Extreme"; }
function uvText(u){ return `UV ${Math.round(u)} ${uvWord(u)}`; }
function stripHtml(){ const s=st&&st.strip; if(!s) return ""; const t=s.tide, nt=t&&t.next;
  const parts=[t?`Tide ${t.h!=null?r1(t.h)+" m ":""}${t.state}`:"", nt?`${nt.type.toLowerCase()} ${hm(nt.t)}`:"", s.uv!=null?uvText(s.uv):""].filter(Boolean);
  return parts.length?`<div class="bstrip">${esc(parts.join(" · "))}</div>`:""; }
function venueLine(L){ const v=L.venue; if(!v) return `<span class="mute">No venue chosen</span>`;
  return `<b>${esc(v.name)}</b>${L.how==="auto"?` <span class="mute">(GPS)</span>`:""}`; }
function condLine(c){ if(!c) return ""; const nt=c.next_tide;
  return [c.venue,c.wind!=null?`wind ${Math.round(c.wind)} km/h ${compass(c.wind_dir)}`:"",c.swell!=null?`swell ${r1(c.swell)} m`:"",c.water!=null?`water ${Math.round(c.water)}°`:"",c.uv!=null&&c.uv>=0.5?`UV ${Math.round(c.uv)}`:"",
    c.tide_state?`tide ${c.tide_h!=null?r1(c.tide_h)+" m ":""}${c.tide_state}${nt?" ("+nt.type.toLowerCase()+" "+hm(nt.t)+")":""}`:""].filter(Boolean).join(" · ")+(c.old?" · forecast was old":""); }
function nextTides(w){ const now=Date.now(); return (w&&w.tides||[]).filter(t=>t.t>now-30*60000).slice(0,3); }
let wxOpen=false;
function wxCard(inFolder){
  const L=st.loc; if(!L||isBasic()) return "";
  if(inFolder&&!L.venue&&!L.newspot&&!(L.wx&&L.wx.now)) return "";
  const w=L.wx, n=(w&&w.now)||{}, t=nextTides(w), old=w&&Date.now()-w.at>45*60000;
  let h=`<div class="card wxc"><div class="wxtop"><div class="wxv">${venueLine(L)}</div>${inFolder?"":`<button class="btn sm" onclick="venueSheet()">Change</button>`}</div>`;
  if(L.newspot&&st.role==="master") h+=`<div class="wxnew">Not at a saved venue. <button class="btn sm" onclick="hereSave()">Save this spot</button></div>`;
  else if(!L.venues.length&&!inFolder) h+=`<p class="mute" style="margin:6px 0 0">No saved venues yet – the timing desk adds them under System › Venue and weather${L.gps.state==="3d"?", or save this spot":""}.</p>`;
  if(w){
    const tn=L.tide_now;
    const line=[n.wind!=null?`Wind ${Math.round(n.wind)} km/h ${compass(n.wind_dir)}`:"",n.swell!=null?`Swell ${r1(n.swell)} m`:"",n.water!=null?`Water ${Math.round(n.water)}°`:"",
      tn?`Tide ${tn.h!=null?r1(tn.h)+" m ":""}${tn.state}, ${tn.next.type.toLowerCase()} ${hm(tn.next.t)}`:t[0]?`${t[0].type} ${hm(t[0].t)}`:"",
      n.uv!=null&&n.uv>=0.5?uvText(n.uv):""].filter(Boolean).join(" · ");
    h+=`<button class="wxline" onclick="wxOpen=!wxOpen;lastKey='';render()" aria-expanded="${wxOpen}"><span>${esc(line)}</span><span class="wxchev">${wxOpen?"▴":"▾"}</span></button>`;
    if(wxOpen){
      h+=`<div class="wxg">
        <div><span>Air</span><b>${r1(n.air)}°</b><small>${esc(wxWord(n.code))}${n.feels!=null?" · feels "+r1(n.feels)+"°":""}${n.uv_max!=null?" · UV peak "+Math.round(n.uv_max):""}</small></div>
        <div><span>Wind</span><b>${n.wind!=null?Math.round(n.wind)+" km/h":"–"}</b><small>${compass(n.wind_dir)}${n.wind!=null?" · "+Math.round(n.wind/1.852)+" kn":""}${n.gust!=null?" · gusts "+Math.round(n.gust):""}</small></div>
        <div><span>Swell</span><b>${n.swell!=null?r1(n.swell)+" m":"–"}</b><small>${n.swell_per!=null?Math.round(n.swell_per)+" s · ":""}${compass(n.swell_dir)}</small></div>
        <div><span>Water</span><b>${n.water!=null?r1(n.water)+"°":"–"}</b><small>${n.sunset?"sunset "+hm(n.sunset):""}</small></div></div>`;
      if(t.length) h+=`<div class="tides">${t.map(x=>`<span><b>${x.type}</b> ${hm(x.t)} <small>${r1(x.h)} m</small></span>`).join("")}</div>`;
    }
    h+=`<p class="mute wxft">${old||L.wx_msg?"⚠ "+esc(L.wx_msg||"Not updated recently")+" · ":""}Forecast ${hm(w.at)} – check conditions on the beach${wxOpen?(w.tide_src==="model"?" · tide times approximate":w.tide_station?" · tides: "+esc(w.tide_station):""):""}</p>`;
  } else if(L.venue||L.fix) h+=`<p class="mute" style="margin:6px 0 0">${esc(L.wx_msg||"Weather and tides show once the kit has internet.")}</p>`;
  return h+`</div>`;
}
async function pickVenue(id){ const r=await post("/api/loc",{venue:id}); if(r==="ok"){ closeSheet(); toast("Venue set"); } }
function venueSheet(){
  const L=st.loc||{venues:[]}, d=Object.fromEntries((L.near||[]).map(x=>[x.id,x.d]));
  const list=L.venues.slice().sort((a,b)=>(d[a.id]??1e12)-(d[b.id]??1e12)||a.name.localeCompare(b.name));
  $("sheetin").innerHTML=`<h2>Today's venue</h2>
    ${list.length?list.map(v=>`<button class="btn ${L.venue&&L.venue.id===v.id?"pri":""}" style="width:100%;justify-content:space-between;margin-bottom:6px" onclick="pickVenue('${v.id}')">
      <span>${esc(v.name)}</span><small>${d[v.id]!=null?(d[v.id]>=1000?(d[v.id]/1000).toFixed(1)+" km":d[v.id]+" m")+" away":""}</small></button>`).join("")
      :`<p>No saved venues yet.</p>`}
    <div class="row">${L.gps.state==="3d"&&L.how!=="auto"?`<button class="btn" onclick="post('/api/loc',{gps:true}).then(()=>{closeSheet();toast('GPS will choose')})">Let GPS choose</button>`:""}
    ${st.role==="master"?`<button class="btn" onclick="closeSheet();venueEdit()">Add a venue</button>`:""}<button class="btn" onclick="closeSheet()">Close</button></div>`;
  $("sheet").classList.add("on");
}
/* global L */
// ---------- venue map: tap or drag the pin, search an address, paste a Google Maps link; street or satellite ----------
let vMap=null, vPin=null, vRing=null, vLayers={}, vTileOk=0, vTileBad=0, lfLoad=null;
function leafletLoad(){ if(window.L&&window.L.map) return Promise.resolve(); if(lfLoad) return lfLoad;
  lfLoad=new Promise((ok,bad)=>{ const c=document.createElement("link"); c.rel="stylesheet"; c.href="/leaflet.css"; document.head.appendChild(c);
    const j=document.createElement("script"); j.src="/leaflet.js"; j.onload=()=>ok(); j.onerror=()=>{ lfLoad=null; bad(); }; document.head.appendChild(j); });
  return lfLoad; }
function vMapGone(){ if(vMap){ try{ vMap.remove(); }catch(e){} } vMap=vPin=vRing=null; vLayers={}; }
function vSatLayers(){ const k=encodeURIComponent(st.sat_key||""), u=x=>`https://static-map-tiles-api.arcgis.com/arcgis/rest/services/static-basemap-tiles-service/v1/arcgis/${x}/static/tile/{z}/{y}/{x}?token=${k}`;
  const o={tileSize:512,zoomOffset:-1,maxZoom:20,maxNativeZoom:19};
  return L.layerGroup([L.tileLayer(u("imagery"),Object.assign({attribution:'Powered by <a href="https://www.esri.com" target="_blank" rel="noopener">Esri</a> | Esri, Maxar, Earthstar Geographics, and the GIS User Community'},o)),
    L.tileLayer(u("imagery/labels"),o)]); }
function vBase(which){ if(!vMap) return;
  if(which==="sat"&&!st.sat_key){ vSatAsk(); return; }
  Object.values(vLayers).forEach(l=>{ if(l) vMap.removeLayer(l); });
  if(!vLayers[which]) vLayers[which]=which==="sat"?vSatLayers():L.tileLayer("https://tile.openstreetmap.org/{z}/{x}/{y}.png",{maxZoom:19,attribution:'© <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener">OpenStreetMap</a> contributors'});
  vLayers[which].addTo(vMap); (vLayers[which].eachLayer?vLayers[which]:L.layerGroup([vLayers[which]])).eachLayer(l=>{ l.on("tileload",()=>{vTileOk++; vNet();}); l.on("tileerror",()=>{vTileBad++; vNet();}); });
  $("vstreet").classList.toggle("pri",which!=="sat"); $("vsat").classList.toggle("pri",which==="sat");
  try{ localStorage.setItem("irb_map",which); }catch(e){} }
function vNet(){ const t=$("vmaptip"); if(!t) return;
  t.innerHTML=vTileBad>3&&!vTileOk?`<span class="bad">No internet for the map pictures</span> – search, a Google Maps link, GPS or typing the numbers still work.`
    :`Tap the map to drop the pin, or drag it. The circle is where GPS picks this venue.`; }
function vSatAsk(){ $("vres").innerHTML=`<div class="vbox"><b>Satellite view needs a free ArcGIS key</b>
  <p class="mute" style="margin:4px 0">One-off: make a free ArcGIS Location Platform account (location.arcgis.com) › Developer credentials › New API key, tick <i>Static basemap tiles</i>, and paste the key here. The free tier is plenty, and with pay-as-you-go left off it can't charge you.</p>
  <div class="row" style="margin:0"><input type="text" id="vsk" autocomplete="off" placeholder="Paste the key" style="flex:1"><button class="btn pri" onclick="vSatSave()">Save</button></div></div>`; }
async function vSatSave(){ const k=$("vsk").value.trim(); if(!k) return; const r=await post("/api/loc",{keys:{arcgis:k}}); if(r!=="ok"){ toast(r); return; }
  await poll(); $("vres").innerHTML=""; if(vLayers.sat&&vMap) vMap.removeLayer(vLayers.sat); delete vLayers.sat; vBase("sat"); }
function vSet(lat,lon,zoom,from){ lat=+(+lat).toFixed(6); lon=+(+lon).toFixed(6); if(!isFinite(lat)||!isFinite(lon)||Math.abs(lat)>90||Math.abs(lon)>180) return;
  if(from!=="typed"){ $("vlat").value=lat; $("vlon").value=lon; }
  if(!vMap) return; const p=[lat,lon], r=Math.max(100,+$("vrad").value||2000);
  if(!vPin){ vPin=L.marker(p,{draggable:true,icon:L.divIcon({className:"vpin",html:"<div></div>",iconSize:[28,28],iconAnchor:[14,28]})}).addTo(vMap);
    vPin.on("dragend",()=>{ const q=vPin.getLatLng(); vSet(q.lat,q.lng,null,"drag"); }); vRing=L.circle(p,{radius:r,color:"#0a4f99",weight:2,fillOpacity:.08}).addTo(vMap); }
  else { vPin.setLatLng(p); vRing.setLatLng(p); vRing.setRadius(r); }
  if(zoom) vMap.setView(p,zoom); else if(from!=="drag"&&from!=="tap") vMap.panTo(p); }
async function vSearch(){ const q=$("vq").value.trim(); if(!q) return; $("vres").innerHTML=`<p class="mute">Searching…</p>`;
  const r=await fetch("/api/geo",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({q})}).then(x=>x.json()).catch(()=>({result:"No answer from the Pi"}));
  if(r.result!=="ok"){ $("vres").innerHTML=`<p class="bad">${esc(r.result)}</p>`; return; }
  if(!r.places.length){ $("vres").innerHTML=`<p class="mute">Nothing found – try the beach or suburb name.</p>`; return; }
  window.vPlaces=r.places;
  $("vres").innerHTML=r.places.map((x,i)=>`<button class="btn vhit" onclick="vPick(${i})">${esc(x.name)}</button>`).join("")+`<p class="mute" style="font-size:12px;margin:2px 0 0">Search by OpenStreetMap Nominatim</p>`; }
function vPick(i){ const x=(window.vPlaces||[])[i]; if(!x) return; vSet(x.lat,x.lon,16); $("vres").innerHTML="";
  if(!$("vn").value.trim()) $("vn").value=x.name.split(",")[0].slice(0,60); }
let vLinkT=0;
function vLink(){ clearTimeout(vLinkT); vLinkT=setTimeout(async()=>{ const t=$("vlink").value.trim(); if(!t) return; $("vlmsg").textContent="Reading the link…";
  const r=await fetch("/api/geo",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({link:t})}).then(x=>x.json()).catch(()=>({result:"No answer from the Pi"}));
  if(r.result!=="ok"){ $("vlmsg").innerHTML=`<span class="bad">${esc(r.result)}</span>`; return; }
  $("vlmsg").innerHTML=`<span class="ok">Pin moved to ${r.lat.toFixed(5)}, ${r.lon.toFixed(5)}</span>`; vSet(r.lat,r.lon,16);
  if(r.name&&!$("vn").value.trim()) $("vn").value=r.name.split(",")[0].slice(0,60); },400); }
function venueEdit(id){
  const L0=st.loc, v=(L0.venues||[]).find(x=>x.id===id)||{name:"",lat:"",lon:"",radius:2000}, f=L0.fix;
  vMapGone(); vTileOk=vTileBad=0;
  $("sheetin").innerHTML=`<h2>${id?"Edit venue":"Add a venue"}</h2>
    <label>Name<input id="vn" value="${esc(v.name)}" placeholder="North Kirra SLSC"></label>
    <div class="row" style="margin:0 0 6px"><input type="text" id="vq" placeholder="Search a beach, club or address" style="flex:1" onkeydown="if(event.key==='Enter')vSearch()"><button class="btn" onclick="vSearch()">Search</button></div>
    <div id="vres"></div>
    <div class="vmapw"><div id="vmap"><p class="mute" style="padding:12px">Loading the map…</p></div>
      <div class="vmapsw"><button class="btn sm" id="vstreet" onclick="vBase('street')">Map</button><button class="btn sm" id="vsat" onclick="vBase('sat')">Satellite</button></div></div>
    <p class="mute" id="vmaptip" style="font-size:13px;margin:4px 0 8px">Tap the map to drop the pin, or drag it. The circle is where GPS picks this venue.</p>
    <label>Or paste a Google Maps link <span class="mute">(drop a pin › Share › Copy link)</span><input type="text" id="vlink" placeholder="https://maps.app.goo.gl/…" oninput="vLink()"></label>
    <p id="vlmsg" class="mute" style="font-size:13px;margin:2px 0 6px"></p>
    <div class="row" style="margin:0"><label style="flex:1">Latitude<input id="vlat" inputmode="decimal" value="${v.lat}" placeholder="-28.1667"></label>
    <label style="flex:1">Longitude<input id="vlon" inputmode="decimal" value="${v.lon}" placeholder="153.5250"></label></div>
    <label>Radius (m) – GPS picks this venue within this distance<input id="vrad" inputmode="numeric" value="${v.radius}"></label>
    <div class="row">${f?`<button class="btn" onclick="vSet(${f.lat.toFixed(6)},${f.lon.toFixed(6)},16)">Use GPS position</button>`:""}
    <button class="btn pri" id="vsave">Save</button>${id?`<button class="btn red" data-n="${esc(v.name)}" onclick="askYes('Delete '+this.dataset.n+'?',()=>post('/api/loc',{delete:'${id}'}).then(closeSheet),'Delete')">Delete</button>`:""}<button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="vmsg"></p>`;
  $("sheet").classList.add("on");
  const typed=()=>{ const a=parseFloat($("vlat").value), b=parseFloat($("vlon").value); if(isFinite(a)&&isFinite(b)) vSet(a,b,null,"typed"); };
  $("vlat").addEventListener("input",()=>{ const m=$("vlat").value.match(/(-?\d+(?:\.\d+)?)\s*[, ]\s*(-?\d+(?:\.\d+)?)/); if(m){ $("vlat").value=m[1]; $("vlon").value=m[2]; } typed(); });
  $("vlon").addEventListener("input",typed);
  $("vrad").addEventListener("input",()=>{ if(vRing) vRing.setRadius(Math.max(100,+$("vrad").value||2000)); });
  $("vsave").onclick=async()=>{ const r=await post("/api/loc",{save:{id:id||"",name:$("vn").value,lat:$("vlat").value,lon:$("vlon").value,radius:$("vrad").value}});
    if(r!=="ok"){ $("vmsg").textContent=r; return; } closeSheet(); toast("Venue saved"); };
  leafletLoad().then(()=>{ if(!$("vmap")) return; $("vmap").innerHTML="";
    const cur=(L0.venues||[]).find(x=>x.id===L0.venue), has=v.lat!==""&&v.lon!=="";
    const c=has?[v.lat,v.lon]:f?[f.lat,f.lon]:cur?[cur.lat,cur.lon]:[-25.6,134.4];
    vMap=L.map("vmap",{zoomControl:true}).setView(c,has?15:f||cur?13:4);
    vMap.attributionControl.setPrefix('<a href="https://leafletjs.com" target="_blank" rel="noopener">Leaflet</a>');
    let pref="street"; try{ pref=localStorage.getItem("irb_map")||"street"; }catch(e){}
    vBase(pref==="sat"&&st.sat_key?"sat":"street");
    vMap.on("click",e=>vSet(e.latlng.lat,e.latlng.lng,null,"tap"));
    if(has) vSet(v.lat,v.lon,null,"typed");
    setTimeout(()=>{ if(vMap) vMap.invalidateSize(); },250);
  }).catch(()=>{ if($("vmap")) $("vmap").innerHTML=`<p class="bad" style="padding:12px">The map didn't load – search, a link or the numbers still work.</p>`; });
}
function satKey(){ const k=(st.loc||{}).keys||{};
  $("sheetin").innerHTML=`<h2>Satellite map key (optional)</h2>
    <p class="mute">The venue map shows streets for free. For satellite view: make a free ArcGIS Location Platform account (location.arcgis.com) › Developer credentials › New API key, tick <i>Static basemap tiles</i>, and paste the key here. The free tier is plenty, and with pay-as-you-go left off it can't charge you.</p>
    <label>ArcGIS API key ${k.arcgis?"<span class='ok'>(set)</span>":""}<input id="ks" autocomplete="off" placeholder="${k.arcgis?"leave blank to keep":"paste the key"}"></label>
    <div class="row"><button class="btn pri" id="kssave">Save</button>${k.arcgis?`<button class="btn" onclick="post('/api/loc',{keys:{arcgis:''}}).then(closeSheet)">Remove</button>`:""}<button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on");
  $("kssave").onclick=async()=>{ const t=$("ks").value.trim(); if(!t){ closeSheet(); return; } const r=await post("/api/loc",{keys:{arcgis:t}}); if(r==="ok"){ closeSheet(); toast("Key saved"); } }; }
function tideKey(){
  const k=(st.loc||{}).keys||{};
  $("sheetin").innerHTML=`<h2>Tide times key (optional)</h2>
    <p class="mute">Without a key, tide times come from the Open-Meteo sea-level forecast (approximate). A WorldTides key (worldtides.info, low-cost) gives proper tide times.</p>
    <label>WorldTides API key ${k.worldtides?"<span class='ok'>(set)</span>":""}<input id="kt" autocomplete="off" placeholder="${k.worldtides?"leave blank to keep":"paste the key"}"></label>
    <div class="row"><button class="btn pri" id="ksave">Save</button>${k.worldtides?`<button class="btn" onclick="post('/api/loc',{keys:{worldtides:''}}).then(closeSheet)">Remove</button>`:""}<button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on");
  $("ksave").onclick=async()=>{ const t=$("kt").value.trim(); if(!t){ closeSheet(); return; } const r=await post("/api/loc",{keys:{worldtides:t}}); if(r==="ok"){ closeSheet(); toast("Key saved"); } };
}
function locRows(master){
  const L=st.loc, row=(n,v,b)=>`<div class="srow"><div class="sn">${n}</div><div class="ss">${v}</div><div class="sb">${b||""}</div></div>`;
  let h=row("Venue today",venueLine(L)+(L.how==="auto"?"":`<br><span class="mute">${L.gps.state==="3d"?"Chosen by an official – GPS takes over again tomorrow":"Remembered until it's changed"}</span>`),`<button class="btn" onclick="venueSheet()">Change</button>`);
  if(master) h+=row("Saved venues",L.venues.length?L.venues.map(v=>`<div style="display:flex;justify-content:space-between;gap:8px;align-items:center;margin:2px 0"><span>${esc(v.name)} <span class="mute">${v.lat.toFixed(4)}, ${v.lon.toFixed(4)} · ${v.radius>=1000?(v.radius/1000)+" km":v.radius+" m"}</span></span><button class="btn sm" onclick="venueEdit('${v.id}')">Edit</button></div>`).join(""):`<span class="mute">None yet</span>`,
      `<button class="btn" onclick="venueEdit()">Add</button>${L.gps.state==="3d"?`<button class="btn" onclick="hereSave()">Save this spot</button>`:""}`);
  h+=row("Weather and tides",L.wx?`Forecast ${hm(L.wx.at)}${L.wx.for?" for "+esc(L.wx.for):""}${L.wx_msg?` <span class="mute">– ${esc(L.wx_msg)}</span>`:""}<br>${L.wx.tide_src==="worldtides"
        ?`Tide times from WorldTides${L.wx.tide_station?" – "+esc(L.wx.tide_station)+" station":" (model – no station within 50 km)"}, saved to ${new Date(L.wx.tides_until).toLocaleDateString([], {weekday:"short",day:"numeric",month:"short"})}`
        :`<span class="mute">Tide times approximate${L.keys.worldtides?"":" – add a WorldTides key for proper tide times"}</span>`}${L.tide_msg?`<br><span class="bad">${esc(L.tide_msg)}</span>`:""}${L.keys.worldtides?`<br><span class="mute">WorldTides credits used by this kit: ${L.tide_calls} (about 1 per venue every 5 days)</span>`:""}`
      :`<span class="mute">${esc(L.wx_msg||"Needs internet and a venue")}</span>`,
      `<button class="btn" onclick="post('/api/loc',{refresh:true}).then(()=>toast('Refreshing…'))">Refresh</button>`);
  return h;
}
function hereSave(){ const f=st.loc.fix; $("sheetin").innerHTML=`<h2>Save this spot</h2><p class="mute">GPS: ${f?f.lat.toFixed(5)+", "+f.lon.toFixed(5)+" (±"+f.acc+" m)":"no fix"}</p><label>Venue name<input id="hn" placeholder="North Kirra SLSC"></label>
  <div class="row"><button class="btn pri" id="hgo">Save</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="hmsg"></p>`; $("sheet").classList.add("on");
  $("hgo").onclick=async()=>{ const r=await post("/api/loc",{here:$("hn").value}); if(r!=="ok"){ $("hmsg").textContent=r; return; } closeSheet(); toast("Venue saved"); }; }
function joinCard(){
  const j=st.join||{};
  if(racedToday()&&!joinOpen) return `<div class="card"><div class="row" style="margin:0;align-items:center;justify-content:space-between"><h2 style="margin:0">Join card</h2>
    <button class="btn sm" onclick="joinOpen=true;lastKey='';render()">Show QR codes</button></div></div>`;
  return `<div class="card"><h2>Join card</h2>
    ${j.ssid||st.role==="master"?"":`<p class="warn" style="margin-top:0">Ask the timing desk to add the Wi-Fi for the Wi-Fi code.</p>`}
    ${joinCodes(st.role==="master"?130:180)}<div class="row"><button class="btn pri" onclick="downloadCard()">Download</button><button class="btn" onclick="printCard()">Print</button>${racedToday()?`<button class="btn" onclick="joinOpen=false;lastKey='';render()">Hide</button>`:""}</div></div>`; }
function cardCanvas(){
  const j=st.join||{}, codes=(j.ssid?[["1. Wi-Fi",wifiText(j),j.ssid]]:[]).concat([[(j.ssid?"2. ":"")+(isBasic()?"Results":"IRB Racing App"),j.url,j.url]]);
  const W=codes.length*560+80, c=document.createElement("canvas"); c.width=W; c.height=760; const x=c.getContext("2d");
  x.fillStyle="#fff"; x.fillRect(0,0,W,760); x.fillStyle="#000"; x.textAlign="center";
  x.font="bold 54px sans-serif"; x.fillText(((st.brand||{}).club||"IRB Racing").slice(0,40),W/2,80);
  codes.forEach(([lab,txt,sub],i)=>{ const q=qrcode(0,"M"); q.addData(txt,"Byte"); q.make(); const n=q.getModuleCount(), s=Math.floor(460/n), ox=80+i*560+(480-n*s)/2, oy=150;
    for(let r=0;r<n;r++) for(let cc=0;cc<n;cc++) if(q.isDark(r,cc)) x.fillRect(ox+cc*s,oy+r*s,s,s);
    x.font="bold 40px sans-serif"; x.fillText(lab,80+i*560+240,135); x.font="28px sans-serif"; x.fillText(sub.length>34?sub.slice(0,34)+"…":sub,80+i*560+240,700); });
  return c; }
function downloadCard(){ try{ const a=document.createElement("a"); a.href=cardCanvas().toDataURL("image/png"); a.download="IRB-join-card.png"; document.body.appendChild(a); a.click(); a.remove(); }
  catch(e){ toast("Couldn't save the picture on this device"); } }
function printCard(){ let p=$("printcard"); if(!p){ p=document.createElement("div"); p.id="printcard"; document.body.appendChild(p); }
  const ttl=esc((st.brand||{}).club||"IRB Racing");
  p.innerHTML=`<div class="pc"><h1>${ttl}</h1>${joinCodes(260)}</div><div class="pc" style="margin-top:8mm"><h1>${ttl}</h1>${joinCodes(260)}</div>`;
  try{ window.print(); }catch(e){ toast("Printing isn't available here"); } }
function boardQr(){ const j=st&&st.join; if(!j||!j.url) return "";
  return `<div class="bqr">${j.ssid?`<div>${qrSvg(wifiText(j),120)}1. Wi-Fi</div>`:""}<div>${qrSvg(j.url,120)}${j.ssid?"2. ":""}Results on<br>your phone</div></div>`; }
// ---------- home screen for phones that aren't officials ----------
let wasWaiting=false;
function homeTitle(){ const b=(st&&st.brand)||{};
  return `<div class="htitle">${b.logo?`<img src="/logo?v=${b.logo}" alt="">`:""}<h1>${esc(b.club||"IRB Racing")}</h1>${b.event?`<div class="mute">${esc(b.event)}</div>`:b.club?`<div class="mute">IRB Racing</div>`:""}</div>`; }
function renderHome(){
  const me=st.me||{};
  if(me.code){ $("race").innerHTML=`<div class="home"><h1>Waiting for the timing desk</h1><div class="card" style="text-align:center">
      <p style="margin:0">Show this code to the timing desk</p><div class="bigcode">${esc(me.code)}</div><p class="mute" style="margin:0">${esc(me.name)} · your screen opens as soon as you're approved</p></div>
      <button class="btn" onclick="lockDevice()">Cancel request</button></div>`; return; }
  $("race").innerHTML=`<div class="home">${homeTitle()}
    ${st.claimable?`<button class="hbtn pri" id="claimbtn" onclick="openClaim()">Set up the timing desk<small>New kit – no timing desk PIN yet. Choose one and this device runs the day</small></button>`:""}
    <a class="hbtn ${st.claimable?"":"pri"}" href="#team" onclick="tmView='club'">Team Manager<small>Your club's heats, lanes and results · the program · all results</small></a>
    <a class="hbtn" href="#board">Results<small>Live results and the next heat – for a screen or your phone</small></a>
    <button class="hbtn" onclick="openRequest()">Officials<small>Starter, Marshal, Admin – ask the timing desk for access</small></button>
    <p style="text-align:center;margin-top:14px"><a href="#fix">Something not working? Troubleshooting</a></p></div>`;
}
function openRequest(){
  $("sheetin").innerHTML=`<h2>Officials</h2><p class="mute">Type your name and tap Request access. A code shows on your phone – show it at the timing desk.</p>
    <input type="text" id="rqname" value="${esc(myName())}" placeholder="Your name" autocomplete="name">
    <div class="row"><button class="btn pri" id="rqgo">Request access</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="mute" id="rqmsg"></p>
    <p class="mute" style="font-size:14px;margin-bottom:0">Running the timing desk? <a href="#" onclick="openUnlock();return false">Use the timing desk PIN</a></p>`;
  $("sheet").classList.add("on"); $("rqname").focus();
  $("rqgo").onclick=async()=>{ const n=$("rqname").value.trim(); try{ const j=await (await fetch("/api/request",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({name:n})})).json();
    if(j.result!=="ok"){ $("rqmsg").textContent=j.result; return; } setMyName(n); closeSheet(); location.hash=""; if(st){ st.me={name:n,code:j.code}; } wasWaiting=true; lastKey=""; render(); }
    catch(e){ $("rqmsg").textContent="No link to the timing Pi"; } };
}
function openClaim(){
  $("sheetin").innerHTML=`<h2>Set up the timing desk</h2><p class="mute">Choose a 4–8 digit PIN. This device becomes the timing desk. Anyone else who needs the timing desk will need this PIN – write it down.</p>
    <input type="text" id="clname" value="${esc(myName())}" placeholder="Your name" autocomplete="name">
    <input type="password" id="clpin" inputmode="numeric" autocomplete="new-password" placeholder="New PIN" style="margin-top:8px">
    <input type="password" id="clpin2" inputmode="numeric" autocomplete="new-password" placeholder="Same PIN again" style="margin-top:8px">
    <div class="row"><button class="btn pri" id="clgo">Set PIN and start</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="mute" id="clmsg"></p>`;
  $("sheet").classList.add("on"); $("clname").focus();
  $("clgo").onclick=async()=>{ const a=$("clpin").value.trim(), b=$("clpin2").value.trim(), n=$("clname").value.trim();
    if(!/^\d{4,8}$/.test(a)){ $("clmsg").textContent="Use 4 to 8 digits"; return; }
    if(a!==b){ $("clmsg").textContent="The two PINs don't match"; return; }
    try{ const j=await (await fetch("/api/claim",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({pin:a,name:n||"Timing desk"})})).json();
      if(j.result==="ok"){ if(n) setMyName(n); closeSheet(); toast("PIN set – you're the timing desk"); tabRole=""; justLogged=true; }
      else $("clmsg").textContent=j.result; }catch(e){ $("clmsg").textContent="No link to the timing Pi"; } };
}
function openUnlock(){
  $("sheetin").innerHTML=`<h2>Timing desk PIN</h2><p class="mute">For the person running the timing desk. Everyone else: use Officials and ask the timing desk.</p>
    <input type="password" id="pinin" inputmode="numeric" autocomplete="off" placeholder="PIN">
    <div class="row"><button class="btn pri" id="pingo">Log in</button><button class="btn" onclick="closeSheet()">Close</button></div><p class="mute" id="pinmsg"></p>
    <p class="mute" style="font-size:14px;margin-bottom:0">Forgot it? The kit owner's PIN also works. Or between races, hold FINISH and GO on the timing box together for 15 seconds (3 beeps) – that clears the PIN so you can set a new one.</p>`;
  $("sheet").classList.add("on"); $("pinin").focus();
  $("pingo").onclick=async()=>{ try{ const j=await (await fetch("/api/unlock",{method:"POST",headers:{"Content-Type":"application/json"},
      body:JSON.stringify({pin:$("pinin").value})})).json();
    if(j.result==="ok"){ closeSheet(); toast("Logged in as "+ROLE_NAME[j.role]); tabRole=""; justLogged=true; } else $("pinmsg").textContent=j.result; }catch(e){ $("pinmsg").textContent="No link to the timing Pi"; } };
}
async function lockDevice(){ await post("/api/lock",{}); wasWaiting=false; if(st) st.me=null; toast(st&&st.role!=="viewer"?"Logged out":"Request cancelled"); tabRole=""; location.hash=""; lastKey=""; render(); }
// the button test says which lanes are racing: ask when that differs from the lanes in use
function lanesAsk(){ const lt=st&&st.last_test;
  if(!lt||lt.date!==st.today||!lt.top||lt.lanes_ok||st.test||!st.lanes_cmd||st.role!=="master") return null;
  const n=st.lanes.length; return lt.top===n?null:{top:lt.top,n:n}; }
function lanesAskHtml(){ const a=lanesAsk(); if(!a) return "";
  const rng=(x,y)=>x===y?"Lane "+x:"Lanes "+x+"–"+y, busy=st.state==="ARMED"||st.state==="RACING";
  return a.top<a.n?`<div class="warn">${rng(a.top+1,a.n)} didn't respond in the button test – not racing today, or a broken button?
      <div class="row"><button class="btn sm pri" ${busy?"disabled":""} onclick="setLanes(${a.top})">Not racing – use ${a.top} lane${a.top>1?"s":""}</button><button class="btn sm" ${busy?"disabled":""} onclick="cmd('test on')">Test again</button><button class="btn sm" onclick="post('/api/lanes',{keep:true})">Keep ${a.n}</button></div></div>`
    :`<div class="warn">${rng(a.n+1,a.top)} ${a.top-a.n>1?"were":"was"} pressed in the button test – race ${a.top} lanes today?
      <div class="row"><button class="btn sm pri" ${busy?"disabled":""} onclick="setLanes(${a.top})">Yes, use ${a.top} lanes</button><button class="btn sm" onclick="post('/api/lanes',{keep:true})">No, keep ${a.n}</button></div></div>`; }
function testProblems(){ const lt=st.last_test||{missing:[],clash:[]}, n=lt.missing.length+(lt.clash||[]).length; return n+" problem"+(n===1?"":"s"); }
let ltOpen=false;
// ---------- button test: full screen while it runs, so the tiles are big enough to see from the box ----------
let testMin=false, fsKey="", fsCounts={};
function drawTestFS(){
  let el=$("testfs"); if(!el){ el=document.createElement("div"); el.id="testfs"; document.body.appendChild(el); }
  const can=st&&st.test&&["master","admin","starter"].includes(st.role)&&!document.body.classList.contains("board");
  if(!st||!st.test){ testMin=false; fsCounts={}; }
  const k=JSON.stringify([can,testMin,can&&[st.test_seen,st.test_count,st.test_clash,st.test_last,st.lanes,st.connected,st.learn]]);
  if(k===fsKey) return; fsKey=k;
  if(!can){ el.className=""; el.innerHTML=""; return; }
  if(testMin){ el.className="mini"; el.innerHTML=`<button class="btn pri" onclick="testMin=false;fsKey='';drawTestFS()">${st.learn!=null?"Setting lane order":"Button test running"} – full screen</button>`; return; }
  el.className="on"; el.innerHTML=testCard(true);
  const cnt=st.test_count||{};
  el.querySelectorAll(".tests div").forEach(d=>{ const n=d.dataset.t; if((cnt[n]||0)>(fsCounts[n]||0)) d.classList.add("flash"); });
  fsCounts=Object.assign({},cnt);
}
function testCard(fs){
  if(st.test&&st.learn!=null) return orderCard(fs);
  const xtra=(st.test_seen||[]).filter(x=>/^Lane \d+$/.test(x)&&!st.lanes.includes(+x.slice(5))).sort((a,b)=>a.slice(5)-b.slice(5));
  const need=st.lanes.map(l=>"Lane "+l).concat(xtra,["SET","GO","FINISH"],(st.estop||{}).req?["E-STOP"]:[]);
  if(st.test){
    const seen=st.test_seen||[], left=need.filter(x=>!seen.includes(x));
    const cnt=st.test_count||{}, cl=st.test_clash||[];
    const bad=new Set(cl.filter(c=>c.status==="fault").flatMap(c=>[c.a,c.b]));
    const sus=new Set(cl.filter(c=>c.status!=="fault").flatMap(c=>[c.a,c.b]));
    const ms=c=>(c.ms<1?"under 1":c.ms)+" ms apart";
    let clashTxt="";
    for(const c of cl.filter(c=>c.status==="fault"))
      clashTxt+=`<div class="bad-warn">Fault: ${esc(c.a)} and ${esc(c.b)} went off together ${c.times} times (${ms(c)}).
        Likely a short or crossed wires between them. Fix it, then end this test and start a new one.</div>`;
    for(const c of cl.filter(c=>c.status!=="fault")){
      const left=[c.a,c.b].filter(x=>!c.clean.includes(x));
      clashTxt+=`<div class="warn">Check: ${esc(c.a)} and ${esc(c.b)} went off together (${ms(c)}). It may have been two people pressing at once.
        Press ${left.map(esc).join(" and ")} on ${left.length>1?"their":"its"} own – if ${left.length>1?"both work":"it works"} separately, this clears.</div>`;
    }
    return `<div class="card confirm ${fs?"tfs":""}"><div class="tfh"><h2>Button test running</h2>${fs?`<button class="btn" onclick="testMin=true;fsKey='';drawTestFS()">Minimise</button>`:""}</div>${clashTxt}${!st.connected?`<div class="bad-warn">Timing box not connected</div>`:""}<p class="mute">Press each button (hold FINISH for 1 second)${(st.estop||{}).req?", then press the emergency stop and twist it to release":""}. A box flashes every time its button is pressed, so you can check each button is wired to the right lane. Nothing will start.</p>
      <div class="lastpress">${st.test_last?"Last pressed: "+esc(st.test_last):"Press a button…"}</div>
      <div class="tests">${need.map(x=>`<div data-t="${esc(x)}" class="${bad.has(x)?"clash":sus.has(x)?"sus":seen.includes(x)?"ok":""}">${seen.includes(x)?"✓ ":""}${esc(x)}${cnt[x]?`<small>×${cnt[x]}</small>`:""}</div>`).join("")}</div>
      <p>${left.length?left.length+" still to press.":bad.size?"All buttons respond, but there is a wiring fault above.":sus.size?"All buttons respond – finish the check above.":"All buttons work."}</p>
      <div class="row"><button class="btn ${left.length?"":"pri"} ${fs?"tend":""}" onclick="cmd('test off')">End test</button>${fs?"":`<button class="btn" onclick="testMin=false;fsKey='';drawTestFS()">Full screen</button>`}</div></div>`;
  }
  const lt=st.last_test, today=lt&&lt.date===st.today;
  return `<div class="card"><h2>Button test</h2><p class="mute">Every morning before racing – the only way to find a broken FINISH cable.</p>
    ${lt?(()=>{ const bad=lt.missing.length||(lt.clash||[]).length;
      return `<p class="${today&&!bad?"ok":"bad"}" style="margin-bottom:4px">${today?"Today":esc(lt.date)} ${esc(lt.at)} – ${bad?testProblems():"all buttons worked"}${today?"":" (not today)"}
        ${bad?`<button class="btn sm" style="margin-left:6px" onclick="ltOpen=!ltOpen;lastKey='';render()">${ltOpen?"Hide":"Show"}</button>`:""}</p>
      ${bad&&ltOpen?`<ul class="mute" style="margin:0 0 6px;padding-left:20px">${lt.missing.map(x=>`<li>${esc(x)} – no press seen</li>`).join("")}${(lt.clash||[]).map(x=>`<li>${esc(x)} – went off together</li>`).join("")}</ul>`:""}`; })():`<p class="bad">Not done yet.</p>`}
    <div class="row"><button class="btn pri" ${st.state==="IDLE"||st.state==="DONE"?"":"disabled"} onclick="cmd('test on')">Start button test</button></div></div>`;
}
let prevCounts={};
let sysView="today", updBusy=false;
async function updDo(d,ok){ updBusy=true; lastKey=""; render();
  try{ const j=await (await fetch("/api/update",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(d)})).json();
    if(j.result==="ok"){ toast(ok); if(d.install||d.rollback) restartWait(); } else toast(j.result); }
  catch(e){ toast("No link to the timing Pi"); }
  updBusy=false; lastKey=""; render(); }
function askUpdate(){ $("sheetin").innerHTML=`<h2>Update to v${esc(st.update.latest)}?</h2><p>The app downloads the new version, keeps a copy of this one, and restarts in a few seconds. Phones reconnect by themselves.</p>
  <div class="row"><button class="btn pri" onclick="closeSheet();updDo({install:true},'Updating – restarting…')">Yes, update now</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`; $("sheet").classList.add("on"); }
function askRollback(){ $("sheetin").innerHTML=`<h2>Go back to the previous version?</h2><p>Only if the new version has a problem. The app restarts in a few seconds.</p>
  <div class="row"><button class="btn red" onclick="closeSheet();updDo({rollback:true},'Going back – restarting…')">Yes, go back</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`; $("sheet").classList.add("on"); }
function restartWait(){ const was=st.app; let n=0;
  try{ sessionStorage.setItem("irb_back",JSON.stringify({tab:tab,sys:sysPage||"upd",was:was})); }catch(e){}   // come back here after the restart
  const iv=setInterval(async()=>{ n++;
    try{ const s=await (await fetch("/api/state",{cache:"no-store"})).json(); if(s.app!==was||n>40){ clearInterval(iv); location.reload(); } }catch(e){} },1000); }
function backAfterRestart(ok){
  let b=null; try{ b=JSON.parse(sessionStorage.getItem("irb_back")||"null"); sessionStorage.removeItem("irb_back"); }catch(e){}
  if(!b||!ok.includes(b.tab)) return false;
  sysView=b.sys||"setup"; goTab(b.tab);
  setTimeout(()=>toast(st.app!==b.was?`Done – now running v${st.app} ✓`:`Still on v${st.app} – the update didn't finish. Try again, or see Troubleshooting.`,8000),300);
  return true; }
const a_ssid=()=>(($("wssid")||{}).value??((st.access||{}).net||{}).ssid)||"", a_pass=()=>(($("wpass")||{}).value??((st.access||{}).net||{}).pass)||"",
  a_addr=()=>(($("waddr")||{}).value??((st.access||{}).net||{}).addr)||"";
// ---------- kit health: battery (12 V LiFePO4), Pi power, Pi temperature, storage – each says what good looks like ----------
let clockOff=null;      // seconds the Pi's clock is ahead (+) or behind (-) this phone
function clockBad(){ return st&&st.now_ms&&(new Date(st.now_ms).getFullYear()<2025||(clockOff!=null&&Math.abs(clockOff)>120)); }
function offWords(sec){ const a=Math.abs(sec); return (a>=172800?Math.round(a/86400)+" days":a>=5400?Math.round(a/3600)+" hours":Math.round(a/60)+" min")+(sec>0?" fast":" slow"); }
function boxWord(c){ return c>=65?["Too hot","bad"]:c>=55?["Hot – shade the box","amb"]:c>=45?["Warm – OK","good"]:["Good","good"]; }
function phoneWord(n){ return n>25?["Crowded","bad"]:n>15?["Busy","amb"]:["Fine","good"]; }
async function clockFix(){ const r=await post("/api/clock_set",{ms:Date.now()}); toast(r==="ok"?"Pi clock set from this phone ✓":r,4000); }
const LFP=[[13.6,100],[13.4,99],[13.3,90],[13.2,70],[13.1,40],[13.0,30],[12.9,20],[12.8,17],[12.5,14],[12.0,9],[11.0,3],[10.0,0]];
function battPct(v){ if(v>=13.6) return 100; for(let i=1;i<LFP.length;i++){ const [a,pa]=LFP[i-1],[b,pb]=LFP[i]; if(v>=b) return Math.round(pb+(v-b)/(a-b)*(pa-pb)); } return 0; }
function battWord(v){ return v>=13.8?["Charging","good"]:v>=13.0?["Good","good"]:v>=12.8?["Charge soon","amb"]:v>=12.4?["Charge now","bad"]:["Swap the battery now","bad"]; }
function voltWord(p){ const v=p.volt; return p.under_volt||v<4.8?["Too low","bad"]:v<4.95?["A bit low – OK","amb"]:["Good","good"]; }
function tempWord(p){ return {ok:["Cool","good"],warm:["Warm – fine","good"],hot:["Hot – shade the box","amb"],crit:["Overheating","bad"]}[p.level]; }
function diskWord(d){ return d.free_gb>=2?["Plenty of room","good"]:d.free_gb>=0.5?["Getting full","amb"]:["Nearly full","bad"]; }
let hxOpen=false;     // the "what's good" lines show for anything not good, or for everything when asked
function hRow(name,val,w,pc,explain){ return `<div class="hrow"><div class="hhd"><span class="hn">${name}</span><span class="hv ${w[1]}">${val}<small>${w[0]}</small></span></div>
  ${pc!=null?`<div class="hbar ${w[1]}"><i style="width:${Math.max(3,Math.min(100,pc))}%"></i></div>`:""}${hxOpen||w[1]!=="good"?`<div class="hx">${explain}</div>`:""}</div>`; }
function healthRows(){ const b=st.batt, p=st.pi_temp, d=st.storage, c=st.batt_cfg||{}; let h="";
  if(b!=null) h+=hRow("Battery",`${b.toFixed(1)} V · about ${battPct(b)}%`,battWord(b),battPct(b),
    `${battUse()}12 V lithium (LiFePO4). Full 13.3–13.6 V · good 13.0 V or more · charge under 12.8 V · swap under 12.4 V. Reads a little lower while the siren and lights are on.${st.batt_old?" <b>Reading is over a minute old.</b>":""}`);
  else if(st.role==="master"&&c.cmd&&!c.on) h+=`<div class="hrow"><div class="hhd"><span class="hn">Battery</span><span class="hv">Off</span></div><div class="hx">Not measured yet – wire the battery divider to GP26, then turn it on under System › Power › Battery reading.</div></div>`;
  if(p&&p.volt!=null) h+=hRow("Pi power supply",`${p.volt.toFixed(2)} V`,voltWord(p),(p.volt-4.5)/(5.25-4.5)*100,
    "Good: 5.0–5.2 V. Under 4.8 V the Pi can slow down or restart – check the 5 V converter and use a thick USB-C cable rated 5 A.");
  const pw=st.pwr; if(pw&&(p||pw.today)) h+=hRow("Power dips",pw.today?`${pw.today} today · last ${esc(pw.last)}`:"None today",pw.d10>=3?["Bad","bad"]:pw.d10?["Check","amb"]:pw.today?["Earlier","amb"]:["Good","good"],null,
    "A dip is when the Pi's 5 V supply drops too low for a moment. A few in a row and the Pi switches off. Usual causes: a power bank or converter that can't keep up, a thin or long USB-C cable, or the power gear getting hot in the sun.");
  if(p) h+=hRow("Pi temperature",`${p.temp.toFixed(0)} °C`,tempWord(p),(p.temp-30)/(90-30)*100,
    `Good: under 65 °C. Shade the box or give it air above ${p.hot.toFixed(0)} °C. The Pi slows down from ${p.crit.toFixed(0)} °C. Hottest today ${p.max!=null?p.max.toFixed(0)+" °C at "+esc(p.max_at):"–"}.`);
  const bx=st.box; if(bx&&bx.temp!=null) h+=hRow("Inside the box",`${bx.temp.toFixed(0)} °C`,boxWord(bx.temp),(bx.temp-15)/(75-15)*100,
    `Measured by the timing box itself (it reads a few degrees above the air). Good under 45 °C. Above 55 °C shade the box – batteries and electronics don't like the heat. Hottest today ${bx.max!=null?bx.max.toFixed(0)+" °C at "+esc(bx.max_at):"–"}.${bx.old?" <b>Reading is over a minute old.</b>":""}`);
  const ph=st.phones; if(ph){ const n=ph.wifi!=null?ph.wifi:ph.app;
    h+=hRow("Phones connected",`${ph.wifi!=null?ph.wifi+" on the hotspot · ":""}${ph.app} using the app`,phoneWord(n),n/30*100,
      "The Pi's built-in hotspot is comfortable with about 15 phones and slows down past 25. If it gets crowded, put the results on a TV instead, or add a USB Wi-Fi adapter or router."); }
  if(st.now_ms){ const bad=clockBad();
    h+=hRow("Clock",new Date(st.now_ms).toLocaleTimeString([], {hour:"2-digit",minute:"2-digit"})+(bad?` · ${clockOff!=null&&Math.abs(clockOff)>120?offWords(clockOff):"wrong date"}`:""),bad?["Wrong","bad"]:["Correct","good"],null,
      `Checked against this ${/Mobi|Android|iPhone/.test(navigator.userAgent)?"phone":"device"} (phones get the time from the mobile network). If the Pi is more than 2 minutes out, race times and dates in the history will be wrong – usually the Pi's clock battery is flat.${bad&&rCanAct()?` <button class="btn sm pri" onclick="clockFix()">Set the Pi's clock from this phone</button>`:""}`); }
  const rs=st.resil; if(rs&&rs.state&&rs.state!=="n/a") h+=hRow("Self-recovery",rs.state==="on"?"On":"Not on",rs.state==="on"?["Good","good"]:["Check","amb"],null,
    rs.state==="on"?`If the timing app stops answering for 90 seconds it restarts itself, and if the whole Pi freezes it reboots itself – phones reconnect on their own and no results are lost. The Pi's logs are kept across restarts, and the Problem report includes them.${rs.msg?" ("+esc(rs.msg)+")":""}`
      :`${esc(rs.msg||"")} – the app can't restart itself if it hangs. Send a Problem report.`);
  if(d) h+=hRow("Storage",`${d.free_gb.toFixed(1)} GB free`,diskWord(d),d.total_gb?100-d.free_gb/d.total_gb*100:null,
    `Of ${d.total_gb.toFixed(0)} GB. A whole carnival's results use less than 5 MB – it's the Pi's own files that fill it.`);
  return h; }
function battUse(){ const u=st.batt_use; if(!u) return "";
  return `<b class="hu">Today: ${u.start_v.toFixed(1)} V (${u.start_pct}%) at ${esc(u.start_at)} → ${st.batt.toFixed(1)} V (${u.pct}%)${u.hours_left!=null?` · about ${u.hours_left<1?Math.round(u.hours_left*60)+" min":u.hours_left.toFixed(1)+" hours"} left at this rate (using about ${u.per_hour}% an hour)`:" · time left shows after about 45 minutes of use"}.</b> `; }
function healthCard(){ const h=healthRows(); return h?`<div class="card"><div class="row" style="margin:0 0 4px;align-items:center;justify-content:space-between"><h2 style="margin:0">Kit health</h2>
  <button class="btn sm" id="hxbtn" onclick="hxOpen=!hxOpen;lastKey='';render()">${hxOpen?"Hide info":"What's good?"}</button></div>${h}</div>`:""; }
let pwPrevHide=false;
function powerWarn(){ const w=st.pwr; if(!w) return ""; let h="";
  if(w.d10) h+=`<div class="${w.d10>=3?"bad-warn":"warn"} pwwarn">Power too low – the Pi's supply dipped ${w.d10===1?"once":w.d10+" times"} in the last 10 minutes (last at ${esc(w.last)}). ${w.d10>=3?"It may switch off – c":"C"}heck the battery and 5 V converter, use a short thick USB-C cable, and keep the power gear out of the sun.</div>`;
  const pv=w.prev;
  if(pv&&!pwPrevHide&&!w.d10) h+=`<div class="warn pwprev">${pv.clean?"Last time":"The Pi switched off suddenly"}${pv.at?" at "+esc(pv.at):""}${pv.today?"":" on "+esc(pv.day)}${pv.dips?` – ${pv.clean?"its power dipped too low "+pv.dips+" times":"after its power dipped too low "+pv.dips+" times"}`:" – it lost power"}. Check the battery, 5 V converter and cable. <button class="btn sm" onclick="pwPrevHide=true;lastKey='';render()">OK</button></div>`;
  return h; }
function tempWarn(){ const p=st.pi_temp, b=st.batt; if(!st.official&&st.role!=="starter") return ""; let h="";
  if(b!=null){ const w=battWord(b); if(w[1]!=="good") h+=`<div class="${b<12.4?"bad-warn":"warn"}">Battery ${b.toFixed(1)} V (about ${battPct(b)}%) – ${w[0].toLowerCase()}${b<12.8?" before the next race":""}.</div>`; }
  if(p){
    if(p.level==="crit") h+=`<div class="bad-warn">Pi overheating – ${p.temp.toFixed(0)} °C${p.throttled?", slowing down to protect itself":""}. Get the box out of the sun or open it up now. Timing keeps going on the timing box.</div>`;
    else if(p.level==="hot") h+=`<div class="warn">Pi is hot – ${p.temp.toFixed(0)} °C${p.since?" since "+esc(p.since):""}. Shade the box or give it some air before it reaches ${p.crit.toFixed(0)} °C.</div>`;
    if(!(st.pwr&&st.pwr.d10)&&(p.under_volt||(p.volt!=null&&p.volt<4.8))) h+=`<div class="warn">The Pi isn't getting enough power${p.volt!=null?" ("+p.volt.toFixed(2)+" V – should be 5.0–5.2 V)":""}. Check its 5 V converter and USB-C cable.</div>`; }
  h+=powerWarn();
  if(st.box&&st.box.temp>=55) h+=`<div class="${st.box.temp>=65?"bad-warn":"warn"}">Inside the timing box is ${st.box.temp.toFixed(0)} °C – shade the box or open it for some air.</div>`;
  if(st.batt_use&&st.batt_use.hours_left!=null&&st.batt_use.hours_left<1.5) h+=`<div class="warn">Battery: about ${st.batt_use.hours_left<1?Math.round(st.batt_use.hours_left*60)+" minutes":st.batt_use.hours_left.toFixed(1)+" hours"} left at this rate – have a charged one ready.</div>`;
  if(st.phones&&(st.phones.wifi!=null?st.phones.wifi:st.phones.app)>25) h+=`<div class="warn">The hotspot is crowded (${st.phones.wifi!=null?st.phones.wifi:st.phones.app} phones) – it may get slow. Put results on a TV or ask spectators to leave the Wi-Fi.</div>`;
  if(clockBad()) h+=`<div class="bad-warn">The Pi's clock is wrong (${clockOff!=null&&Math.abs(clockOff)>120?offWords(clockOff):"wrong date"}) – race times and dates will be off.${rCanAct()?` <button class="btn sm" onclick="clockFix()">Set it from this phone</button>`:""}</div>`;
  if(st.storage&&st.storage.free_gb<0.5) h+=`<div class="warn">The Pi's storage is nearly full (${st.storage.free_gb.toFixed(1)} GB free).</div>`;
  return h; }
function battCalSheet(){ $("sheetin").innerHTML=`<h2>Calibrate the battery reading</h2><p class="mute">Measure the battery with a multimeter at the terminals and type what it shows. The app then reads the same.</p>
  <input type="number" id="bcal" step="0.01" min="5" max="36" inputmode="decimal" placeholder="e.g. 13.28" value="${st.batt!=null?st.batt.toFixed(2):""}">
  <div class="row"><button class="btn pri" id="bcalgo">Save</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on");
  $("bcalgo").onclick=async()=>{ const r=await post("/api/batt",{cal:$("bcal").value}); closeSheet(); toast(r==="ok"?"Battery calibrated":r,4000); }; }
function battSet(on){ const go=async()=>{ const r=await post("/api/batt",{on:on}); toast(r==="ok"?(on?"Battery reading on":"Battery reading off"):r,4000); };
  if(on) askYes("Is the battery divider (100k + 10k) wired to GP26 and the battery − joined to GND?",go,"Yes, turn it on",false); else go(); }
function hireSheet(){
  const open=st.owner&&st.owner.open;
  $("sheetin").innerHTML=`<h2>Reset for the next hire?</h2>
    <p>Today's results, program and race log are saved first (like Start new event). Then the kit is cleared:</p>
    <ul class="helpl"><li>Results, program and LiveHeats draw</li><li>Approved and remembered officials – every phone is logged out, this one too</li>
      <li>Timing desk PIN – the next hirer chooses their own</li><li>Join-card Wi-Fi, club name, event name and logo</li><li>Today's button test – Get started shows again</li></ul>
    <p class="mute">Kept: owner PIN, the kit's hotspot, lanes, emergency stop, battery calibration, updates key and the hire kit list.</p>
    <label style="display:flex;gap:8px;align-items:center;margin:10px 0"><input type="checkbox" id="hrarch" checked style="width:auto"> Hide earlier hires' saved events from the next hirer (kept on the kit in timing_data › hire_archive)</label>
    ${open?"":`<input type="password" id="hrpin" inputmode="numeric" autocomplete="off" placeholder="Owner PIN">`}
    <div class="row"><button class="btn red" id="hrgo">Yes, reset the kit</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="hrmsg"></p>`;
  $("sheet").classList.add("on");
  $("hrgo").onclick=async()=>{ const pin=$("hrpin")?$("hrpin").value:"";
    try{ const j=await (await fetch("/api/hire_reset",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({pin:pin,archive:$("hrarch").checked})})).json();
      if(j.result!=="ok"){ $("hrmsg").textContent=j.result; return; }
      closeSheet(); toast("Kit reset – ready for the next hire",5000); tabRole=""; location.hash=""; setTimeout(()=>location.reload(),1500); }
    catch(e){ $("hrmsg").textContent="No link to the timing Pi"; } };
}
function askNewEvent(){
  const q=st.queue_n||0, unconf=st.state==="DONE"&&st.results&&!st.confirmed&&!st.results.practice;
  $("sheetin").innerHTML=`<h2>Start a new event?</h2>
    ${q?`<p class="bad-warn">${q} race${q===1?" is":"s are"} not ticked off as entered in LiveHeats. Do that first if you still need to.</p>`:""}
    ${unconf?`<p class="warn">The last race isn't confirmed yet.</p>`:""}
    <p>This saves today's results (with a spreadsheet), program and LiveHeats ticks as a saved event, then clears them from every screen. Approved officials are logged out.</p>
    <p class="mute">Kept: Wi-Fi, settings, templates and remembered officials. Race numbers carry on from where they are. Saved events: System › Results and backup › Results to take home.</p>
    <div class="mute">Name for the saved event</div><input type="text" id="evname" value="${esc((st.draw&&st.draw.name)||"")}" placeholder="e.g. Club carnival">
    <label style="display:flex;gap:8px;align-items:center;margin-top:10px"><input type="checkbox" id="evkeep" style="width:auto"> Keep the LiveHeats draw (same event, another day)</label>
    <div class="row"><button class="btn red" id="evgo">Yes, start new event</button><button class="btn" onclick="closeSheet()">Cancel</button></div>`;
  $("sheet").classList.add("on");
  $("evgo").onclick=async()=>{ try{ const j=await (await fetch("/api/new_event",{method:"POST",headers:{"Content-Type":"application/json"},
      body:JSON.stringify({name:$("evname").value,keep_draw:$("evkeep").checked})})).json();
    closeSheet(); if(j.result.startsWith("ok:")){ wizOpen=null; joinDone=false; toast("New event started – the last one is saved as "+j.result.slice(3)); hist=[]; queue=[]; histAt=0; drawData=null; await loadProg(); await loadHist(); }
    else toast(j.result); }catch(e){ toast("No link to the timing Pi"); } lastKey=""; render(); };
}
function brandSheet(){ const b=st.brand||{};
  sheet(`<h2>Club and event</h2><p class="mute">Shown on the Results and Marshalling screens, the home page, the join card and the guides.</p>
    <div class="wform"><input type="text" id="bclub" value="${esc(b.club||"")}" placeholder="Club name" maxlength="40"><input type="text" id="bevent" value="${esc(b.event||"")}" placeholder="Event name" maxlength="40"></div>
    <div class="row" style="align-items:center"><button class="btn pri" onclick="saveBrand();closeSheet()">Save</button>
    <label class="btn">${b.logo?"Change logo":"Add logo"}<input type="file" accept="image/*" style="display:none" onchange="logoPick(this);closeSheet()"></label>
    ${b.logo?`<button class="btn" onclick="brandDo({logo:''},'Logo removed');closeSheet()">Remove logo</button>`:""}<button class="btn" onclick="closeSheet()">Cancel</button></div>`); }
async function ownDo(d,ok){ try{ const j=await (await fetch("/api/owner",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(d)})).json();
  if(j.result==="ok"){ toast(ok); closeSheet(); } else { const m=$("ownmsg"); if(m) m.textContent=j.result; else toast(j.result); } }catch(e){ toast("No link to the timing Pi"); } lastKey=""; }
function ownerSheet(kind){
  sheet(kind==="open"?`<h2>Owner unlock</h2><p class="mute">For the kit owner. Unlocks updates and the kit owner settings for 20 minutes.</p>
      <input type="password" id="ownpin" inputmode="numeric" autocomplete="off" placeholder="Owner PIN"><div class="row"><button class="btn pri" onclick="ownDo({pin:$('ownpin').value},'Unlocked for 20 minutes')">Unlock</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="ownmsg"></p>`
    :`<h2>Owner PIN</h2><p class="mute">With a PIN set, only the owner can install updates, go back a version, change the app address, edit the hire kit list or restart the timing box program. Everything else works as normal, including the timing desk PIN.</p>
      <input type="password" id="ownpin" inputmode="numeric" autocomplete="off" placeholder="4 to 8 digits (empty = lock off)"><div class="row"><button class="btn pri" onclick="ownDo({set_pin:$('ownpin').value},$('ownpin').value?'Owner PIN saved':'Owner lock off')">Save</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="ownmsg"></p>`);
  setTimeout(()=>{ const i=$("ownpin"); if(i) i.focus(); },50); }
async function keyDo(v){ try{ const j=await (await fetch("/api/updkey",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({key:v})})).json();
  if(j.result==="ok"){ toast(v?"Key saved – updates checked":"Key removed"); closeSheet(); } else { const m=$("keymsg"); if(m) m.textContent=j.result; else toast(j.result); } }
  catch(e){ toast("No link to the timing Pi"); } lastKey=""; }
function keySheet(){ sheet(`<h2>Updates key</h2><p class="mute">A read-only GitHub key, so the Pi can download updates from a private repository. Paste it once – it's saved on the Pi and left out of problem reports.</p>
    <input type="password" id="keyin" autocomplete="off" placeholder="github_pat_…"><div class="row"><button class="btn pri" onclick="keyDo($('keyin').value.trim())">Save and test</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="keymsg"></p>`);
  setTimeout(()=>{ const i=$("keyin"); if(i) i.focus(); },50); }
function kitSheet(){ sheet(`<h2>Hire kit list</h2><p class="mute">One item per line. Printed as a checklist with the role guides.</p>
    <textarea id="kittxt" rows="10" style="width:100%">${esc(st.kit||"")}</textarea>
    <div class="row"><button class="btn pri" onclick="ownDo({kit:$('kittxt').value},'Saved')">Save</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="ownmsg"></p>`); }
function packSheet(){ sheet(`<h2>Saved events</h2><p class="mute">Each one saved by Start new event. Download it as a zip – the results open in Excel.</p>
    ${(st.past_events||[]).map(e=>`<div class="ofrow"><span class="nm">${esc(e)}</span><a class="btn sm" href="/event_pack.zip?e=${encodeURIComponent(e)}" download>Download</a></div>`).join("")}
    <div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`); }


// ---------- printed guides: one page per job, plus the hire kit checklist ----------
const GUIDES=[
  ["Timing desk","The Pi's screen, or a phone or tablet with the timing desk PIN. You run the day.",[
    "Switch on the kit. The timing box plugs into the Pi by USB and the app starts by itself in about a minute.",
    "Follow Get started on the Race tab: timing box, club name, how heats are run, Wi-Fi, button test (it sets today's lanes), join card.",
    "Officials scan the join card and tap Officials. Their name and a 3-digit code show under System – check the code on their phone, then tap their job.",
    "Team managers: System › Officials › Club codes › Print club codes. Hand each club its slip at check-in – it lets their team manager set Driver, Crew and Patient for their own crews.",
    "Watch the blue Next bar at the top. It always shows the next thing to do.",
    "After each race, check it on the Results tab and press Confirm results (or let the Admin do it).",
    "End of day: every race ticked on the Results tab, then System › Event setup › Start a new event. That saves everything.",
    "Something wrong? Press ? on any screen for fixes."]],
  ["Starter","SET, GO and FINISH.",[
    "Scan the join card: 1 for the Wi-Fi, 2 for the app. Tap Officials, type your name and show the code to the timing desk.",
    "Every morning, do the button test with the timing desk: press every lane, SET, GO, hold FINISH for 1 second, then press the emergency stop and twist it to release.",
    "Check the heat on your screen matches the crews on the start.",
    "SET arms the race. GO starts the clock. The handheld buttons do the same.",
    "Red messages must be checked before SET.",
    "When every crew is in, press FINISH (it asks twice).",
    "EMERGENCY STOP: push the red button on the timing box. Every light flashes, the siren pulses and every screen shows STOP. Any race running is stopped and must be re-run. Twist the button to release it when it's safe."]],
  ["Marshal","Patients in, patients out.",[
    "Scan the join card: 1 for the Wi-Fi, 2 for the app. Tap Officials, type your name and show the code to the timing desk.",
    "The heat at the top is the next one to marshal.",
    "Tap a crew when its patients arrive. Tap again to undo. Scratch is only for a crew that's out.",
    "When that heat's patients go out on the water, press Patients sent. The screen moves on to the next heat.",
    "Patients report 5 races before their heat. The Marshalling screen on the TV shows who is needed."]],
  ["Admin","Results and LiveHeats.",[
    "Scan the join card: 1 for the Wi-Fi, 2 for the app. Tap Officials, type your name and show the code to the timing desk.",
    "Results tab: each finished race is listed oldest first. Check & confirm it (tap a crew to accept, move, DQ or DNF), then type it into LiveHeats and tap Entered. Later, Protest and Not needed are there too.",
    "When the judges agree, press Confirm results. The screens then show the result as Final.",
    "Results tab: type each confirmed race into LiveHeats, then press Entered.",
    "Program tab: change the running order or add heats when needed."]]];
const PI_DESK=["Timing desk","Your phone or tablet. You run the day – the Pi stays closed in its box.",[
    "Plug in the Pi box and the timing box. Wait about a minute: the timing app and the IRB Timing Wi-Fi start by themselves.",
    "On your phone or tablet: join the IRB Timing Wi-Fi, then open {HS} (or scan the join card).",
    "New kit, or the PIN was cleared: tap Set up the timing desk and choose a 4–8 digit PIN. Write it down – any other timing desk phone needs it.",
    "Otherwise: tap Officials › Use the timing desk PIN. You stay logged in until Start new event.",
    "Follow Get started on the Race tab: timing box, club name, how heats are run, button test (it sets today's lanes), join card.",
    "Officials scan the join card and tap Officials. Their name and a 3-digit code show under System – check the code on their phone, then tap their job.",
    "Team managers: System › Officials › Club codes › Print club codes. Hand each club its slip at check-in – it lets their team manager set Driver, Crew and Patient for their own crews.",
    "Watch the blue Next bar at the top. After each race, check it on the Results tab and press Confirm results (or let the Admin do it).",
    "End of day: every race ticked on the Results tab, System › Event setup › Start a new event, then System › Kit owner › Power › Power off. When the green light stops, switch off at the wall."]];
const PI_PIN=["Timing desk PIN","Getting in – and what to do if it's forgotten.",[
    "The timing desk PIN lets a phone or tablet do everything the Pi's own screen can, so the box never needs opening.",
    "A new kit has no PIN: the first phone to open the app is asked to set one.",
    "Change it: System › Officials › Timing desk PIN. Other timing desk phones then need the new PIN.",
    "Forgot it? The kit owner's PIN also logs in as timing desk – ask the owner.",
    "Or, at the timing box, between races: hold FINISH and GO down together for 15 seconds until it beeps 3 times. The PIN is cleared and timing desk phones are logged out. The next phone to open the app sets a new PIN.",
    "6 wrong PINs in 10 minutes blocks more tries for up to 10 minutes. The owner's PIN and the FINISH + GO reset still work."]];
function guides(){ return st&&st.power&&st.power.pi?[[PI_DESK[0],PI_DESK[1],PI_DESK[2].map(hsFix)]].concat(GUIDES.slice(1),[PI_PIN]):GUIDES; }
function printGuides(){ let p=$("printcard"); if(!p){ p=document.createElement("div"); p.id="printcard"; document.body.appendChild(p); }
  const b=st.brand||{}, top=`<div class="gtop">${b.logo?`<img src="/logo?v=${b.logo}" alt="">`:""}<span>${esc(b.club||"IRB Racing")}${b.event?" · "+esc(b.event):""}</span></div>`;
  p.innerHTML=guides().map(([job,sub,steps])=>`<div class="guide">${top}<h1>${esc(job)}</h1><p class="gsub">${esc(sub)}</p><ol>${steps.map(s=>`<li>${esc(hsFix(s))}</li>`).join("")}</ol>
      <p class="gfoot">Stuck? Ask the timing desk. App address: ${esc((st.join||{}).url||"")}</p></div>`).join("")
    +`<div class="guide">${top}<h1>Hire kit checklist</h1><p class="gsub">Tick each item out, and back in when you pack up.</p>
      <table class="gkit"><tr><th>Item</th><th>Out</th><th>Back</th></tr>${(st.kit||"").split("\n").map(x=>x.trim()).filter(Boolean).map(x=>`<tr><td>${esc(x)}</td><td>☐</td><td>☐</td></tr>`).join("")}</table>
      <h2>Packing up</h2><ol><li>Every race ticked on the Results tab.</li><li>System › Kit owner › Results and backup › Results to take home › Today – save the zip.</li>
      <li>System › Event setup › Start a new event.</li><li>Battery on charge. Everything back in the box.</li></ol></div>`+troublePages(top);
  try{ window.print(); }catch(e){ toast("Printing isn't available here"); } }
// ================= System tab: Ready to race · Screens and QR codes · Event · Kit owner =================
let sysPage=null, sysQ="", sysPages={};
// used by the automatic tests to jump to the folder that holds a setting
function sysFind(n){ for(const [id,p] of Object.entries(sysPages||{})) if(p.h&&p.h.includes('class="sn">'+n)){ sysGo(id); return id; } return null; }   // open the page that holds a setting
function sysGo(p){ sysPage=p; sysQ=""; lastKey=""; render(); try{ window.scrollTo(0,0); }catch(e){} }
// anything wrong anywhere on the kit shows in Ready to race, with the button to fix it. soft = worth knowing, not a problem
function kitIssues(){ const I=[], u=st.update||{}, pu=st.pico_upd||{};
  if(st.power&&st.power.pi&&st.access&&!st.access.master_pin) I.push({label:"Timing desk PIN not set",hint:"The first phone to open the app will be asked to choose one",btn:"Open",act:"sysGo('officials')"});
  if(u.newer) I.push({soft:true,label:"Update ready",hint:"Timing app v"+u.latest,btn:"Open",act:"sysGo('upd')"});
  else if(pu.newer&&st.connected) I.push({soft:true,label:"Update ready",hint:"Timing box program v"+pu.latest,btn:"Open",act:"sysGo('upd')"});
  return I; }
function reqHtml(){ const a=st.access; if(!a||!a.requests.length) return "";
  return a.requests.map(r=>`<div class="req"><div><b style="font-size:20px">${esc(r.name)}</b><span class="code">${esc(r.code)}</span>
      <div class="mute">Wants to join · check the code on their phone matches${r.usual?" · usually "+ROLE_NAME[r.usual]:""}</div></div>
    <div class="row" style="margin-top:8px">${LV.map(l=>`<button class="btn ${r.usual===l?"pri":""}" onclick="approve('${r.id}','${l}')">${ROLE_NAME[l]}</button>`).join("")}
      <button class="btn red" onclick="offDo({decline:'${r.id}'},'Declined')">Decline</button></div>
    <label style="display:flex;gap:8px;align-items:center;margin-top:6px"><input type="checkbox" id="rem_${r.id}" ${r.usual?"checked":""} style="width:auto"> Remember ${esc(r.name)} for next time</label></div>`).join(""); }
function readyCard(master,test){
  const c=dayChecks().filter(x=>master||["Timing box","Emergency stop","Button test","Lane order","Lanes for today"].includes(x.label)), need=c.filter(x=>!x.ok&&!x.opt), iss=master?kitIssues():[], hard=iss.filter(x=>!x.soft), req=master&&st.access?st.access.requests.length:0;
  const n=need.length+hard.length+req, allOk=!n&&!st.test;
  let h=`<div class="card rdy ${allOk?"":"todo"}"><div class="rdyh"><h2>Ready to race</h2><span class="rpill ${allOk?"ok":""}">${allOk?"All done":n+" to fix"}</span></div>`;
  if(req) h+=reqHtml();
  const may=x=>master||(st.role==="starter"&&(x.label==="Button test"||x.label==="Lane order"));
  for(const x of c){ const good=x.ok, btn=may(x)&&x.btn&&(!good||x.always)?`<button class="btn sm ${good||x.opt?"":"amber"}" onclick="${x.act}">${x.btn}</button>`:"";
    h+=good?`<div class="chk1 ok one"><span class="mk">✓</span><span class="tx">${esc(x.label)}<small>${esc(x.hint)}</small></span>${btn}</div>`
      :`<div class="chk1 ${x.opt?"opt":""}"><span class="mk">${x.opt?"–":"!"}</span><span class="tx">${esc(x.label)}<small>${esc(x.hint)}</small></span>${btn}</div>`; }
  for(const x of iss) h+=`<div class="chk1 ${x.soft?"opt":""}"><span class="mk">${x.soft?"i":"!"}</span><span class="tx">${esc(x.label)}<small>${esc(x.hint)}</small></span>
    <button class="btn sm" onclick="${x.act}">${x.btn}</button></div>`;
  if(test) h+=test;
  if(!master&&st.role!=="starter") h+=`<p class="mute" style="margin:8px 0 0;font-size:14px">The timing desk looks after these.</p>`;
  return h+`</div>`; }
function appBase(){ return (((st.join||{}).url)||location.origin).replace(/#.*$/,"").replace(/\/+$/,""); }
// one System row: name, status, buttons – the same look in every folder
function sysRow(name,status,btns,cls){ return `<div class="srow ${cls||""}"><div class="sn">${name}</div><div class="ss">${status}</div><div class="sb">${btns||""}</div></div>`; }
// Screens and QR codes: the same rows in the desk's folder and on officials' phones (who don't print the guides)
function screensRows(row,master){ let h="";
  const qb=appBase(), qo=(hh,t)=>`<button class="btn" onclick="qrSheet('${qb}/${hh}','${t}')">QR</button><a class="btn" href="/${hh}" target="_blank" style="text-decoration:none">Open</a>`;
  h+=row("Join card", st.join&&st.join.ssid?`<span class="ok">Ready</span><span class="mute"> · Wi-Fi ${esc(st.join.ssid)}</span>`:`<span class="mute">${master?"Add the Wi-Fi under Kit owner › Wi-Fi for a Wi-Fi code":"Scan to open the app"}</span>`, `<button class="btn" onclick="joinSheet()">QR</button>`);
  h+=row("Results screen", `<span class="mute">For a TV or tablet</span>`, qo("#board","Results screen"));
  if(!isBasic()){ h+=row("Marshalling screen", `<span class="mute">Heats and lanes for the marshals</span>`, qo("#marshalling","Marshalling screen"));
    h+=row("Team Manager", `<span class="mute">Club results and protests</span>`, qo("#team","Team Manager"));
    if(master) h+=row("Print role guides", `<span class="mute">One page for each official</span>`, `<button class="btn" onclick="printGuides()">Print</button>`); }
  return h; }
function qrSheet(url,title){ $("sheetin").innerHTML=`<h2>${esc(title)}</h2><p class="mute" style="margin-top:0">Scan with a TV, tablet or phone on the kit's Wi-Fi.</p>
  <div style="text-align:center">${qrSvg(url,260)}<div style="font-weight:700;margin-top:6px">${esc(url)}</div></div>
  <div class="row"><a class="btn pri" href="${esc(url.replace(/^https?:\/\/[^/]+/,""))||"/"}" target="_blank" style="text-decoration:none">Open here</a><button class="btn" onclick="closeSheet()">Close</button></div>`; $("sheet").classList.add("on"); }
function joinSheet(){ const j=st.join||{};
  $("sheetin").innerHTML=`<h2>Join card</h2>${j.ssid?"":`<p class="warn" style="margin-top:0">${st.role==="master"?"Add the Wi-Fi name and password (Kit owner › Wi-Fi) to put a Wi-Fi code on the card.":"Ask the timing desk to add the Wi-Fi for the Wi-Fi code."}</p>`}
    ${joinCodes(200)}<div class="row"><button class="btn pri" onclick="downloadCard()">Download</button><button class="btn" onclick="printCard()">Print</button><button class="btn" onclick="closeSheet()">Close</button></div>`; $("sheet").classList.add("on"); }
const FOLDER_ICON={event:"⚑",race:"⏱",box:"▣",venue:"☀",officials:"☺",screens:"⌗",net:"≋",power:"⚡",results:"⇩",email:"✉",upd:"↻",owner:"⚿"};
function folderList(P,g,title){ let h=`<div class="card flist"><div class="fhead">${esc(title)}</div>`;
  for(const [id,p] of Object.entries(P)){ if(p.g!==g||!p.h) continue;
    h+=`<button class="frow" onclick="sysGo('${id}')"><span class="fic" aria-hidden="true">${FOLDER_ICON[id]||"›"}</span><span class="fn">${esc(p.t)}<small>${esc(p.s||"")}</small></span><span class="cv">›</span></button>`; }
  return h+`</div>`; }
// ---------- one search for settings and fixes ----------
function sysIndex(){ const out=[], P=sysPages||{};
  const KW={net:"wifi wi-fi hotspot internet phones password network join app address ip",box:"timing box emergency stop e-stop wiring restart log pico usb button test buttons finish",upd:"update updates version versions upgrade key go back",
    results:"backup usb stick zip results take home download",email:"email gmail report problem reports helper kit email send",power:"battery power voltage volts temperature heat storage clock shut down restart turn off charge dips screen",
    owner:"owner lock pin hire reset kit list checklist",event:"club event name logo program heats new event",race:"mode basic full lanes changeovers teams taplin relay practice training",
    venue:"venue weather tide tides surf swell uv wind location beach gps tide key worldtides",officials:"officials approve phones roles close event starter marshal desk pin timing desk name club codes team managers",
    screens:"join card qr results screen tv board marshalling team manager print guides"};
  for(const [id,p] of Object.entries(P)){ if(!p.h) continue;
    const names=[...p.h.matchAll(/class="sn">([^<]+)</g)].map(m=>m[1]), txt=(p.t+" "+names.join(" ")+" "+(KW[id]||"")).toLowerCase();
    out.push({kind:"set",id:id,title:p.t,where:p.g==="kit"?"Kit owner":"Event day",txt:txt,names:names}); }
  FIXES.forEach(([q,a],i)=>out.push({kind:"fix",i:i,title:q,txt:(q+" "+a).toLowerCase()}));
  return out; }
function sysResults(){ const q=sysQ.trim().toLowerCase(); if(!q) return "";
  const words=q.split(/\s+/).map(w=>w.replace(/^wi-?fi$/,"wi")), hit=x=>words.every(w=>x.txt.includes(w)||(w==="wi"&&/wi-?fi/.test(x.txt)));
  const all=sysIndex().filter(hit), set=all.filter(x=>x.kind==="set").slice(0,8), fix=all.filter(x=>x.kind==="fix").slice(0,8);
  let h="";
  if(set.length) h+=`<div class="shd">Settings</div><div class="card slist">`+set.map(x=>{ const sub=x.names.filter(n=>words.some(w=>n.toLowerCase().includes(w))).slice(0,3).join(" · ");
    return `<button class="erow" onclick="${x.act?x.act:`sysGo('${x.id}')`}"><span class="en">${esc(x.title)}<small>${esc(x.where)}${sub?" › "+esc(sub):""}</small></span><span class="cv">›</span></button>`; }).join("")+`</div>`;
  if(fix.length) h+=`<div class="shd">Fixes</div><div class="card slist">`+fix.map(x=>`<details class="fix"><summary><span class="ftag">Fix</span>${esc(x.title)}</summary><p>${esc(hsFix(FIXES[x.i][1]))}</p></details>`).join("")+`</div>`;
  if(!h) h=`<div class="card"><p class="mute" style="margin:0">Nothing found for “${esc(sysQ)}”. Try one word, like wifi, battery or button.</p></div>`;
  return h+`<div class="row"><button class="btn" onclick="sysQ='';lastKey='';render()">Clear search</button></div>`; }
function sysSearch(){ const r=$("sysres"), b=$("sysbody"); if(!r) return; r.innerHTML=sysResults(); if(b) b.style.display=sysQ?"none":""; }
// ---------- kit-owner location settings (GPS, tide key) ----------
function locKitRows(){ const L=st.loc, row=(n,v,b)=>`<div class="srow"><div class="sn">${n}</div><div class="ss">${v}</div><div class="sb">${b||""}</div></div>`;
  return row("GPS",esc(gpsText(L.gps))+(L.gps_msg?`<br><span class="mute">${esc(L.gps_msg)}</span>`:L.gps.state==="none"?`<br><span class="mute">Optional. A USB GPS picks the venue for you and keeps the clock right without internet. Plug it in after setting it up.</span>`:""),
      L.gps.state==="none"?`<button class="btn" onclick="post('/api/loc',{gps_setup:true}).then(()=>toast('Setting up GPS…'))">Set up GPS</button>`:"")
    +row("Satellite map",L.keys.arcgis?`<span class="ok">Set</span><span class="mute"> · satellite view when adding a venue</span>`:`<span class="mute">Not set – the venue map shows streets only. A free ArcGIS key adds satellite view</span>`,`<button class="btn" onclick="satKey()">${L.keys.arcgis?"Change":"Add"}</button>`)
    +row("Tide key",L.keys.worldtides?`<span class="ok">Set</span><span class="mute"> · proper tide times from WorldTides</span>`:`<span class="mute">Not set – tide times are approximate</span>`,`<button class="btn" onclick="tideKey()">${L.keys.worldtides?"Change":"Add"}</button>`); }
// ---------- problem reports: emailed to the kit owner, queued until there's internet ----------
function reportRow(row,ownLocked){ const r=st.report||{}, how=r.web&&r.from?"web helper, Gmail as back-up":r.web?"web helper":"Gmail "+esc(r.from||"");
  return row("Kit email",r.ready?`<span class="ok">${esc(r.kit||"This kit")} sends to ${esc(r.to)}</span><span class="mute"> · ${how}</span>
      <div class="mute" style="font-size:13px">Today: ${r.sent||0} of ${r.cap||50} emails${r.queued?` · ${r.queued} waiting`:""}${r.last?` · last: ${esc(r.last)}`:""}</div>${r.held?`<div class="mute" style="font-size:13px">${esc(r.held)}</div>`:""}${r.err?`<div class="rperr" style="font-size:13px;color:#8a5a00">${esc(r.err)}</div>`:""}`
      :`<span class="mute">Not set – results, kit reports and problem reports wait on the kit until it's set up${r.queued?` (${r.queued} waiting)`:""}</span>`,
    ownLocked?`<button class="btn" onclick="ownerSheet('open')">Unlock</button>`:`<button class="btn" onclick="reportSetSheet()">${r.ready?"Change":"Set up"}</button>`); }
function rndKey(){ const c="abcdefghjkmnpqrstuvwxyz23456789"; let k=""; const a=new Uint8Array(16); (window.crypto||{getRandomValues:x=>x.map(()=>Math.random()*256|0)}).getRandomValues(a); for(const x of a) k+=c[x%c.length]; return k; }
function helperScript(key,to){ return `// IRB timing kit – email helper. Paste into script.google.com while signed in as the kits' Gmail,
// then Deploy › New deployment › Web app › Execute as: Me › Who has access: Anyone.
// Every kit uses the same link and key. It only ever emails OWNER.
const KEY = "${key}";
const OWNER = "${to}";
const RESERVE = 10;   // when the Gmail has fewer than this left today, only results and kit reports go

function doPost(e) {
  let d;
  try { d = JSON.parse(e.postData.contents); } catch (x) { return out({ ok: false, error: "bad request" }); }
  if (d.key !== KEY) return out({ ok: false, error: "wrong helper key" });
  const left = MailApp.getRemainingDailyQuota();
  const urgent = d.kind === "results" || d.kind === "kitreport";
  if (left < 1 || (!urgent && left < RESERVE)) return out({ ok: false, error: "held", left: left });
  const opts = { name: String(d.kit || "IRB kit").slice(0, 60) };
  if (d.data) opts.attachments = [Utilities.newBlob(Utilities.base64Decode(d.data), "application/zip", String(d.file || "attachment.zip"))];
  MailApp.sendEmail(OWNER, String(d.subject || "IRB kit").slice(0, 200), String(d.body || "").slice(0, 150000), opts);
  return out({ ok: true, left: left - 1 });
}

function doGet() { return out({ ok: true, helper: "IRB", left: MailApp.getRemainingDailyQuota() }); }

function out(o) { return ContentService.createTextOutput(JSON.stringify(o)).setMimeType(ContentService.MimeType.JSON); }
`; }
function helperShow(){ const key=$("rpkey").value.trim(), to=$("rpt").value.trim();
  if(key.length<8||!to){ $("rpmsg").textContent="Fill in Send to and the helper key first"; return; }
  const txt=helperScript(key,to), url="data:text/plain;charset=utf-8,"+encodeURIComponent(txt);
  $("rphelp").innerHTML=`<p class="mute" style="font-size:14px;margin:6px 0">Press and hold in the box › Select all › Copy. Or download it as a file.</p>
    <textarea id="rpscript" rows="8" readonly style="font-family:monospace;font-size:12px;width:100%">${esc(txt)}</textarea>
    <div class="row"><button class="btn" onclick="const t=$('rpscript');t.focus();t.select();try{navigator.clipboard.writeText(t.value).then(()=>toast('Copied'),()=>document.execCommand('copy'))}catch(e){document.execCommand('copy')}">Copy</button><a class="btn" download="IRB_email_helper.gs" href="${url}">Download</a></div>`; }
function helperHow(){ $("rphelp").innerHTML=`<ol class="mute" style="font-size:14px;padding-left:18px">
    <li>On a computer or phone, sign in to the kits' Gmail and open <b>script.google.com</b> › <b>New project</b>.</li>
    <li>Delete what's there and paste the helper script (tap <b>Show helper script</b> here). Save.</li>
    <li><b>Deploy › New deployment</b> › type <b>Web app</b> › Execute as <b>Me</b> › Who has access <b>Anyone</b> › Deploy.</li>
    <li>Allow it to send email as the kits' Gmail (Advanced › Go to project, if Google warns – it's your own script).</li>
    <li>Copy the <b>Web app URL</b> and paste it into Helper link here. Save and send a test.</li>
    <li>Second kit: same link and the same helper key.</li></ol>`; }
function reportSetSheet(){ const r=st.report||{};
  $("sheetin").innerHTML=`<div class="rpform"><h2>Kit email</h2><p class="mute" style="margin-top:0">Results and the kit report at Power off, and problem reports, go to the kit owner. Nothing goes to hirers.</p>
    <label>Send to<input id="rpt" type="email" value="${esc(r.to||"")}" placeholder="owner@yourbusiness.com"></label>
    <label>Kit name <span class="mute">(in the email subjects)</span><input id="rpk" value="${esc(r.kit||"")}" maxlength="40" placeholder="IRB Kit 1"></label>
    <h3 style="margin:14px 0 2px">Web helper <span class="mute" style="font-weight:400">– recommended</span></h3>
    <p class="mute" style="font-size:14px;margin:0">Sends the same way updates download, so Wi-Fi that blocks email doesn't stop it. Set up once in the kits' Gmail.</p>
    <label>Helper link<input id="rpw" value="" placeholder="${r.web?"(saved – leave empty to keep)":"https://script.google.com/macros/s/…/exec"}"></label>
    <label>Helper key <span class="mute">(same on every kit)</span><input id="rpkey" value="${esc(r.key||rndKey())}" maxlength="80"></label>
    <div class="row"><button class="btn" onclick="helperHow()">How to set up</button><button class="btn" onclick="helperShow()">Show helper script</button></div><div id="rphelp"></div>
    <details style="margin-top:10px"${r.from?" open":""}><summary><b>Gmail app password</b> <span class="mute">– back-up, optional</span></summary>
      <ol class="mute" style="font-size:14px;padding-left:18px"><li>Turn on 2-Step Verification in the kits' Gmail.</li><li>Google Account › Security › App passwords › make one called “IRB kit”.</li><li>Enter the Gmail and the 16-letter app password here.</li></ol>
      <label>Kit's Gmail<input id="rpf" type="email" value="${esc(r.from||"")}" placeholder="irbkit@gmail.com"></label>
      <label>App password<input id="rpp" type="password" placeholder="${r.from?"(saved – leave empty to keep)":"16 letters"}"></label></details>
    <label style="margin-top:10px">Emails a day from this kit<input id="rpcap" type="number" min="5" max="100" value="${r.cap||50}" style="max-width:110px"></label>
    <p class="mute" style="font-size:13px;margin-top:2px">The kits share one Gmail – about 100 emails a day between them. Two kits: 50 each.</p>
    <div class="row"><button class="btn pri" id="rpgo">Save and send a test</button>${r.ready?`<button class="btn red" onclick="post('/api/report',{setup:{from:'',pw:'',web:''}}).then(()=>{closeSheet();toast('Removed')})">Remove</button>`:""}<button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="rpmsg"></p></div>`;
  $("sheet").classList.add("on");
  $("rpgo").onclick=async()=>{ $("rpmsg").textContent="Sending a test…";
    const w=$("rpw").value.trim(), body={to:$("rpt").value.trim(),kit:$("rpk").value.trim(),from:$("rpf").value.trim(),pw:$("rpp").value.replace(/\s+/g,""),key:$("rpkey").value.trim(),cap:+$("rpcap").value||50};
    if(w||!r.web) body.web=w;
    const x=await post("/api/report",{setup:body});
    if(x!=="ok"){ $("rpmsg").textContent=x; return; } closeSheet(); toast("Saved – test email sent"); }; }
function reportSheet(tm){
  $("sheetin").innerHTML=`<h2>${tm?"Report a kit problem":"Send a problem report"}</h2>
    ${tm?`<p class="warn" style="margin-top:0">For protests or results questions, see the referee.</p>`:""}
    <p class="mute" style="margin-top:0">Goes to the kit owner with the kit's logs – no passwords or crew names.</p>
    <label>What happened? <span class="mute">(optional)</span><textarea id="rpn" rows="3" placeholder="Lane 4 button stopped working after race 12"></textarea></label>
    <div class="row"><button class="btn pri" id="rpsend">Send</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="bad" id="rpmsg"></p>`;
  $("sheet").classList.add("on");
  $("rpsend").onclick=async()=>{ $("rpsend").disabled=true;
    let who=""; if(tm){ try{ who="Team Manager"+(localStorage.getItem("irb_club")?" – "+localStorage.getItem("irb_club"):""); }catch(e){ who="Team Manager"; } }
    let j; try{ j=await (await fetch("/api/report",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({note:$("rpn").value.slice(0,1000),who:who,name:myName()})})).json(); }catch(e){ j={result:"No link to the timing Pi"}; }
    if(j.result!=="sent"&&j.result!=="queued"&&j.result!=="held"){ $("rpmsg").textContent=j.result; $("rpsend").disabled=false; return; }
    closeSheet(); toast(j.result==="sent"?"Sent to the kit owner ✓":j.result==="held"?"Saved ✓ – it goes to the kit owner with the next batch of reports":"Saved – it sends when the kit next has internet",5000); }; }
function renderSystem(){
  if(!st){ $("system").innerHTML=""; return; }
  const master=st.role==="master";
  if(sysView&&sysView!=="today"){ if(sysView!=="setup") sysPage=sysView; sysView="today"; }   // a link straight to a folder
  if(!master) sysPage=null;
  const qf=document.activeElement&&document.activeElement.id==="sysq"?document.activeElement.selectionStart:null;
  const test=st.connected&&st.has_test&&(master||st.role==="starter")?testCard():"";
  let G={};
  if(master){
      const a=st.access||{net:{ssid:"",pass:"",addr:""},auto_url:"",master_pin:"",regulars:[]};
      const racing=st.state==="ARMED"||st.state==="RACING";
      const row=sysRow;
      G={event:"",race:"",box:"",venue:"",people:"",screens:"",upd:"",net:"",results:"",email:"",power:"",owner:""};
      const ownLocked=!!(st.owner&&st.owner.set&&!st.owner.open);
      if(master&&st.update&&ownLocked){ const u=st.update;
        G.upd+=row("Timing app", `v${esc(u.current)}${u.newer?` · <b class="okb">v${esc(u.latest)} is out</b> · <span class="mute">the owner installs updates</span>`:u.latest?` · <span class="ok">up to date</span>`:""}`,
          u.newer?`<button class="btn" onclick="ownerSheet('open')">Unlock</button>`:""); }
      else if(master&&st.update){ const u=st.update;
        G.upd+=row("Timing app", u.newer?`<b class="okb">New version v${esc(u.latest)} available</b>${u.notes.length?`<ul class="snotes">${u.notes.map(n=>`<li>${esc(n)}</li>`).join("")}</ul>`:""}`
            :`v${esc(u.current)}${u.latest?` · <span class="ok">up to date</span>${u.checked?" (checked "+esc(u.checked)+")":""}`:""}${u.msg?`<div class="warn" style="margin-top:4px">${esc(u.msg)}</div>`:""}`,
          (u.newer?`<button class="btn pri" ${racing||updBusy?"disabled":""} onclick="askUpdate()">Update</button>`:"")
          +`<button class="btn" ${updBusy?"disabled":""} onclick="updDo({check:true},'Checked')">Check</button>`
          +(u.prev?`<button class="btn" ${racing||updBusy?"disabled":""} onclick="askRollback()">Go back${u.prev!=="earlier"?" to v"+esc(u.prev):""}</button>`:""), u.newer?"hi":""); }
      if(master&&st.power&&st.power.pi&&st.access&&!st.access.master_pin) G.people+=row("Timing desk PIN", `<b class="bad">Not set</b><span class="mute"> – the first phone to open the app will be asked to choose one. Set it now if you're at the Pi's screen.</span>`,
        `<button class="btn pri" onclick="setTimeout(()=>{const e=$('mpin');if(e){e.scrollIntoView({block:'center'});e.focus();}},50)">Set PIN</button>`,"hi");
      if(master&&st.wifi&&st.wifi.on) G.net+=(st.inet&&st.inet.two)?hotspotRow(row)+inetRow(row):wifiRow(row,racing);
      if(master&&st.access&&st.wifi&&st.wifi.on&&st.wifi.hotspot){ if(!(st.inet&&st.inet.two)) G.net+=hsRow(row,racing,ownLocked); }
      else if(master&&st.access) G.net+=row("Wi-Fi for join card", `<div class="sin"><input type="text" id="wssid" value="${esc(a.net.ssid)}" placeholder="Wi-Fi name">
          <input type="text" id="wpass" value="${esc(a.net.pass)}" placeholder="Password"></div>`,
        `<button class="btn" onclick="offDo({net:{ssid:$('wssid').value,pass:$('wpass').value,addr:a_addr()}},'Saved')">Save</button>`);
      G.results+=row("Backup", st.backup?`<span class="${st.backup.ok?"ok":"bad"}">${st.backup.ok?"Copied "+esc(st.backup.at):esc(st.backup.msg)}</span>`:`<span class="mute">USB stick with an <b>IRB_backup</b> folder</span>`,
        master?`<button class="btn" onclick="post('/api/backup',{}).then(()=>toast('Backup done'))">Back up now</button>`:"");
      G.box+=row("Timing box", st.connected?(st.faults.length?`<span class="bad">Wiring fault: ${esc(laneSock(st.faults.join(", ")))}</span>`
          :`<span class="ok">Connected · wiring OK</span>`):`<span class="bad">Not connected – plug its USB cable into the Pi</span>`, "");
      if(master&&st.connected){ const e=st.estop||{};
        G.box+=row("Emergency stop", e.req?(e.on?`<span class="bad">STOP – pressed or not connected. Twist the button to release, or check its wiring: GP28 (pin 34) to GND, normally-closed contact</span>`
            :`<span class="ok">Always on · all clear</span> <span class="mute">– required to race. Pressing it stops every race, flashes every light and sounds the siren</span>`)
          :!e.cmd?`<span class="mute">Needs timing box program v3.12 – update it under Updates</span>`
          :e.on?`<span class="bad">PRESSED – twist the button on the box to release</span>`
          :e.fitted?`<span class="ok">Fitted · all clear</span> <span class="mute">– pressing it stops every race, flashes every light and sounds the siren</span>`
          :`<span class="mute">Not fitted – turn on once a latching E-stop is wired to GP28 (normally-closed contact to GND)</span>`,
          e.cmd&&!e.on&&!e.req?`<button class="btn" ${racing?"disabled":""} onclick="estopFit(${!e.fitted})">${e.fitted?"Not fitted":"It's fitted"}</button>`:""); }
      if(master&&st.pico_upd) G.upd+=picoRow(row,racing,ownLocked);
      if(master) G.results+=row("Results to take home", `<span class="mute">Results spreadsheet, program and race log as a zip file</span>`,
        `<a class="btn" href="/event_pack.zip" download>Today</a>${(st.past_events||[]).length?`<button class="btn" onclick="packSheet()">Saved events</button>`:""}`);
      if(master&&st.owner) G.owner+=row("Owner lock", !st.owner.set?`<span class="mute">Off · set an owner PIN before hiring the kit out – it locks updates and the kit owner settings</span>`
          :st.owner.open?`<b class="okb">Unlocked</b><span class="mute"> · locks again in ${st.owner.mins} min</span>`:`<b>On</b><span class="mute"> · updates and the kit owner settings are locked</span>`,
        !st.owner.set?`<button class="btn" onclick="ownerSheet('set')">Set PIN</button>`:st.owner.open?`<button class="btn" onclick="ownDo({lock:true},'Locked')">Lock now</button><button class="btn" onclick="ownerSheet('set')">Change PIN</button>`
          :`<button class="btn" onclick="ownerSheet('open')">Unlock</button>`);
      { const c=st.batt_cfg||{};
        if(master&&st.connected) G.power+=row("Battery reading", !c.cmd?`<span class="mute">Needs timing box program v3.9 – update it above</span>`
          :c.on?`<span class="ok">On</span> <span class="mute">· GP26 through a 100k/10k divider · calibrate it to a multimeter so it reads exactly</span>`
          :`<span class="mute">Off – wire a 100k and a 10k resistor in series from battery + to GND, the middle to GP26 (pin 31), battery − to the Pico's GND, then turn it on</span>`,
          c.cmd?(c.on?`<button class="btn" onclick="battCalSheet()">Calibrate</button><button class="btn" onclick="battSet(false)">Turn off</button>`:`<button class="btn pri" onclick="battSet(true)">Turn on</button>`):""); }
      if(master&&st.power&&st.power.on) G.power+=row("Power", `<span class="mute">Turn the timing ${st.power.pi?"Pi":"computer"} off safely – no need to open the case</span>`,
        `<button class="btn" ${racing?"disabled":""} onclick="powerAsk('restart')">Restart</button><button class="btn red" ${racing?"disabled":""} onclick="powerAsk('off')">Power off</button>`);
      {
        if(master&&st.access&&ownLocked) G.net+=row("App address", `<span class="mute">Locked by the owner</span>`, `<button class="btn" onclick="ownerSheet('open')">Unlock</button>`);
        if(master&&st.access&&!ownLocked) G.net+=row("App address", `<div class="sin"><input type="text" id="waddr" value="${esc(a.net.addr)}" placeholder="${esc(a.auto_url)}"></div>
            <div class="mute" style="font-size:13px">Empty = ${esc(a.auto_url)} · set it once the router gives the Pi a fixed address</div>`,
            `<button class="btn" onclick="offDo({net:{ssid:a_ssid(),pass:a_pass(),addr:$('waddr').value}},'Saved')">Save</button>`);
        if(master&&(st.addrs||[]).length) G.net+=row("Kit addresses", `<div class="mute" style="font-size:13px">Bookmark these – if the name won't open, the number will. An open app moves to whichever one answers by itself.</div>`
            +st.addrs.map(u=>{ const h=u.replace(/^https?:\/\//,""), lab=/^10\.42\./.test(h)||h.indexOf((st.hs_ip||"~")+":")===0?"Timing hotspot":/\.local:/.test(h)?"Name (may not open on some Android phones)":/\.ts\.net|^100\./.test(h)?"Tailscale (from anywhere)":"Wi-Fi number";
              return `<div class="kaddr"><a href="${esc(u)}/">${esc(h)}</a> <span class="mute">${esc(lab)}</span> <button class="btn sm" onclick="qrSheet('${esc(u)}/','${esc(lab.split(" (")[0])}')">QR</button></div>`; }).join(""), "");
        if(master&&st.access) G.people+=row("Timing desk PIN", `<div class="sin"><input type="text" id="mpin" inputmode="numeric" value="${esc(a.master_pin)}" placeholder="off" style="max-width:140px"></div>
            <div class="mute" style="font-size:13px">Lets a phone or tablet do everything the Pi's own screen can · stays unlocked until Close event, New event or a new PIN · empty = off</div>`, `<button class="btn" onclick="offDo({master_pin:$('mpin').value},'Saved')">Save</button>`);
        if(st.local||!st.me) G.people+=row("Timing desk name", `<div class="sin"><input type="text" id="myname" value="${esc(myName())}" placeholder="Name or initials" style="max-width:200px"></div>
            <div class="mute" style="font-size:13px">Shown next to changes made at the timing desk</div>`,
          `<button class="btn" onclick="setMyName($('myname').value);toast('Saved');lastKey='';render()">Save</button>`);
        if(master&&st.access&&a.regulars&&a.regulars.length) G.people+=row("Officials' phones", a.regulars.map(r=>`<span class="rchip">${esc(r.name)} · ${ROLE_NAME[r.role]}
            <button class="btn sm" data-n="${esc(r.name)}" onclick="offDo({forget:this.dataset.n},'Forgotten')">✕</button></span>`).join(" ")+`<div class="mute" style="font-size:13px;margin-top:4px">These officials rejoin without asking again</div>`,"");
        G.power+=row("Screen", `<span class="mute">${wakeMsg}</span>`, "");
        // Timing box and buttons: the button test lives here too
        if(st.has_test){ const lt=st.last_test, today=lt&&lt.date===st.today, can=st.connected&&(st.state==="IDLE"||st.state==="DONE")&&!st.test;
          G.box+=row("Button test", today?`Done today at ${esc(lt.at)}${lt.missing.length?` · <span class="bad">no press: ${esc(lt.missing.join(", "))}</span>`:` · <span class="ok">all buttons working</span>`}`:`<span class="mute">Every morning – the only way to find a broken FINISH cable</span>`,
            can?`<button class="btn" onclick="cmd('test on')">${today?"Test again":"Start button test"}</button>`:""); }
        if(st.connected) G.box+=row("Timing box log", `<div class="msgs" style="max-height:120px;overflow:auto">${st.messages.map(m=>esc(m[0]+"  "+m[1])).join("\n")||"—"}</div>`, "");
        if(master&&!ownLocked) G.upd+=row("Updates key", st.upd_key?`<span class="ok">Set</span><span class="mute"> · updates come from the private repository</span>`
            :`<span class="mute">Not set – only needed once the GitHub repository is private</span>`,
          `<button class="btn" onclick="keySheet()">${st.upd_key?"Change":"Add"}</button>${st.upd_key?`<button class="btn" onclick="askYes('Remove the updates key? Updates stop working if the repository is private.',()=>keyDo(''),'Yes, remove')">Remove</button>`:""}`);
        if(!st.pico_upd) G.upd+=row("Timing box program", st.connected?`v${esc(st.fw||"?")}${st.port?`<div class="mute" style="font-size:13px">USB ${esc(st.port)}</div>`:""}`:`<span class="mute">Not connected</span>`, "");
        if(master&&st.remote) remoteRows(G, ownLocked, row);
        if(master) G.owner+=row("Hire-out reset", !(st.owner&&st.owner.set)?`<span class="mute">Set an owner PIN first – then this gets the kit ready for the next hirer</span>`
            :`<span class="mute">Ready for the next hirer: saves today, then clears results, officials, the timing desk PIN, the join-card Wi-Fi and the club name</span>`,
          st.owner&&st.owner.set?`<button class="btn red" ${racing?"disabled":""} onclick="hireSheet()">Reset for next hire</button>`:"");
        if(master) G.owner+=row("Hire kit list", `<span class="mute">${esc((st.kit||"").split("\n").length)} items · printed with the role guides</span>`, ownLocked?"":`<button class="btn" onclick="kitSheet()">Edit</button>`);
        if(master&&st.connected&&!ownLocked) G.box+=row("Restart timing program", `<span class="mute">Only if the screen says the timing program stopped – clears any race in progress</span>`,
          `<button class="btn red" onclick="askYes('Restart the timing program in the timing box? Any race in progress is cleared.',()=>cmd('restart'),'Yes, restart')">Restart</button>`);
        if(master&&st.loc&&!isBasic()) G.venue+=locKitRows();
        if(master) G.email+=reportRow(row,ownLocked);
        if(master) G.email+=row("Problem report", `<span class="mute">Logs and settings for the kit owner – no passwords, no crew names</span>${(st.report||{}).queued?`<div class="mute" style="font-size:13px">${st.report.queued} email${st.report.queued>1?"s":""} waiting to send</div>`:""}`,
          `<button class="btn" onclick="reportSheet()">Send</button><a class="btn" href="/diagnostics.zip" download>Download</a><button class="btn" onclick="post('/api/diagnostics',{}).then(()=>toast('Checked the USB stick'))">Save to USB</button>`);
        // Event setup and Race setup
        const b_=st.brand||{}, pg_=st.program||{};
        G.event+=row("Club and event", esc(b_.club?b_.club+(b_.event?" · "+b_.event:""):"Not set"), `<button class="btn" onclick="brandSheet()">Change</button>`);
        if(!isBasic()) G.event+=row("Program", pg_.mode==="on"?"Program on":pg_.mode==="off"?"No program – heats chosen by hand":`<span class="mute">Not chosen yet</span>`, `<button class="btn" onclick="goTab('program')">Open</button>`);
        G.event+=row("Start a new event", `<span class="mute">Saves today and clears for the next event${(st.past_events||[]).length?" · last: "+esc(st.past_events[0]):""}</span>`,
          `<button class="btn" onclick="${racing?"toast('Finish the race first')":"askNewEvent()"}">New event</button>`);
        G.race+=row("Mode", `<b>${isBasic()?"Basic":"Full"}</b>`, `<button class="btn" ${racing?"disabled":""} onclick="setMode('${isBasic()?"full":"basic"}')">Switch to ${isBasic()?"Full":"Basic"}</button>`);
        G.race+=row("Lanes", st.lanes.length&&st.fw?st.lanes.length+" lanes":"–", `<button class="btn" onclick="${racing||st.test?"toast('Change lanes between races')":"lanesSheet()"}">Change</button>`);
        if(st.order_cmd) G.race+=row("Lane order", orderOn()?`<b>Set on the beach</b><span class="mute"> – ${esc(orderWords())}</span>`:`<span class="mute">As wired – socket 1 is lane 1. Set it to put the poles out in any order</span>`,
          `<button class="btn" ${racing||st.test?"disabled":""} onclick="orderStart()">Set</button>${orderOn()?`<button class="btn" ${racing||st.test?"disabled":""} onclick="orderReset()">As wired</button>`:""}`);
        else if(st.connected) G.race+=row("Lane order", `<span class="mute">Needs timing box program v3.14 – update it under Updates</span>`, "");
        if(st.co_cmd||st.co) G.race+=row("Changeovers", st.co?`<b class="okb">On</b><span class="mute"> – light 1 s on, 2 s off, then on until the next driver presses</span>`:`<span class="mute">Off – one press per arrival. Turn on for teams and Taplin relays</span>`,
          `<button class="btn ${st.co?"amber":""}" ${racing?"disabled":""} onclick="setCo(${!st.co})">${st.co?"Turn off":"Turn on"}</button>`);
        else G.race+=row("Changeovers", `<span class="mute">Needs timing box program v3.13 – update it under Updates</span>`, "");
        G.race+=row("Practice", st.practice?`<b class="bad">On – races aren't saved</b>`:`<span class="mute">Off – results saved</span>`,
          `<button class="btn ${st.practice?"pri":""}" ${racing?"disabled":""} onclick="post('/api/practice',{on:${!st.practice}})">${st.practice?"Turn off":"Turn on"}</button>`);
        G.screens+=screensRows(row,true);
      }
  }
  const u=st.update||{}, pu=st.pico_upd||{}, w=st.wifi||{}, L=st.loc;
  // the pages: Event ones change per carnival, Kit owner ones are set once
  const ev=L&&!isBasic()?wxCard(true)+locRows(master):"";
  const P={
    event:{t:"Event setup",g:"event",s:(st.brand||{}).club?(st.brand.club+((st.brand||{}).event?" · "+st.brand.event:"")):"Club, event, program",h:G.event},
    race:{t:"Race setup",g:"event",s:(isBasic()?"Basic":"Full")+" · "+(st.lanes.length||"–")+" lanes"+(st.co?" · changeovers":"")+(st.practice?" · practice ON":""),h:G.race},
    box:{t:"Timing box and buttons",g:"event",s:!st.connected?"Not connected":st.faults.length?"Wiring fault":(st.last_test&&st.last_test.date===st.today?"Tested today":"Button test not done"),h:G.box},
    venue:{t:"Venue and weather",g:"event",s:L&&L.venue?L.venue.name:"No venue",h:ev+(G.venue?`<div class="card slist">${G.venue}</div>`:"")},
    officials:{t:"Officials",g:"event",s:st.access?st.access.officials.length+" signed in":"",h:(st.access&&!isBasic()?officialsCard()+clubCard():"")+(G.people?`<div class="card slist">${G.people}</div>`:"")},
    screens:{t:"Screens and QR codes",g:"event",s:"Join card, results"+(isBasic()?"":", marshal, TM"),h:G.screens},
    net:{t:"Wi-Fi",g:"kit",s:w.on?(w.mode==="hotspot"?"Hotspot on":w.mode==="wifi"?"Wi-Fi: "+(w.name||""):"No Wi-Fi"):(st.join&&st.join.ssid?"Join card: "+st.join.ssid:""),h:G.net},
    power:{t:"Power",g:"kit",s:st.batt!=null?st.batt.toFixed(1)+" V":(st.pi_temp?"Pi "+Math.round(st.pi_temp.temp)+" °C":""),h:healthCard()+(G.power?`<div class="card slist">${G.power}</div>`:"")},
    results:{t:"Results and backup",g:"kit",s:st.backup?(st.backup.ok?"Backed up "+st.backup.at:"Backup problem"):"Take-home zip, backup stick",h:G.results},
    email:{t:"Email and reports",g:"kit",s:(st.report||{}).ready?"Kit email on"+((st.report||{}).queued?" · "+st.report.queued+" waiting":""):"Kit email not set up",h:G.email},
    upd:{t:"Updates",g:"kit",s:u.newer?"App v"+u.latest+" ready":pu.newer&&st.connected?"Timing box v"+pu.latest+" ready":"Up to date",h:G.upd},
    owner:{t:"Owner and hire",g:"kit",s:st.owner&&st.owner.set?(st.owner.open?"Unlocked":"Locked"):"No owner PIN",h:G.owner},
  };
  sysPages=P;
  const srch=`<div class="sysq"><span aria-hidden="true">⌕</span><input id="sysq" type="search" placeholder="Search settings and fixes" value="${esc(sysQ)}" oninput="sysQ=this.value;sysSearch()" autocomplete="off"></div>`;
  const top=(master?srch:"")+`<div id="sysres">${sysQ?sysResults():""}</div>`, hide=sysQ?' style="display:none"':"";
  const ready=readyCard(master,st.test?test:"");
  let rest="";
  if(master) rest+=folderList(P,"event","Event day")+folderList(P,"kit","Kit owner"+(st.owner&&st.owner.set?(st.owner.open?" · unlocked":" · locked"):""));
  else { const row=sysRow;
    rest+=`<div class="card"><h2>Screens and QR codes</h2><div class="slist">${screensRows(row,false)}</div></div>`
      +(st.role==="admin"?clubCard()+(L&&!isBasic()?`<div class="card"><h2>Venue and weather</h2>${wxCard().replace(/^<div class="card wxc">/,'<div class="wxc">')}</div>`:""):"")+pinCard(); }
  const pg=master&&sysPage&&P[sysPage]&&P[sysPage].h?P[sysPage]:null;
  let c;
  if(pg){
    const body=/^\s*<div class="card/.test(pg.h)?pg.h:`<div class="card slist">${pg.h}</div>`;
    c=`<div class="sysw pg"><div class="sysm">${top}<div id="sysbody"${hide}>${ready}${rest}</div></div>
      <div class="sysp"><button class="sysback" onclick="sysGo(null)">‹ System</button><h1 class="spt">${esc(pg.t)}</h1><div class="sptg">${pg.g==="kit"?"Kit owner":"Event day"}</div>${body}</div></div>`;
  } else c=top+`<div class="sysw" id="sysbody"${hide}><div>${ready}</div><div>${rest}</div></div>`;
  $("system").innerHTML=c;
  if(qf!=null){ const q=$("sysq"); if(q){ q.focus(); try{ q.setSelectionRange(qf,qf); }catch(e){} } }
  const cnt=st.test_count||{};
  if(st.test) document.querySelectorAll(".tests div").forEach(d=>{ const n=d.dataset.t;
    if((cnt[n]||0)>(prevCounts[n]||0)){ d.classList.remove("flash"); void d.offsetWidth; d.classList.add("flash"); } });
  prevCounts=Object.assign({},cnt);
}
// ---------- Setup sections: fold away what isn't needed; anything needing attention opens itself ----------
// ---------- lanes in use (training 2, NZ 6-7, Australia 9-10); the rest are ignored ----------
function lanesButtons(){ const mx=st.lanes_max||10, cur=st.lanes_use||st.lanes.length, busy=st.state==="ARMED"||st.state==="RACING"||st.test;
  return `<div class="lanegrid">${Array.from({length:mx},(_,i)=>i+1).map(n=>`<button class="btn ${n===cur?"pri":""}" ${busy?"disabled":""} onclick="setLanes(${n})">${n}</button>`).join("")}</div>
    <p class="mute" style="font-size:14px;margin:6px 0 0">Training often 2 · New Zealand 6–7 · Australia 9–10.${busy?" Change it between races.":""}</p>`; }
function estopFit(on){
  const go=async()=>{ const r=await post("/api/estop",{fitted:on}); toast(r==="ok"?(on?"Emergency stop on":"Emergency stop off"):r,4000); };
  if(on) askYes("Is the emergency stop button wired to the timing box (GP28)? If it isn't, the box will go straight to STOP.",go,"Yes, it's wired");
  else askYes("Turn the emergency stop off? Pressing the button will do nothing.",go,"Turn off");
}
// ---------- lane order: press the buttons in beach order (lane 1 first) – one plug per pole, so the light follows ----------
function orderOn(){ const o=st.order||[]; return o.slice(0,st.lanes.length).some((x,i)=>x!==i+1); }
function orderWords(){ const o=(st.order||[]).slice(0,st.lanes.length); return o.length===1?"lane 1 is socket "+o[0]:`lanes 1–${o.length} are sockets ${o.join(", ")}`; }
function laneSock(t){ if(!orderOn()) return t; return t.replace(/Lane (\d+)/g,(m,k)=>{ const x=(st.order||[])[k-1]; return x&&x!==+k?`${m} (socket ${x})`:m; }); }
async function orderStart(){
  if(st.state==="ARMED"||st.state==="RACING"){ toast("Set the lane order between races"); return; }
  if(st.test){ toast("End the button test first"); return; }
  const r=await cmd("order learn"); if(r!=="ok"){ toast(r); return; }
  testMin=false; fsKey=""; await poll(); }
async function orderDone(){ const n=(st.learn||[]).length, r=await cmd("order done"); if(r!=="ok"){ toast(r); return; }
  toast(`Lane order saved – ${n} lane${n===1?"":"s"}. Each light now flashes its lane number`); }
function orderReset(){ askYes("Put the lane order back to as wired? Socket 1 becomes lane 1 again.",async()=>{ const r=await cmd("order reset"); toast(r==="ok"?"Lane order back to as wired":r); },"As wired"); }
function orderCard(fs){ const L=st.learn||[], n=L.length, may=st.role==="master"||st.role==="starter", max=st.lanes_max||10;
  const list=L.map((x,i)=>`<div class="ordl"><b>Lane ${i+1}</b><span class="mute">socket ${x}</span><span class="ok">✓</span></div>`).join("");
  return `<div class="card confirm ${fs?"tfs":""}" id="ordercard"><div class="tfh"><h2>Set lane order</h2>${fs?`<button class="btn" onclick="testMin=true;fsKey='';drawTestFS()">Minimise</button>`:""}</div>
    ${!st.connected?`<div class="bad-warn">Timing box not connected</div>`:""}
    <p class="mute">Put the poles out in any order. Then press each pole's button once, in beach order – lane 1 first, then lane 2, 3… Its light comes on when it's counted.</p>
    <div class="ordnext">${n>=max?"Every socket counted":"Press lane "+(n+1)}</div>
    <div class="ordlist">${list||`<p class="mute" style="margin:0">No buttons pressed yet</p>`}</div>
    ${may?`<div class="row"><button class="btn pri" ${n?"":"disabled"} onclick="orderDone()">Done – ${n} lane${n===1?"":"s"}</button>
      <button class="btn" ${n?"":"disabled"} onclick="cmd('order undo')">Undo last</button>
      <button class="btn" onclick="cmd('order cancel').then(()=>toast('Lane order not changed'))">Cancel</button></div>`:`<p class="mute">The Starter or the timing desk finishes this.</p>`}
    <p class="mute" style="font-size:14px;margin-bottom:0">Afterwards each light flashes its lane number – lane 1 once, lane 2 twice… – so you can check every pole. Run the button test after.</p></div>`; }
async function setLanes(n){ const r=await post("/api/lanes",{n:n}); if(r==="ok"){ toast(n+" lane"+(n>1?"s":"")+" in use"); if(st) st.lanes_use=n; lastKey=""; render(); if($("sheet").classList.contains("on")&&$("lanesheet")) lanesSheet(); } }
function lanesSheet(){ $("sheetin").innerHTML=`<h2 id="lanesheet">Lanes in use</h2><p class="mute" style="margin-top:0">The timing box is wired for ${st.lanes_max||10}. Lanes you don't use are ignored – no cable warnings, no lights, not in the results.</p>
    ${lanesButtons()}<div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`; $("sheet").classList.add("on"); }
// ---------- timing box program updates over USB ----------
function picoRow(row,racing,ownLocked){ const p=st.pico_upd, busy=!!p.busy, dis=racing||busy||!st.connected?"disabled":"";
  const stt=busy?`<b class="okb">Updating the timing box – ${esc(p.busy)}…</b><div class="mute" style="font-size:13px">Don't unplug it. Takes about a minute.</div>`
    :!st.connected?`<span class="mute">Connect the timing box to check its program</span>`
    :p.newer&&p.app_first?`<b>New timing box program v${esc(p.latest)}</b><span class="mute"> · now v${esc(p.current||"?")} · update the app to v${esc(p.app_first)} first (Timing app, just above), then this one</span>`
    :p.newer?`<b class="okb">New timing box program v${esc(p.latest)}</b><span class="mute"> · now v${esc(p.current||"?")}</span>`
    :`v${esc(p.current||"?")}${p.latest?` · <span class="ok">up to date</span>`:""}`;
  const port=st.port&&st.connected?`<div class="mute" style="font-size:13px">USB ${esc(st.port)}</div>`:"";
  const msg=p.msg?`<div class="${/^Timing box (updated to|back on)/.test(p.msg)?"ok":"warn"}" style="margin-top:4px">${esc(p.msg)}</div>`:"";
  let b="";
  if(ownLocked&&p.newer) b=`<button class="btn" onclick="ownerSheet('open')">Unlock</button>`;
  else if(ownLocked) b="";
  else { if(p.newer&&st.connected&&!p.app_first) b+=`<button class="btn pri" ${dis} onclick="picoAsk()">Update</button>`;
    if(p.prev&&st.connected) b+=`<button class="btn" ${dis} onclick="picoBack()">Go back to v${esc(p.prev)}</button>`; }
  return row("Timing box program", stt+port+msg+(racing&&p.newer&&!p.app_first?`<div class="mute" style="font-size:13px">Update after the race</div>`:""), b, p.newer&&!busy&&!p.app_first?"hi":""); }
function picoAsk(){ const p=st.pico_upd;
  askYes(`Update the timing box to v${p.latest}? It takes about a minute and the buttons don't work meanwhile. Don't unplug it. If the new program doesn't start, the old one goes back by itself.`,
    ()=>post("/api/pico_update",{install:true}),"Yes, update",false); }
function picoBack(){ const p=st.pico_upd, lo=orderOn()&&p.prev&&p.prev.split(".").map(Number).reduce((a,x,i)=>a+x*(i?1:1000),0)<3014;
  askYes(`Put timing box program v${p.prev} back? Takes about a minute.${lo?" That version has no lane order – the lanes go back to as wired (socket 1 = lane 1), so put the poles in socket order.":""}`,()=>post("/api/pico_update",{rollback:true}),"Yes, go back"); }
// ---------- Raspberry Pi: home Wi-Fi / timing hotspot switch, power off ----------
function wifiRow(row,racing){ const w=st.wifi, dis=racing||w.busy?"disabled":"";
  const stt=w.busy?`<b class="okb">Switching to ${esc(w.busy)}…</b><span class="mute"> · phones will drop off</span>`
    :w.mode==="hotspot"?`<b>Timing hotspot</b><span class="mute"> · phones join the <b>${esc(w.hs_ssid)}</b> Wi-Fi · ${esc(hsUrl())}</span>`
    :w.mode==="wifi"?`<b>Home Wi-Fi</b><span class="mute"> · ${esc(w.name)} · internet for updates · phones must be on ${esc(w.name)} too</span>`
    :`<span class="bad">Not on any Wi-Fi</span>`;
  let b="";
  if(w.mode!=="hotspot"&&w.hotspot) b+=`<button class="btn pri" ${dis} onclick="wifiAsk('hotspot')">Timing hotspot</button>`;
  for(const n of w.saved) if(n!==w.name) b+=`<button class="btn" ${dis} onclick="wifiAsk('wifi',this.dataset.n)" data-n="${esc(n)}">Use ${esc(n)}</button>`;
  return row("Wi-Fi", stt+(w.msg?`<div class="warn" style="margin-top:4px">${esc(w.msg)}</div>`:"")+(racing?`<div class="mute" style="font-size:13px">Switch after the race</div>`:""), b); }
// ---------- two radios: built-in = timing hotspot (always on), USB = internet Wi-Fi ----------
// the Pi's own hotspot: its name and password (phones and the join card use it)
function hsRow(row,racing,ownLocked){ const w=st.wifi;
  return row("Hotspot name and password", `<b>${esc(w.hs_ssid)}</b><span class="mute"> · ${esc(hsUrl())} · phones and the join card always use this</span>`,
    ownLocked?`<button class="btn" onclick="ownerSheet('open')">Unlock</button>`:`<button class="btn" ${racing?"disabled":""} onclick="hsSheet()">Change</button>`); }
function hsSheet(){ const w=st.wifi;
  $("sheetin").innerHTML=`<h2>Timing hotspot</h2><p class="mute" style="margin-top:0">The Wi-Fi the Pi makes for phones. The join card updates by itself. For a hire kit, use the club's name.</p>
    <input type="text" id="hsname" value="${esc(w.hs_ssid)}" maxlength="32" placeholder="Wi-Fi name, e.g. Kurrawa Timing" autocomplete="off">
    <input type="password" id="hspw" placeholder="New password (leave empty to keep it)" autocomplete="new-password" style="margin-top:8px">
    <label class="mute" style="display:block;margin-top:6px;font-size:14px"><input type="checkbox" onchange="$('hspw').type=this.checked?'text':'password'"> Show password</label>
    <p class="warn" style="font-size:14px">${w.mode==="hotspot"?"Every phone on the hotspot drops off and must join the new name (and password). This screen will stop updating until you do.":"Phones will need the new name and password next time they join the hotspot."} Print a new join card afterwards.</p>
    <div class="row"><button class="btn pri" id="hsgo">Save</button><button class="btn" onclick="closeSheet()">Cancel</button></div><p class="warn" id="hsmsg" style="display:none"></p>`;
  $("sheet").classList.add("on");
  $("hsgo").onclick=async()=>{ const n=$("hsname").value.trim(), pw=$("hspw").value, m=$("hsmsg");
    if(pw&&(pw.length<8||pw.length>63)){ m.style.display="block"; m.textContent="Passwords are 8 to 63 characters"; return; }
    try{ const j=await (await fetch("/api/hotspot",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({name:n,password:pw})})).json();
      if(j.result==="ok"){ closeSheet(); toast(w.mode==="hotspot"&&!(st&&st.local)?"Saved – join "+n+" on this phone":"Hotspot saved: "+n,6000); }
      else { m.style.display="block"; m.textContent=j.result; } }catch(e){ m.style.display="block"; m.textContent="No link to the timing Pi"; } }; }
function hotspotRow(row){ const w=st.wifi;
  return row("Timing hotspot", w.mode==="hotspot"?`<b class="ok">On</b><span class="mute"> · phones join <b>${esc(w.hs_ssid)}</b> · ${esc(hsUrl())} · always on, on the built-in Wi-Fi</span>`
    :`<b class="bad">Off</b><span class="mute"> – restart the Pi (power off and on at the wall) to bring it back</span>`,
    (st.owner&&st.owner.set&&!st.owner.open)?"":`<button class="btn" onclick="hsSheet()">Change</button>`); }
function inetWord(i){ if(i.busy) return `<b class="okb">${esc(i.busy)}…</b>`;
  if(!i.name) return `<b class="bad">No internet Wi-Fi</b><span class="mute"> – LiveHeats and updates need internet. Tap Choose to join one.</span>`;
  const net=i.net==="full"?`<span class="ok">internet ✓</span>`:i.net==="portal"?`<span class="bad">needs a sign-in page – open any website on the Pi's screen to sign in</span>`
    :i.net==="limited"||i.net==="none"?`<span class="bad">joined, but no internet</span>`:`<span class="mute">checking internet…</span>`;
  return `<b>${esc(i.name)}</b><span class="mute"> · USB Wi-Fi · </span>${net}`; }
function inetRow(row){ const i=st.inet;
  return row("Internet Wi-Fi", inetWord(i)+(i.msg?`<div class="${/^Joined|^Forgot/.test(i.msg)?"ok":"warn"}" style="margin-top:4px">${esc(i.msg)}</div>`:""),
    `<button class="btn ${i.name&&i.net==="full"?"":"pri"}" onclick="inetSheet()">Choose</button>`, !i.name&&!i.busy?"hi":""); }
let inetOpen=false, inetPick=null, inetKey="";
// ---------- remote access: Tailscale (this app from the owner's phone, anywhere) + Pi Connect (backup terminal) ----------
let remOpen="", remKey="";
function remoteRows(G,locked,row){ const r=st.remote, t=r.ts, c=r.pc, busy=r.busy, dis=busy?"disabled":"";
  const btn=(svc,act,label,cls="")=>locked?"":`<button class="btn ${cls}" ${dis} onclick="remDo('${svc}','${act}')">${label}</button>`;
  const addr=`http://${esc(t.host||r.name)}:8080`;
  let tv, tb="";
  if(!t.inst){ tv=`<span class="mute">Not installed – open this app on your phone from anywhere the kit has internet</span>`; tb=btn("ts","install","Install"); }
  else if(t.state==="Running"){ tv=`<span class="ok">On</span><span class="mute"> · from your phone: <b>${addr}</b></span>`; tb=btn("ts","off","Turn off")+(locked?"":`<button class="btn" ${dis} onclick="remSheet('ts')">Details</button>`); }
  else if(t.state==="NeedsLogin"){ tv=`<span class="warn-t">Waiting for you to approve this kit</span>`; tb=locked?"":`<button class="btn pri" onclick="remSheet('ts')">Sign in</button>`; }
  else { tv=`<span class="mute">${t.state==="Stopped"?"Off":"Installed – not signed in yet"}</span>`; tb=t.state==="Stopped"?btn("ts","on","Turn on","pri"):(locked?"":`<button class="btn pri" onclick="remSheet('ts')">Sign in</button>`); }
  G.owner+=row("Remote access", tv+(locked?`<div class="mute" style="font-size:13px">Unlock with the owner PIN to change</div>`:""), tb);
  let cv, cb="";
  if(!c.inst){ cv=`<span class="mute">Pi Connect not installed – a backup way in (a terminal in any browser) if the app ever won't open</span>`; cb=btn("pc","install","Install"); }
  else if(c.signed){ cv=`<span class="ok">Signed in</span><span class="mute"> · connect.raspberrypi.com › ${esc(r.name)} › Remote shell${c.screen?" or Screen sharing":""}</span>`; cb=btn("pc","off","Turn off"); }
  else if(c.url){ cv=`<span class="warn-t">Waiting for you to approve this kit</span>`; cb=locked?"":`<button class="btn pri" onclick="remSheet('pc')">Sign in</button>`; }
  else { cv=`<span class="mute">${c.on?"Not signed in":"Off"}</span>`; cb=locked?"":`<button class="btn pri" onclick="remSheet('pc')">Sign in</button>`; }
  G.owner+=row("Backup access", cv, cb);
  if(busy||r.msg) G.owner+=row("", busy?`<span class="mute">${esc(busy)}…</span>`:`<span class="mute">${esc(r.msg)}</span>`, ""); }
async function remDo(svc,act,extra){ const r=await post("/api/remote",Object.assign({svc,act},extra||{})); if(r!=="ok") toast(r); else { lastKey=""; await poll(); } }
function remSheet(svc){ remOpen=svc; remKey=""; remDraw(); $("sheet").classList.add("on");
  const r=st.remote; if(svc==="ts"&&r.ts.state!=="Running"&&!r.ts.url&&!r.busy) remDo("ts","signin",{name:r.name});
  if(svc==="pc"&&!r.pc.signed&&!r.pc.url&&!r.busy) remDo("pc","signin"); }
function remDraw(){ if(!remOpen) return; const r=st.remote, t=r.ts, c=r.pc; let h;
  if(remOpen==="ts"){
    if(t.state==="Running") h=`<h2>Remote access is on</h2>
      <p>This kit is <b>${esc(t.host||r.name)}</b> in your Tailscale.</p>
      <ol><li>On your phone or laptop, open the Tailscale app and make sure it's on.</li>
      <li>Open <b>http://${esc(t.host||r.name)}:8080</b>${t.ip?` – or <b>http://${esc(t.ip)}:8080</b>`:""}.</li>
      <li>Log in with the owner PIN (or the timing desk PIN) for the timing desk view.</li></ol>
      <p class="mute">Once, in the Tailscale admin page (login.tailscale.com › Machines › ${esc(t.host||r.name)} › ⋯): <b>Disable key expiry</b>, so the kit never has to sign in again.</p>
      <div class="row"><button class="btn" onclick="askYes('Sign this kit out of Tailscale? You will need to sign it in again to reach it remotely.',()=>remDo('ts','signout'),'Sign out')">Sign out</button>
      <button class="btn" onclick="closeSheet()">Close</button></div>`;
    else h=`<h2>Remote access – sign in</h2>
      <p class="mute">Tailscale links this kit to your account, so only your phones and laptops can reach it – nothing is opened to the internet. The kit needs internet for this.</p>
      <label class="mute">Kit name</label><div class="row"><input type="text" id="remname" value="${esc(r.name)}" maxlength="40" style="flex:1"><button class="btn" ${r.busy?"disabled":""} onclick="remDo('ts','signin',{name:$('remname').value})">Use</button></div>
      ${t.url?`<p><b>Scan with your phone</b> (or open the link) and approve the kit with your Tailscale account:</p>
      <div style="text-align:center">${qrSvg(t.url,220)}</div><p style="word-break:break-all"><a href="${esc(t.url)}" target="_blank" rel="noopener">${esc(t.url)}</a></p>
      <p class="mute">This page updates by itself once it's approved.</p>`:`<p class="mute">${r.busy?esc(r.busy)+"…":r.msg?esc(r.msg):"Getting the sign-in link…"}</p>`}
      <div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`;
  } else {
    if(c.signed) h=`<h2>Pi Connect is signed in</h2>
      <p>From any browser: <b>connect.raspberrypi.com</b> › ${esc(r.name)} › <b>Remote shell</b> – a terminal on the Pi, even if the app won't open.</p>
      <div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`;
    else h=`<h2>Backup access – sign in</h2>
      <p class="mute">Raspberry Pi Connect gives you a terminal on this Pi from any browser – the way in if the app itself ever stops. Sign in with a Raspberry Pi ID (free). The kit needs internet for this.</p>
      ${c.url?`<p><b>Scan with your phone</b> (or open the link), sign in and name the device <b>${esc(r.name)}</b>:</p>
      <div style="text-align:center">${qrSvg(c.url,220)}</div><p style="word-break:break-all"><a href="${esc(c.url)}" target="_blank" rel="noopener">${esc(c.url)}</a></p>
      <p class="mute">This page updates by itself once it's done.</p>`:`<p class="mute">${r.busy?esc(r.busy)+"…":r.msg?esc(r.msg):"Getting the sign-in link…"}</p>`}
      <div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`;
  }
  $("sheetin").innerHTML=h; }
function inetSheet(scan){ inetOpen=true; if(scan!==false&&(!st.inet.scanned||Date.now()/1000-st.inet.scanned>60)&&!st.inet.busy) post("/api/inet",{scan:true}); inetDraw(); $("sheet").classList.add("on"); }
function inetDraw(){ if(!inetOpen) return; const i=st.inet, bars=n=>n>=70?"▂▄▆█":n>=45?"▂▄▆":n>=25?"▂▄":"▂";
  const savedS=new Set(i.saved.map(x=>x.ssid)), near=new Set(i.scan.map(x=>x.ssid));
  if(inetPick){ const n=inetPick;
    $("sheetin").innerHTML=`<h2>Join ${esc(n.ssid||"another Wi-Fi")}</h2>
      ${n.ssid?"":`<input type="text" id="inssid" placeholder="Wi-Fi name (exactly as written)" autocomplete="off" autocapitalize="off" spellcheck="false">`}
      ${n.lock!==false?`<input type="password" id="inpw" placeholder="Wi-Fi password" autocomplete="off" style="margin-top:8px"><label class="mute" style="display:block;margin-top:6px;font-size:14px"><input type="checkbox" onchange="$('inpw').type=this.checked?'text':'password'"> Show password</label>`:`<p class="mute">Open network – no password.</p>`}
      <p class="mute" style="font-size:14px">The timing hotspot stays on while the Pi joins – you won't lose this screen. The Pi remembers this Wi-Fi and joins it by itself next time.</p>
      <div class="row"><button class="btn pri" id="ingo">Join</button><button class="btn" onclick="inetPick=null;inetDraw()">Cancel</button></div><p class="warn" id="inmsg" style="display:none"></p>`;
    $("ingo").onclick=async()=>{ const ssid=n.ssid||$("inssid").value.trim(), pw=$("inpw")?$("inpw").value:"";
      if(!ssid){ $("inmsg").style.display="block"; $("inmsg").textContent="Type the Wi-Fi name"; return; }
      const r=await post("/api/inet",{join:ssid,password:pw,hidden:!n.ssid}); if(r==="ok"){ inetPick=null; inetDraw(); } };
    return; }
  $("sheetin").innerHTML=`<h2>Internet Wi-Fi</h2>
    <p class="mute" style="margin-top:0">For LiveHeats and updates. Uses the USB Wi-Fi – the timing hotspot stays on.</p>
    <div class="ps" style="margin:6px 0 10px">${inetWord(i)}${i.msg?`<div class="${/^Joined|^Forgot/.test(i.msg)?"ok":"warn"}">${esc(i.msg)}</div>`:""}</div>
    ${i.saved.length?`<h3 style="margin:8px 0 4px">Saved</h3>${i.saved.slice().sort((a,b)=>(b.name===i.name)-(a.name===i.name)||near.has(b.ssid)-near.has(a.ssid)).map(x=>`<div class="ccrow"><span class="cn">${esc(x.name)}${x.name===i.name?` <span class="ok" style="font-weight:600">· connected</span>`:near.has(x.ssid)?` <span class="mute" style="font-weight:500">· in range</span>`:""}</span>
      ${x.name!==i.name?`<button class="btn sm" ${i.busy?"disabled":""} onclick="post('/api/inet',{use:this.dataset.n})" data-n="${esc(x.name)}">Use</button>`:""}
      <button class="btn sm" ${i.busy?"disabled":""} onclick="inetForget(this.dataset.n)" data-n="${esc(x.name)}">Forget</button></div>`).join("")}`:""}
    <h3 style="margin:12px 0 4px">Nearby ${i.busy==="Looking for Wi-Fi"?`<span class="mute" style="font-weight:500">– looking…</span>`:""}</h3>
    ${i.scan.filter(x=>!savedS.has(x.ssid)).map((x,j)=>`<div class="ccrow"><span class="cn">${esc(x.ssid)} ${x.lock?"🔒":""}</span><span class="mute" style="font-family:monospace">${bars(x.signal)}</span>
      <button class="btn sm pri" ${i.busy?"disabled":""} onclick="inetPick=st.inet.scan.find(s=>s.ssid===this.dataset.s);inetDraw()" data-s="${esc(x.ssid)}">Join</button></div>`).join("")
      ||`<p class="mute">${i.busy?"":"No other Wi-Fi found."}</p>`}
    <div class="row"><button class="btn" ${i.busy?"disabled":""} onclick="post('/api/inet',{scan:true})">Look again</button>
      <button class="btn" onclick="inetPick={ssid:'',lock:true};inetDraw()">Other (hidden) Wi-Fi…</button>
      <button class="btn" onclick="inetOpen=false;inetPick=null;closeSheet()">Close</button></div>`; }
function inetForget(n){ inetOpen=false; askYes(`Forget ${n}? The Pi won't join it by itself any more.`,async()=>{ await post("/api/inet",{forget:n}); },"Forget",false); }
function wifiAsk(to,name){ const w=st.wifi;
  const q=to==="hotspot"
    ?`Switch the Pi to the timing hotspot? Every phone and tablet loses the app until it joins the ${w.hs_ssid} Wi-Fi and opens ${hsUrl()}`
    :`Switch the Pi to ${name}? Every phone and tablet loses the app. To come back to the timing hotspot, restart the Pi (power off and on at the wall) – it always starts on the hotspot. If ${name} can't be joined, the Pi goes back to the hotspot by itself.`;
  askYes(q,async()=>{ const r=await post("/api/wifi",{to,name}); if(r==="ok") wifiGone(to==="hotspot"?w.hs_ssid:name); },"Yes, switch",false); }
function wifiGone(net){ if(st&&st.local){ toast("Switching to "+net+"…"); return; } $("sheetin").innerHTML=`<h2>Switching to ${esc(net)}…</h2><p>This screen stops updating in a few seconds. Join <b>${esc(net)}</b> on this phone or tablet, then open the app again.</p>
  <div class="row"><button class="btn" onclick="closeSheet()">Close</button></div>`; $("sheet").classList.add("on"); }
function powerAsk(a){ const off=a==="off", what="Pi", un=(st.unconfirmed||[]).length;
  askYes((off?`Power off the ${what}?`:`Restart the ${what}?`)
      +(un?` ${un} heat${un>1?"s aren't":" isn't"} confirmed yet.`:"")
      +(off?` Today's results and kit report are emailed first (if kit email is set up). Every phone loses the app – to start again, switch the power off and on at the wall.`:` Phones lose the app for about a minute, then reconnect.`),
    async()=>{ const r=await post("/api/power",{action:a}); if(r==="ok") powerGone(off,what); }, off?"Yes, power off":"Yes, restart"); }
let pwOffOpen=false, offWhat="Pi";
function offDraw(){ const p=st.poweroff; if(!p){ return; }
  const icon={sending:"…",sent:"✓",failed:"✗",held:"⏸",later:"⏳",noemail:"–"};
  const word=x=>x.state==="failed"?" – no internet or the email didn't go; it sends next time the kit is on with internet":x.state==="held"?" – waits until tomorrow (the kits' Gmail is nearly out of emails)":x.state==="noemail"?" – kit email isn't set up, they wait on the kit":"";
  const steps=(p.steps||[]).map(x=>`<div class="offstep ${x.state}"><b>${icon[x.state]||""}</b> ${esc(x.label)}${word(x)}</div>`).join("");
  if(p.phase==="sending"){
    $("sheetin").innerHTML=`<h2>Sending today's emails…</h2><p class="mute" style="margin-top:0">Don't switch off at the wall yet. Up to ${p.left} s more – then the ${offWhat} powers off by itself.</p>
      <div id="offsteps">${steps||`<div class="offstep sending"><b>…</b> Getting today's results and kit report ready</div>`}</div>
      <div class="row"><button class="btn" id="offnow" onclick="post('/api/power',{action:'off',now:true});this.disabled=true;this.textContent='Turning off…'">Turn off now</button></div>
      <p class="mute" style="font-size:13px">Turn off now is safe – anything not sent goes next time the kit is on with internet.</p>`;
  } else {
    pwOffOpen=false;
    $("sheetin").innerHTML=`<h2>Powering off…</h2>${steps?`<div id="offsteps">${steps}</div>`:""}<p>Wait about 20 seconds until the ${offWhat}'s green light stops flashing, then switch the power off at the wall.</p><p class="mute">To start again: switch the power on. The timing app and hotspot start by themselves in about a minute.</p>`;
  }
  $("sheet").classList.add("on"); }
function powerGone(off,what){ if(off){ pwOffOpen=true; offWhat=what; $("sheetin").innerHTML=`<h2>Sending today's emails…</h2><div class="offstep sending"><b>…</b> Getting today's results and kit report ready</div>`; $("sheet").classList.add("on"); return; }
  $("sheetin").innerHTML=off?`<h2>Powering off…</h2><p>Wait about 20 seconds until the ${what}'s green light stops flashing, then switch the power off at the wall.</p><p class="mute">To start again: switch the power on. The timing app and hotspot start by themselves in about a minute.</p>`
    :`<h2>Restarting…</h2><p>The app comes back in about a minute.</p>`;
  $("sheet").classList.add("on"); }
let lastKey="";
function pageKey(){
  // redraw only when something shown has changed, so taps and open sections aren't lost
  if(!st) return JSON.stringify([tab,linkDown,findMsg,tab==="history"?hist:0]);
  const k=[tab,linkDown,findMsg,st.connected,st.at_prompt,st.state,st.race,st.faults,st.lanes,st.pi_temp&&[st.pi_temp.level,Math.round(st.pi_temp.temp),st.pi_temp.max,st.pi_temp.throttled,st.pi_temp.under_volt,st.pi_temp.volt],st.batt,st.batt_cfg,st.storage,st.box&&Math.round(st.box.temp),st.batt_use,st.phones,clockBad()];
  k.push(st.remote,st.order,st.order_cmd,st.co,st.co_cmd,st.mode,st.prev,prevView,modeInfoOpen,st.role,st.official,st.test,st.test_seen,st.last_test,st.test_clash,st.confirmed,st.silent,st.box_stuck,st.practice,st.batt,st.res_flags,st.unconfirmed);
  if(tab==="race") k.push(st.pwr&&[st.pwr.d10,st.pwr.last,!!st.pwr.prev,pwPrevHide],st.setup_done,st.lanes_use,st.lanes_max,st.brand,st.join,wizOpen,joinDone,st.last_test,st.access&&st.access.net,st.sent,st.checkin,st.can_start,st.role,st.program,st.live,st.results,st.event,st.race_event,st.min_leg_s,st.app_start,finishAsk,finishSent&&Date.now()-finishSent<5000,setAsk,st.heat,st.race_heat,st.draw,st.faults_racing,st.raced,
    st.state==="RACING"&&(st.elapsed||0)<5);
  else if(tab==="results") k.push(st.results);
  else if(tab==="history") k.push(hist,queue,enterAsk,rView,rFilter,rDoneOpen,st.results,st.res_flags,st.confirmed,st.state,innerWidth>=1100);
  else if(tab==="program") k.push(prog,st.program,st.draw,st.heat,st.raced);
  else if(tab==="marshal") k.push(mUp,st.heat,st.race_heat);
  else k.push(sysPage,sysQ,st.report,st.access&&st.access.requests,st.batt,st.pi_temp,st.box,st.storage,st.backup,st.practice,st.past_events,st.join,st.brand,st.mode,st.loc,wxOpen,sysView,hxOpen,joinOpen,racedToday(),updBusy,ltOpen,st.upd_key,st.pico_upd,st.lanes,st.lanes_use,st.lanes_max,st.clubs,st.role_log,st.coach,st.wifi,st.power,st.pwr&&[st.pwr.d10,st.pwr.today,st.pwr.last],st.unconfirmed,st.brand,st.owner,st.events,st.kit,st.setup_done,st.past_events,st.update,st.program&&st.program.mode,st.raced,st.port,st.fw,st.messages,st.app,st.draw,st.access,st.join,st.me,wakeMsg,st.test_count,st.test_last,st.backup,st.batt_old);
  return JSON.stringify(k);
}
function brandBar(){ const b=(st&&st.brand)||{}; if(!b.club&&!b.event&&!b.logo) return "";
  return `<div class="brand">${b.logo?`<img src="/logo?v=${b.logo}" alt="">`:""}<span><b>${esc(b.club||"IRB Racing")}</b>${b.event?`<small>${esc(b.event)}</small>`:""}</span></div>`; }
function boardResults(res,title,final){
  // results in finishing order, big enough to read from the marshalling area
  const fl=((hist||[]).find(x=>x.race===res.race)||{}).flags||{};
  let h=`<div class="top"><div class="now">${esc(title)}</div>${fl.protest?`<span class="pill prot">Under protest</span>`:`<span class="pill ${final?"final":"prov"}">${final?"Final":"Provisional"}</span>`}</div><div class="res">`;
  const w=winT(res);
  for(const r of ranked(res)){
    const eq=drawn(res,r.lane)?"=":"", cn=crewOf(res.heat,r.lane);
    h+=`<div class="rr ${r.place===1?"first":""}" data-lane="${r.lane}"><span class="pl ${r.place&&r.place<=3?"m"+r.place:""}">${r.place?eq+r.place:"–"}</span><span class="lnno">L${r.lane}</span>
      <span>${esc(cn||"Lane "+r.lane)}</span><span class="tm">${r.place?f1(r.t_us,w):esc(r.status==="INCOMPLETE"?"Check presses":r.status)}</span></div>`;
  }
  return h+`</div>`;
}
function boardStart(ht,label,pill){
  // same rows as the results, in lane order, so at the finish each row just slides to its place
  const lbl=label?esc(label)+(ht?": ":""):"";
  let h=`<div class="top"><div class="now">${lbl}${ht?esc(heatLabel(ht)):label?"":"Racing"}</div>${pill||""}</div>`;
  if(!ht&&st.state!=="RACING") return h+`<p class="mute" style="margin:0">Lanes fill in when the officials choose the heat.</p>`;
  h+=`<div class="res">`;
  const lanes=[...new Set(st.lanes.concat(Object.keys((ht&&ht.crews)||{}).map(Number)))].sort((a,b)=>a-b);
  // before the first press: who's racing, in lane order. Then the timing tower, re-ordered on every press
  const tw=st.state==="RACING"?tower():{pressed:[],waiting:lanes}, at={};
  tw.pressed.forEach(x=>at[x.lane]=x);
  const order=tw.pressed.map(x=>x.lane).concat(lanes.filter(l=>!at[l]));
  for(const l of order){
    const x=at[l], cn=ht?crewOf(ht,l):"", sc=ht&&checkOf(ht,l)==="scratched";
    h+=`<div class="rr ${sc||(ht&&!cn)?"empty":""} ${x&&x.pos===1?"lead":""}" data-lane="${l}"><span class="pl">${x?x.pos:""}</span><span class="lnno">L${l}</span>
      <span>${esc(cn||"Lane "+l)}</span><span class="tm">${sc?"Scratched":x?esc(x.txt):""}</span></div>`;
  }
  return h+`</div>`;
}
function boardNext(ht,label){
  if(!label&&st&&st.next_break&&st.state!=="RACING"){ const b=st.next_break;
    return `<div class="card" style="margin:0;background:#fff4d6"><h2>Next: ${esc(b.label)}</h2><p style="margin:0;font-size:1.2em;font-weight:800">${b.until?"Racing resumes "+esc(b.until):b.mins?b.mins+" minutes":""}</p></div>`; }
  if(!ht) return "";
  return `<div class="card bnext" style="margin:0"><h2>${label||"Next"}: ${esc(heatLabel(ht))}</h2><div class="bnl">${
    Object.entries(ht.crews||{}).sort((a,b)=>a[0]-b[0]).map(([l,c])=>`<div><b>${l}</b> ${esc(c)}</div>`).join("")||`<p class="mute">Not drawn yet.</p>`}</div></div>`;
}
function boardNext2(a,b){ return `<div style="display:grid;gap:12px">${boardNext(a)}${b?boardNext(b,"After that"):""}</div>`; }
// bottom strip: results of finished heats, newest first. Provisional ones always stay; confirmed ones
// drop off (oldest first) when the screen is full.
function boardRecent(skipRace){
  // just the heat and event, with Provisional / Final - full results are on phones and the left side
  let list=(hist||[]).filter(r=>r.race!==skipRace);
  const conf=r=>!!(r.flags||{}).confirmed;
  if(innerWidth<700){ let n=0; list=list.filter(r=>!conf(r)||n++<4); }
  else list=list.slice(0,30);
  if(!list.length) return "";
  return `<div class="recent" id="recent"><div class="rhd">Results <span class="mute">· provisional results stay up until confirmed</span></div><div class="rgrid">${list.map(r=>{
    const c=conf(r), h=r.heat;
    return `<div class="rc ${c?"conf":"prov"}"><span class="rct">${h&&h.div?`<b>Heat ${esc(h.no)}</b><small>${esc(h.div)}${h.round?" · "+esc(h.round):""}</small>`:`<b>${esc(h?heatLabel(h):"Race "+r.race)}</b>`}</span><span class="pill ${c?"final":"prov"}">${c?"Final":"Provisional"}</span></div>`; }).join("")}</div></div>`;
}
function fitRecent(){
  const box=$("recent"); if(!box||innerWidth<700) return;
  const sp=document.querySelector(".bstrip"), lim=(sp&&getComputedStyle(sp).position==="fixed"?sp.getBoundingClientRect().top:innerHeight)-6;   // stop above the tide/UV line
  const over=()=>box.getBoundingClientRect().bottom>lim;
  // 1) drop the oldest Final ones
  while(over()){ const c=box.querySelectorAll(".rc.conf"); if(!c.length) break; c[c.length-1].remove(); }
  // 2) still too many? fold the oldest provisional ones into one tag, so the screen never scrolls
  let n=0;
  while(over()){ const c=box.querySelectorAll(".rc.prov"); if(c.length<2) break; c[c.length-1].remove(); n++;
    let m=box.querySelector(".rc.more"); if(!m){ m=document.createElement("div"); m.className="rc more"; box.querySelector(".rgrid").appendChild(m); }
    m.innerHTML=`<span class="rct"><b>+${n} more</b><small>not confirmed yet</small></span><span class="pill prov">Provisional</span>`; }
  if(!box.querySelector(".rc")||over()) box.remove();      // no room even for one: leave it off rather than half-show it
}
addEventListener("resize",()=>{ if(location.hash==="#board") lastKey=""; });
function boardTwo(left,right){ return right.replace(/<[^>]*>/g,"").trim()?`<div class="two"><div>${left}</div><div>${right}</div></div>`:`<div class="one">${left}</div>`; }
function renderBoard(){
  if(linkDown||!st.connected) { $("race").innerHTML=banner(); return; }
  const s=st.state, nx=st.next_heats||[];
  const nrows=Math.max(3,(st.lanes||[]).length,((st.results||{}).rows||[]).length);     // rows sized so every lane fits on the screen
  let h=`<div class="bd ${stripHtml()?"hasstrip":""}" style="--n:${nrows}">${brandBar()}`, skip=null;
  if(s==="DONE"&&st.results){
    // just finished: results first; then the next two heats
    const res=st.results, moved=st.heat&&(!res.heat||st.heat.heat_id!==res.heat.heat_id);
    skip=res.race;
    h+=boardTwo(boardResults(res,res.heat?heatLabel(res.heat):"Race "+res.race,st.confirmed),moved?boardNext2(st.heat,nx[0]):boardNext2(nx[0],nx[1]));
  } else if(s==="RACING"){
    h+=boardTwo(boardStart(st.race_heat||st.heat,"",`<span class="pill racing">RACING <span id="clock">${clock(st.elapsed||0)}</span></span>`),boardNext2(nx[0],nx[1]));
  } else {
    // between races: the heat on the start, then the next two
    h+=boardTwo(boardStart(st.heat,"On the start",s==="ARMED"?`<span class="pill armed">SET</span>`:""),boardNext2(nx[0],nx[1]));
  }
  // rows slide from lane order into the tower, on every press, and into finishing order
  slideRender(".bd .rr[data-lane]","full",()=>{ $("race").innerHTML=h+boardRecent(skip)+stripHtml()+`</div>`+boardQr()+homeBtn(); fitRecent(); });
}
// ---------- EMERGENCY STOP: every screen, every role, until the button on the timing box is released ----------
let esKey="", esWas=false;
function drawEstop(){
  let el=$("estopfs"); if(!el){ el=document.createElement("div"); el.id="estopfs"; el.setAttribute("role","alert"); document.body.appendChild(el); }
  const e=(st&&st.estop)||{}, on=!!e.on, off=st&&st.official!==undefined&&["master","admin","starter","marshal"].includes(st.role);
  const k=JSON.stringify([on,e.stopped,off]); if(k===esKey) return; esKey=k;
  if(on&&!esWas){ try{ navigator.vibrate&&navigator.vibrate([600,200,600,200,600]); }catch(x){} }
  esWas=on; document.body.classList.toggle("estopped",on);
  if(!on){ el.className=""; el.innerHTML=""; return; }
  el.className="on";
  el.innerHTML=`<div class="esbox"><div class="esword">STOP</div><div class="essub">Emergency stop – all crews stop racing now</div>
    ${e.stopped?`<div class="esrace">Race ${e.stopped} has been stopped. It will be re-run.</div>`:""}
    ${off?`<div class="eshelp">When it's safe, twist the red emergency stop button on the timing box to release it. Timing can't start until it's released.${e.req&&!e.stopped?" If nobody pressed it, check its wiring – GP28 (pin 34) to GND.":""}</div>`:""}</div>`;
}
function render(){
  drawEstop(); rememberTab();
  if(location.hash==="#fix"){ document.body.classList.add("board"); ["results","program","marshal","history","system"].forEach(x=>$(x).hidden=true); $("race").hidden=false;
    const k=JSON.stringify(["fix",st&&st.brand]); if(k!==lastKey){ lastKey=k; renderFix(); } return; }
  // Basic: the timing desk and the Starter get SET / GO / FINISH; everyone else gets the read-only board
  if(st&&st.mode==="basic"&&(["#board","#team","#marshalling"].includes(location.hash)||(st.role!=="master"&&!st.local&&!st.can_start))){
    document.body.classList.add("board","bxb"); ["results","program","marshal","history","system"].forEach(x=>$(x).hidden=true); $("race").hidden=false;
    const k=JSON.stringify(["basic",st.state,st.race,st.live,st.results,st.res_flags,st.prev,st.strip,st.connected,linkDown,st.test,st.lanes,st.brand,st.role,innerWidth<700]);
    if(k!==lastKey){ lastKey=k; renderBasicBoard(); } return; }
  document.body.classList.remove("bxb");
  if(location.hash==="#team"){ document.body.classList.add("board"); ["results","program","marshal","history","system"].forEach(x=>$(x).hidden=true); $("race").hidden=false;
    const k=JSON.stringify([tmView,tmView==="club"?tmData:tmView==="program"?prog:hist,tmClubs.length,linkDown,st&&st.role,st&&st.brand,tmClub(),st&&st.coach,st&&st.role_fix]); if(k!==lastKey){ lastKey=k; renderTeam(); } return; }
  if(location.hash==="#marshalling"){ document.body.classList.add("board"); ["results","program","marshal","history","system"].forEach(x=>$(x).hidden=true); $("race").hidden=false;
    const k=JSON.stringify([mUp,st&&st.brand,st&&st.next_break,st&&st.heat,st&&st.race_heat,st&&st.state,st&&st.join,linkDown,new Date().getMinutes()]); if(k!==lastKey){ lastKey=k; if(st) renderMBoard(); else $("race").innerHTML=banner(); } return; }
  if(location.hash==="#board"){ document.body.classList.add("board"); ["results","program","marshal","history","system"].forEach(x=>$(x).hidden=true); $("race").hidden=false;
    const k=JSON.stringify([st&&Object.assign({},st,{access:0,elapsed:0}),linkDown,hist]); if(k!==lastKey){ lastKey=k; if(st) renderBoard(); else $("race").innerHTML=banner(); } return; }
  if(st&&st.role==="viewer"&&!st.local){        // phones that aren't officials: the home screen
    document.body.classList.add("board"); ["results","program","marshal","history","system"].forEach(x=>$(x).hidden=true); $("race").hidden=false;
    if(wasWaiting&&!(st.me&&st.me.code)){ wasWaiting=false; toast("Request declined or timed out – ask the timing desk"); }
    if(st.me&&st.me.code) wasWaiting=true;
    const k=JSON.stringify(["home",st.me,linkDown,st.brand]); if(k!==lastKey){ lastKey=k; renderHome(); } return; }
  if(document.body.classList.contains("board")){ document.body.classList.remove("board"); tabRole="";
    ["race","results","program","marshal","history","system"].forEach(s=>$(s).hidden=(s!==tab)); lastKey=""; }
  if(st&&wasWaiting){ wasWaiting=false; justLogged=true; tabRole=""; toast("Approved – "+ROLE_NAME[st.role]); }
  if(st) applyTabs();
  drawNext(); drawTestFS();
  const sb=$("sbadge"); if(sb&&st){ const n=st.access?st.access.requests.length:0; sb.innerHTML=n?`<span class="badge">${n}</span>`:""; }
  const pb=$("pbadge"); if(pb&&st){ const w=st.program&&(st.program.warn||(st.program.mode==null&&st.official)); pb.innerHTML=w?`<span class="badge">!</span>`:""; }
  const qb=$("qbadge"); if(qb&&st){ const n=st.official?st.queue_n:0; qb.innerHTML=n?`<span class="badge">${n}</span>`:""; }
  const k=pageKey(); if(k===lastKey) return;
  const ae=document.activeElement;      // don't redraw under someone typing (note, name, PIN)
  if(ae&&(ae.tagName==="TEXTAREA"||ae.tagName==="INPUT")&&$(tab)&&$(tab).contains(ae)) return;
  lastKey=k;
  if(tab==="race") renderRace();
  else if(tab==="results") renderResults();
  else if(tab==="program") renderProgram();
  else if(tab==="marshal") renderMarshal();
  else if(tab==="history") renderHistory();
  else renderSystem();
}
async function poll(){
  const stop=new AbortController(), t=setTimeout(()=>stop.abort(),3000);
  try{ const t0=Date.now(), r=await fetch("/api/state",{signal:stop.signal}); st=await r.json(); linkDown=false;
    if(st.now_ms) clockOff=Math.round((st.now_ms-(t0+Date.now())/2)/1000); }
  catch(e){ linkDown=true; }
  clearTimeout(t);
  if(linkDown){ failN++; if(failN>=4&&Date.now()-findAt>8000) findKit(); } else { failN=0; findMsg=""; kitRemember(); }
  if((tab==="history"||location.hash==="#board")&&Date.now()-histAt>3000) await loadHist();
  if(tab==="program"&&st&&(Date.now()-progAt>3000||progState()!==progSeen)) await loadProg();
  if((tab==="marshal"||location.hash==="#marshalling")&&st&&Date.now()-mAt>2500) await loadMarshal();
  if(location.hash==="#team"&&Date.now()-tmAt>((tmData&&(tmData.upcoming||[]).some(u=>u.alert))?2500:5000)){ tmAt=Date.now(); if(tmView==="program") await loadProg(); else if(tmView==="results") await loadHist(); else await loadTeam(); }
  if(!holding) render();
  if(pwOffOpen&&st&&!linkDown) offDraw();
  if(remOpen&&st&&st.remote&&$("sheet").classList.contains("on")){ const k=JSON.stringify(st.remote); if(k!==remKey){ remKey=k; remDraw(); } }
  if(inetOpen&&!inetPick&&st&&st.inet&&$("sheet").classList.contains("on")){ const k=JSON.stringify(st.inet); if(k!==inetKey){ inetKey=k; inetDraw(); } }
  const c=$("clock"); if(c&&st&&!linkDown) c.textContent=clock(st.elapsed||0);
  setTimeout(poll, tab==="race"&&st&&st.state==="RACING"?100:400);
}
poll();
