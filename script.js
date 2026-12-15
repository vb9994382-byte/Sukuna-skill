const c=document.getElementById('c'),x=c.getContext('2d'),v=document.getElementById('v'),hud=document.getElementById('hud');
let W,H;const rs=()=>{W=c.width=innerWidth;H=c.height=innerHeight};rs();addEventListener('resize',rs);
const snap=document.createElement('canvas'),sx=snap.getContext('2d');
const cl=(a,b=0,d=1)=>Math.min(d,Math.max(b,a)),rn=(a,b)=>a+Math.random()*(b-a);
const pt=l=>[(1-l.x)*W,l.y*H],dd=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
let hands=[],domain=false,domT=0,domA=0,shake=0,flash=0,last=0;
let g=-2,gc=-2,gcT=0,gS=0,sg=0,domCool=0,signing=false,sgPos=[0,0];
let P=[],S=[],R=[],A=[],vinh=null,split=null,prevQ=null,red=false,lastS=0,lastArrow=0,fireOn=0,firePos=[0,0],hudT=0;

function fing(h){const w=h[0];
 const e=[8,12,16,20].map(t=>dd(h[t],w)>dd(h[t-2],w)*1.2);
 const th=dd(h[4],h[17])>dd(h[3],h[17])*1.2;
 const k=e.filter(Boolean).length;
 if(k===4)return th?5:4;
 if(k===0)return 0;
 if(k===1&&e[0])return 1;
 if(k===2&&e[0]&&e[1])return 2;
 if(k===3&&e[0]&&e[1]&&e[2])return 3;
 return -1}
const palm=h=>{const p=[0,5,9,17].map(i=>pt(h[i]));return[p.reduce((a,b)=>a+b[0],0)/4,p.reduce((a,b)=>a+b[1],0)/4]};

function burst(px,py,n,sp,ty){for(let i=0;i<n&&P.length<1800;i++){const a=rn(0,6.283),s=rn(0,sp);P.push({x:px,y:py,vx:Math.cos(a)*s,vy:Math.sin(a)*s,l:0,m:rn(.4,1),s:rn(3,9),ty})}}
function rndSlash(life=450){const cx=rn(0,W),cy=rn(0,H),a=rn(0,6.283),L=rn(.5,1.1)*W;
 S.push({a:[cx-Math.cos(a)*L/2,cy-Math.sin(a)*L/2],b:[cx+Math.cos(a)*L/2,cy+Math.sin(a)*L/2],t0:performance.now(),life,w:rn(2,5)})}
function slashLine(a,b,al,w){x.save();x.lineCap='round';x.globalCompositeOperation='lighter';x.shadowColor='#f00';x.shadowBlur=30;
 x.strokeStyle=`rgba(255,30,30,${al})`;x.lineWidth=w*3;x.beginPath();x.moveTo(...a);x.lineTo(...b);x.stroke();
 x.shadowBlur=8;x.strokeStyle=`rgba(255,255,255,${al})`;x.lineWidth=w;x.stroke();x.restore()}

function toggleDomain(t){domain=!domain;domT=t;if(domain){flash=1;shake=50;R.push({x:W/2,y:H*.6,t0:t});for(let i=0;i<14;i++)setTimeout(()=>rndSlash(500),i*90)}else{red=false}}
function boom(p,t){fireOn=0;flash=1;shake=60;R.push({x:p[0],y:p[1],t0:t});burst(p[0],p[1],260,900,'e');burst(p[0],p[1],60,1200,'s')}
function buildVinh(t){
 const L={V:[[0,0,.5,1],[.5,1,1,0]],I:[[.5,0,.5,1]],N:[[0,1,0,0],[0,0,1,1],[1,1,1,0]],H:[[0,0,0,1],[1,0,1,1],[0,.5,1,.5]]};
 const hh=Math.min(H*.4,W*.2),w=hh*.75,gap=hh*.3,x0=(W-(4*w+3*gap))/2,y0=H/2-hh/2,segs=[];let i=0;
 "VINH".split('').forEach((ch,li)=>L[ch].forEach(s=>{const ox=x0+li*(w+gap);
  segs.push({a:[ox+s[0]*w,y0+s[1]*hh],b:[ox+s[2]*w,y0+s[3]*hh],ts:t+i*230,f:false});i++}));
 vinh={t0:t,segs,end:t+i*230+200}}
function launchArrow(h,t){const p=palm(h),m=pt(h[9]),w=pt(h[0]);
 A.push({x:p[0],y:p[1],ang:Math.atan2(m[1]-w[1],m[0]-w[0]),t0:t,sp:1500});shake=Math.max(shake,15);flash=.4}

function logic(t,dt){
 // chạm hai tay = lãnh địa
 signing=false;
 if(hands.length===2){const a=hands[0],b=hands[1];
  if(dd(a[12],b[12])<.12&&dd(a[8],b[8])<.2&&dd(a[0],b[0])<.35){signing=true;
   sgPos=pt({x:(a[12].x+b[12].x)/2,y:(a[12].y+b[12].y)/2});
   if(!sg)sg=t;if(t-sg>600&&t>domCool){toggleDomain(t);domCool=t+3000;sg=0}}}
 if(!signing)sg=0;
 // cử chỉ ổn định
 let ng=hands.length?fing(hands[0]):-2;
 if(ng!==gc){gc=ng;gcT=t}
 if(t-gcT>160&&gc!==g){g=gc;gS=t;if(domain&&g===3)buildVinh(t)}
 if(!domain||!hands.length||signing){red=false;prevQ=null;return}
 const h=hands[0],T=t-gS;
 if(g===1){const q=pt(h[8]);let sp=0,ang=0;
  if(prevQ){sp=Math.hypot(q[0]-prevQ[0],q[1]-prevQ[1])/dt;ang=Math.atan2(q[1]-prevQ[1],q[0]-prevQ[0])}
  prevQ=q;red=T>1000;
  if(red&&!split&&(sp>W*1.6||T>3200)){
   if(sp<=W*1.6)ang=rn(-.5,.5);
   sx.canvas.width=W;sx.canvas.height=H;sx.drawImage(c,0,0);
   split={t0:t,px:q[0],py:q[1],a:ang};flash=1;shake=35;gS=t+1000;red=false}
 }else{prevQ=null;red=false}
 if(g===2&&t-lastS>70){lastS=t;rndSlash();shake=Math.max(shake,12)}
 if(g===4){if(T>600&&t-lastArrow>1600){lastArrow=t;launchArrow(h,t)}}
 if(g===0&&fireOn&&t-fireOn<2500)boom(firePos,t);
 hands.forEach(hh=>{if(fing(hh)===5){fireOn=t;firePos=palm(hh);
  [0,2,4,5,8,9,12,13,16,17,20].forEach(i=>{const p=pt(hh[i]);
   for(let k=0;k<2;k++)P.push({x:p[0]+rn(-6,6),y:p[1],vx:rn(-40,40),vy:-rn(80,260),l:0,m:rn(.5,1.1),s:rn(8,20),ty:'f'})})}});
}

function shrine(a,t){
 x.save();x.globalAlpha=a;
 let gr=x.createRadialGradient(W/2,H*.6,H*.1,W/2,H/2,Math.max(W,H)*.75);
 gr.addColorStop(0,'rgba(90,0,0,.3)');gr.addColorStop(1,'rgba(12,0,0,.88)');x.fillStyle=gr;x.fillRect(0,0,W,H);
 gr=x.createLinearGradient(0,H*.85,0,H);gr.addColorStop(0,'rgba(130,0,0,0)');gr.addColorStop(1,'rgba(170,0,0,.85)');x.fillStyle=gr;x.fillRect(0,H*.85,W,H*.15);
 const cx=W/2,by=H*.93,s=Math.min(W,H)/750;
 x.fillStyle='rgba(8,0,0,.93)';x.shadowColor='#f00';x.shadowBlur=30;
 x.fillRect(cx-180*s,by-40*s,360*s,40*s);x.fillRect(cx-100*s,by-390*s,200*s,350*s);
 for(let i=-2;i<=2;i++)x.fillRect(cx+i*80*s-9*s,by-195*s,18*s,155*s);
 [[235,195],[175,295],[115,390]].forEach(([hw,y])=>{const by2=by-y*s;
  x.beginPath();x.moveTo(cx-(hw+45)*s,by2);x.quadraticCurveTo(cx-hw*s,by2-12*s,cx-hw*.5*s,by2-48*s);
  x.lineTo(cx+hw*.5*s,by2-48*s);x.quadraticCurveTo(cx+hw*s,by2-12*s,cx+(hw+45)*s,by2);
  x.lineTo(cx+hw*s,by2+14*s);x.lineTo(cx-hw*s,by2+14*s);x.closePath();x.fill()});
 x.shadowBlur=0;x.fillStyle='#d9d0c0';x.beginPath();x.arc(cx,by-480*s,30*s,0,6.283);x.fill();
 x.fillStyle='#200';x.beginPath();x.arc(cx-11*s,by-482*s,7*s,0,6.283);x.arc(cx+11*s,by-482*s,7*s,0,6.283);x.fill();
 x.restore();
 // chữ
 x.save();x.textAlign='center';x.shadowColor='#f00';x.shadowBlur=22;x.fillStyle='#ff3030';
 const ti=t-domT;
 if(ti<3200){x.globalAlpha=cl(ti/300)*cl((3200-ti)/600)*a;x.font=`900 ${Math.min(W*.16,160)}px serif`;x.fillText('領域展開',W/2,H*.3);
  x.font=`${Math.min(W*.05,48)}px serif`;x.fillText('伏魔御廚子',W/2,H*.3+Math.min(W*.07,70))}
 x.restore()}

function render(t,dt){
 x.save();
 if(shake>.5){x.translate(rn(-shake,shake)/2,rn(-shake,shake)/2);shake*=.9}
 // chém đứt đôi
 if(split){const t1=t-split.t0;
  if(t1>1900)split=null;else{
   const off=t1<300?90*(t1/300):90*(1-cl((t1-300)/1500)),{px,py,a}=split;
   x.fillStyle='#000';x.fillRect(0,0,W,H);
   const dx=Math.cos(a),dy=Math.sin(a),L=Math.hypot(W,H)*2;
   x.save();x.globalCompositeOperation='lighter';x.strokeStyle=`rgba(255,20,20,${cl(1-t1/1500)})`;x.lineWidth=40+off*.6;x.shadowColor='#f00';x.shadowBlur=60;
   x.beginPath();x.moveTo(px-dx*L,py-dy*L);x.lineTo(px+dx*L,py+dy*L);x.stroke();x.restore();
   [1,-1].forEach(sg2=>{const nx=-dy*sg2,ny=dx*sg2;x.save();x.beginPath();
    x.moveTo(px-dx*L,py-dy*L);x.lineTo(px+dx*L,py+dy*L);x.lineTo(px+dx*L+nx*L,py+dy*L+ny*L);x.lineTo(px-dx*L+nx*L,py-dy*L+ny*L);x.closePath();x.clip();
    x.translate(nx*off,ny*off);x.drawImage(snap,0,0);x.restore()});
   if(t1<500)slashLine([px-dx*L,py-dy*L],[px+dx*L,py+dy*L],1-t1/500,6)}}
 // lãnh địa
 domA+=((domain?1:0)-domA)*Math.min(1,dt*3);
 if(domA>.02){shrine(domA,t);if(domain&&Math.random()<dt*2.5)rndSlash(380)}
 // đường chém
 S=S.filter(s=>t-s.t0<s.life);
 S.forEach(s=>{const p=(t-s.t0)/s.life,e=cl(p*5);
  slashLine(s.a,[s.a[0]+(s.b[0]-s.a[0])*e,s.a[1]+(s.b[1]-s.a[1])*e],1-p,s.w*(1-p*.5))});
 // chữ VINH
 if(vinh){const fade=cl((vinh.end+2200-t)/600);
  if(fade<=0)vinh=null;else vinh.segs.forEach(s=>{if(t<s.ts)return;
   if(!s.f){s.f=true;shake=Math.max(shake,14);burst(s.a[0],s.a[1],14,350,'s')}
   const p=cl((t-s.ts)/200),b=[s.a[0]+(s.b[0]-s.a[0])*p,s.a[1]+(s.b[1]-s.a[1])*p];
   slashLine(s.a,b,fade,Math.max(6,H*.012))})}
 // mũi tên đỏ
 A=A.filter(a=>a.x>-500&&a.x<W+500&&a.y>-500&&a.y<H+500);
 A.forEach(a=>{a.x+=Math.cos(a.ang)*a.sp*dt;a.y+=Math.sin(a.ang)*a.sp*dt;
  for(let i=0;i<4;i++)P.push({x:a.x-Math.cos(a.ang)*rn(0,300),y:a.y-Math.sin(a.ang)*rn(0,300)+rn(-8,8),vx:rn(-30,30),vy:rn(-60,20),l:0,m:rn(.3,.7),s:rn(6,14),ty:'f'});
  x.save();x.translate(a.x,a.y);x.rotate(a.ang);x.globalCompositeOperation='lighter';x.shadowColor='#f40';x.shadowBlur=40;
  const lg=x.createLinearGradient(-400,0,0,0);lg.addColorStop(0,'rgba(255,0,0,0)');lg.addColorStop(.7,'#f22');lg.addColorStop(1,'#ffc060');
  x.fillStyle=lg;x.beginPath();x.moveTo(-400,0);x.lineTo(-30,-9);x.lineTo(-30,-26);x.lineTo(70,0);x.lineTo(-30,26);x.lineTo(-30,9);x.closePath();x.fill();x.restore()});
 // hạt lửa
 x.save();x.globalCompositeOperation='lighter';
 P=P.filter(p=>(p.l+=dt)<p.m);
 P.forEach(p=>{const k=1-p.l/p.m;p.x+=p.vx*dt;p.y+=p.vy*dt;if(p.ty==='e'){p.vx*=.97;p.vy=p.vy*.97+60*dt}
  x.fillStyle=p.ty==='s'?`rgba(255,255,255,${k})`:`hsla(${8+k*45},100%,${45+k*15}%,${k*.85})`;
  x.beginPath();x.arc(p.x,p.y,p.s*(p.ty==='f'?k+.2:1),0,6.283);x.fill()});
 // sóng nổ
 R=R.filter(r=>t-r.t0<900);
 R.forEach(r=>{const p=(t-r.t0)/900,rad=p*Math.max(W,H)*.7;
  const gr=x.createRadialGradient(r.x,r.y,0,r.x,r.y,rad);gr.addColorStop(0,`rgba(255,200,80,${1-p})`);gr.addColorStop(.6,`rgba(255,60,0,${(1-p)*.6})`);gr.addColorStop(1,'rgba(255,0,0,0)');
  x.fillStyle=gr;x.beginPath();x.arc(r.x,r.y,rad,0,6.283);x.fill();
  x.strokeStyle=`rgba(255,255,255,${1-p})`;x.lineWidth=8*(1-p)+1;x.beginPath();x.arc(r.x,r.y,rad,0,6.283);x.stroke()});
 x.restore();
 // vòng chụm tay / ngón tay đỏ / nạp mũi tên
 if(signing&&sg){x.strokeStyle='#ff3030';x.shadowColor='#f00';x.shadowBlur=20;x.lineWidth=5;x.beginPath();x.arc(sgPos[0],sgPos[1],40,-1.57,-1.57+6.283*cl((t-sg)/600));x.stroke();x.shadowBlur=0}
 if(domain&&hands.length&&!signing){const h=hands[0],T=t-gS;
  if(g===1){const q=pt(h[8]);
   if(T>=0&&T<1000){x.strokeStyle='#ff6060';x.lineWidth=4;x.beginPath();x.arc(q[0],q[1],26,-1.57,-1.57+6.283*T/1000);x.stroke()}
   if(red){x.save();x.globalCompositeOperation='lighter';const gr=x.createRadialGradient(q[0],q[1],0,q[0],q[1],70);
    gr.addColorStop(0,'rgba(255,255,255,.9)');gr.addColorStop(.25,'rgba(255,20,20,.9)');gr.addColorStop(1,'rgba(255,0,0,0)');x.fillStyle=gr;x.beginPath();x.arc(q[0],q[1],70,0,6.283);x.fill();x.restore()}}
  if(g===4&&T<600){const p=palm(h),r=12+60*T/600;x.save();x.globalCompositeOperation='lighter';
   const gr=x.createRadialGradient(p[0],p[1],0,p[0],p[1],r);gr.addColorStop(0,'rgba(255,220,120,.9)');gr.addColorStop(1,'rgba(255,0,0,0)');x.fillStyle=gr;x.beginPath();x.arc(p[0],p[1],r,0,6.283);x.fill();x.restore()}}
 x.restore();
 if(flash>.01){x.fillStyle=`rgba(255,${flash>.6?230:60},${flash>.6?200:40},${flash*.75})`;x.fillRect(0,0,W,H);flash*=.88}
}

function frame(t){
 const dt=Math.min(.05,(t-last)/1000||.016);last=t;
 x.setTransform(1,0,0,1,0,0);
 x.save();x.translate(W,0);x.scale(-1,1);
 if(v.readyState>=2)x.drawImage(v,0,0,W,H);else{x.fillStyle='#111';x.fillRect(0,0,W,H)}
 x.restore();
 logic(t,dt);render(t,dt);
 if(t-hudT>200){hudT=t;
  const names={'-2':'không thấy tay',0:'nắm tay',1:'1 ngón',2:'2 ngón',3:'3 ngón',4:'4 ngón',5:'5 ngón','-1':'…'};
  hud.innerHTML=`Lãnh địa: <b>${domain?'ĐANG MỞ':'chưa mở – chụm 2 tay'}</b> | Cử chỉ: ${names[g]}<br>`+
  (domain?'1 ngón (giữ 1s → đỏ → vung) = chém đôi · 2 = chém liên tục · 3 = VINH · 4 = mũi tên · 5 → nắm = nổ':'Chụm hai bàn tay (đầu ngón giữa chạm nhau) để mở lãnh địa')}
 requestAnimationFrame(frame)}

addEventListener('keydown',e=>{if(e.key==='d'||e.key==='D')toggleDomain(performance.now())});
document.getElementById('go').onclick=async()=>{
 const err=document.getElementById('err');
 try{
  const hs=new Hands({locateFile:f=>`https://cdn.jsdelivr.net/npm/@mediapipe/hands@0.4.1646424915/${f}`});
  hs.setOptions({maxNumHands:2,modelComplexity:1,minDetectionConfidence:.6,minTrackingConfidence:.5});
  hs.onResults(r=>{hands=r.multiHandLandmarks||[]});
  v.srcObject=await navigator.mediaDevices.getUserMedia({video:{width:960,height:540,facingMode:'user'},audio:false});
  await v.play();document.getElementById('start').style.display='none';
  (async function pump(){if(v.readyState>=2)await hs.send({image:v});requestAnimationFrame(pump)})();
  requestAnimationFrame(frame);
 }catch(e){err.textContent='Không bật được camera hoặc tải MediaPipe: '+e.message+'. Hãy mở file bằng Chrome/Edge, cho phép camera và bật internet.'}
};
