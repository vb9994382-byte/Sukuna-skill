const c=document.getElementById('c'),x=c.getContext('2d'),v=document.getElementById('v'),hud=document.getElementById('hud');
let W,H,sc=1,vw=640,vh=480,AR=1.33,offX=0,offY=0,dw=1,dh=1;
const MOB=/Android|iPhone|iPad|iPod|Mobile/i.test(navigator.userAgent)||(navigator.maxTouchPoints>1&&innerWidth<900),MAXP=MOB?800:1800;
const rs=()=>{const d=Math.min(devicePixelRatio||1,MOB?1.5:1.25);W=c.width=Math.round(innerWidth*d);H=c.height=Math.round(innerHeight*d);sc=Math.min(2,Math.max(.6,Math.min(W,H)/650))};
rs();addEventListener('resize',rs);addEventListener('orientationchange',()=>setTimeout(rs,300));
const snap=document.createElement('canvas'),sx=snap.getContext('2d');
const cl=(a,b=0,d=1)=>Math.min(d,Math.max(b,a)),rn=(a,b)=>a+Math.random()*(b-a);
const pt=l=>[W-(offX+l.x*dw),offY+l.y*dh],dd=(a,b)=>Math.hypot((a.x-b.x)*AR,a.y-b.y);
let CR=[],RN=[],blk=0,KJ=[],RL=[],TR=[],hs=0,inv=0,lastPop=0,domLanded=false,ASH=[],introT=0,NAME='VINH',lastBoom=-1e9,CT=[],aim=null,arrowCh=0,arrowCool=0,burning=[],lastBurn=[],fireRamp=0;
let ready=false,showSk=true,detCnt=0,detRate=0,detLast=0;
let hands=[],domain=false,domT=0,domA=0,shake=0,flash=0,last=0;
let g=-2,gc=-2,gcT=0,gS=0,sg=0,domCool=0,signing=false,sgPos=[0,0];
let P=[],S=[],R=[],A=[],vinh=null,split=null,prevQ=null,red=false,lastS=0,lastArrow=0,fireOn=0,firePos=[0,0],hudT=0;

function gOf(e){const k=e.slice(1).filter(Boolean).length;
 if(k===4)return e[0]?5:4;
 if(k===0)return 0;
 if(k===1&&e[1])return 1;
 if(k===2&&e[1]&&e[2])return 2;
 if(k===3&&e[1]&&e[2]&&e[3])return 3;
 return -1}
const fingE=h=>h.e||[0,0,0,0,0],fing=h=>gOf(fingE(h));
const V=l=>[l.x*vw,l.y*vh,l.z*vw],sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],len=a=>Math.hypot(a[0],a[1],a[2]);
const ang3=(a,b,d)=>{const u=sub(a,b),w=sub(d,b);return Math.acos(cl((u[0]*w[0]+u[1]*w[1]+u[2]*w[2])/(len(u)*len(w)||1),-1,1))*57.2958};
const FB=[0,[5,6,7,8],[9,10,11,12],[13,14,15,16],[17,18,19,20]];
function rawScores(h){const p=h.map(V),w=p[0],o=[];
 for(let f=1;f<5;f++){const[m,i,d,t]=FB[f];
  const a1=ang3(p[m],p[i],p[d]),a2=ang3(p[i],p[d],p[t]),r=len(sub(p[t],w))/len(sub(p[m],w));
  o.push(.4*cl((a1-110)/50)+.2*cl((a2-120)/45)+.4*cl((r-1.1)/.5))}
 const a=ang3(p[2],p[3],p[4]),q=len(sub(p[4],p[5]))/len(sub(p[5],p[17]));
 o.unshift(.5*cl((a-125)/40)+.5*cl((q-.6)/.6));return o}
let sm=[],st=[],hist=[],cand=-2;
function processHands(list){
 hands=list.slice().sort((a,b)=>a[0].x-b[0].x);
 hands.forEach((h,i)=>{const r=rawScores(h);
  if(!sm[i]){sm[i]=r.slice();st[i]=r.map(o=>o>.5)}
  else r.forEach((o,k)=>{sm[i][k]=sm[i][k]*.5+o*.5;st[i][k]=st[i][k]?sm[i][k]>(k?.4:.3):sm[i][k]>(k?.6:.5)});
  h.e=st[i].slice();h.sc=sm[i].slice()});
 sm.length=st.length=hands.length;
 const gn=hands.length?gOf(hands[0].e):-2;
 if(gn===-2){hist=[];cand=-2;return}
 hist.push(gn);if(hist.length>7)hist.shift();
 const cnt={};hist.forEach(o=>cnt[o]=(cnt[o]||0)+1);
 const best=Object.keys(cnt).sort((a,b)=>cnt[b]-cnt[a])[0];
 if(cnt[best]>=Math.min(5,hist.length))cand=+best}
const palm=h=>{const p=[0,5,9,17].map(i=>pt(h[i]));return[p.reduce((a,b)=>a+b[0],0)/4,p.reduce((a,b)=>a+b[1],0)/4]};

function burst(px,py,n,sp,ty){for(let i=0;i<n&&P.length<MAXP;i++){const a=rn(0,6.283),s=rn(0,sp);P.push({x:px,y:py,vx:Math.cos(a)*s,vy:Math.sin(a)*s,l:0,m:rn(.4,1),s:rn(3,9)*sc,ty})}}
function rndSlash(life=450,v=1,wm=1,tear=false){sfxSlash(v);if(tear){sfxTear(v);shake=Math.max(shake,10+8*v)}const cx=rn(0,W),cy=rn(0,H),a=rn(0,6.283),L=rn(.5,1.1)*W;
 S.push({a:[cx-Math.cos(a)*L/2,cy-Math.sin(a)*L/2],b:[cx+Math.cos(a)*L/2,cy+Math.sin(a)*L/2],t0:performance.now(),life,w:rn(3,7)*wm,tear,jit:Array.from({length:60},()=>rn(-1,1))})}
function blade(a,b,w,col,al){const mx=(a[0]+b[0])/2,my=(a[1]+b[1])/2,dx=b[0]-a[0],dy=b[1]-a[1],L=Math.hypot(dx,dy)||1,nx=-dy/L*w,ny=dx/L*w;
 x.globalAlpha=Math.max(0,al);x.fillStyle=col;x.beginPath();x.moveTo(a[0],a[1]);
 x.quadraticCurveTo(mx+nx,my+ny,b[0],b[1]);x.quadraticCurveTo(mx-nx,my-ny,a[0],a[1]);x.fill()}
function slashLine(a,b,al,w){x.save();x.globalCompositeOperation='lighter';
 x.shadowColor='#ff0030';x.shadowBlur=MOB?14:34;blade(a,b,w*2.8,'rgba(255,0,48,.6)',al);
 x.shadowBlur=0;blade(a,b,w*1.4,'rgba(255,70,90,.95)',al);
 x.shadowColor='#fff';x.shadowBlur=MOB?4:10;blade(a,b,w*.6,'#fff',al);x.restore()}
function shards(px,py,n,sp){for(let i=0;i<n&&P.length<MAXP;i++){const a=rn(0,6.283),q=rn(.3,1)*sp;
 P.push({x:px,y:py,vx:Math.cos(a)*q,vy:Math.sin(a)*q-sp*.3,l:0,m:rn(.8,1.6),s:rn(8,22)*sc,ty:'d',r:rn(0,6.28),vr:rn(-9,9)})}}

function toggleDomain(t){domain=!domain;domT=t;RN=[];domLanded=false;if(domain)domA=1;
 if(domain){sfxDomain();drone(true);inv=2;RL.push({x:W/2,y:H*.6,t0:t})}else{sfxDomainOff();drone(false)}
 if(domain){flash=1;blk=1;shake=55;R.push({x:W/2,y:H*.6,t0:t});shards(W/2,H*.6,MOB?10:20,800*sc);for(let i=0;i<18;i++)setTimeout(()=>rndSlash(520,.5),i*80)}else{red=false}}
function boom(p,t){if(t-lastBoom<500)return;lastBoom=t;fireOn=0;flash=1;shake=70;setTimeout(()=>{blk=1},90);RL.push({x:p[0],y:p[1],t0:t});pop('爆',p[0],p[1],Math.min(W,H)*.3,1100);inv=2;hs=t+130;sfxBoom();
 for(let i=0;i<(MOB?14:30)&&P.length<MAXP;i++)P.push({x:p[0]+rn(-40,40)*sc,y:p[1]+rn(-40,40)*sc,vx:rn(-160,160)*sc,vy:rn(-200,40)*sc,l:0,m:rn(1.2,2.2),s:rn(30,70)*sc,ty:'k'});
 R.push({x:p[0],y:p[1],t0:t});burst(p[0],p[1],MOB?150:260,900*sc,'e');burst(p[0],p[1],MOB?30:60,1300*sc,'s');shards(p[0],p[1],MOB?14:28,1000*sc);
 const n=MOB?8:14;for(let i=0;i<n;i++){const a=i/n*6.283+rn(-.2,.2),L=Math.max(W,H);S.push({a:[p[0],p[1]],b:[p[0]+Math.cos(a)*L,p[1]+Math.sin(a)*L],t0:t,life:700,w:rn(4,9),tear:i<(MOB?2:4),jit:Array.from({length:60},()=>rn(-1,1))})}}
function buildVinh(t){
 const chars=NAME.split(''),adv=c=>c===' '?.45:(GW[c]||1),lu=cs=>cs.reduce((a,c)=>a+adv(c)*.7,0)+Math.max(0,cs.length-1)*.28;
 const m=Math.ceil(chars.length/2),lines=chars.length>5?[chars.slice(0,m),chars.slice(m)]:[chars];
 const mu=Math.max(...lines.map(lu)),hh=Math.min(lines.length>1?H*.2:H*.4,W*.92/mu),gap=hh*.35,tot=lines.length*hh+(lines.length-1)*gap,segs=[];
 lines.forEach((cs,li)=>{let ox=(W-lu(cs)*hh)/2;const y0=H/2-tot/2+li*(hh+gap);
  cs.forEach(c=>{const wl=adv(c)*.7*hh;(GLY[c]||'').split(';').filter(Boolean).forEach(st=>{const pts=st.split(' ').map(p=>p.split(',').map(Number));
   for(let i=1;i<pts.length;i++)segs.push({a:[ox+pts[i-1][0]*wl,y0+pts[i-1][1]*hh],b:[ox+pts[i][0]*wl,y0+pts[i][1]*hh],f:false})});ox+=wl+hh*.28})});
 const n=Math.max(1,segs.length),dl=Math.min(230,2200/n),du=Math.min(200,Math.max(70,dl*1.8));
 segs.forEach((s2,i)=>{s2.ts=t+i*dl;s2.du=du});
 vinh={t0:t,segs,end:t+n*dl+du,sw:Math.max(7,hh*.11)}}

function launchArrow(h,t){const a0=aim||{x:W/2,y:H*.6,ang:-1.2},sp=1300*sc*(domain?1.15:1);
 (domain?[-.3,0,.3]:[0]).forEach(o=>{const an=a0.ang+o;A.push({x:a0.x,y:a0.y,vx:Math.cos(an)*sp,vy:Math.sin(an)*sp,t0:t,bn:0,max:domain?18:7,lx:a0.x,ly:a0.y})});
 arrowCh=0;arrowCool=t+1200;shake=Math.max(shake,24);flash=.4;R.push({x:a0.x,y:a0.y,t0:t});RL.push({x:a0.x,y:a0.y,t0:t});sfxArrow();pop('開',a0.x,a0.y,Math.min(W,H)*.2,800)}

function logic(t,dt){
 // chạm hai tay = lãnh địa
 signing=false;burning=[];
 if(hands.length===2){const a=hands[0],b=hands[1],sz=(dd(a[0],a[9])+dd(b[0],b[9]))/2;
  if(dd(a[12],b[12])<.9*sz&&dd(a[8],b[8])<1.5*sz&&dd(a[0],b[0])<3*sz){signing=true;
   sgPos=pt({x:(a[12].x+b[12].x)/2,y:(a[12].y+b[12].y)/2});
   if(!sg){sg=t;sfxSign()}if(t-sg>500&&t>domCool){toggleDomain(t);domCool=t+3000;sg=0}}}
 if(!signing)sg=0;
 // cử chỉ ổn định
 let ng=cand;
 if(ng!==gc){gc=ng;gcT=t}
 if(t-gcT>60&&gc!==g){const og=g;g=gc;gS=t;onGesture(t,og)}
 if(!hands.length||signing){red=false;prevQ=null;arrowCh=Math.max(0,arrowCh-dt*2);return}
 const h=hands[0],T=t-gS;
 if(g===1&&slashOK()){const q=pt(h[8]);let sp=0,ang=0;
  if(prevQ){sp=Math.hypot(q[0]-prevQ[0],q[1]-prevQ[1])/dt;ang=Math.atan2(q[1]-prevQ[1],q[0]-prevQ[0])}
  prevQ=q;const wr=red;red=T>1000;if(red&&!wr)sfxRed();
  if(red&&!split&&(sp>W*1.2||T>1800)){
   if(sp<=W*1.2)ang=rn(-.5,.5);
   sx.canvas.width=W;sx.canvas.height=H;sx.drawImage(c,0,0);
   split={t0:t,px:q[0],py:q[1],a:ang};flash=.5;shake=40;gS=t+1000;red=false;shards(q[0],q[1],(MOB?14:26)*(domain?2:1),900*sc);R.push({x:q[0],y:q[1],t0:t});RL.push({x:q[0],y:q[1],t0:t});pop('斬',q[0]+rn(-.15,.15)*W,q[1]-H*.14,Math.min(W,H)*.22);inv=2;hs=t+110;sfxSplit()}
 }else{prevQ=null;red=false}
 if(g===2&&slashOK()&&t-lastS>170){lastS=t;bigSlash(t,h)}
 if(g===4){const p=palm(h),m=pt(h[9]),w=pt(h[0]);aim={x:p[0],y:p[1],ang:Math.atan2(m[1]-w[1],m[0]-w[0])};if(t>arrowCool)arrowCh=Math.min(1,arrowCh+dt/1.2);if(arrowCh>=1&&t-gS>3500)launchArrow(null,t)}else arrowCh=Math.max(0,arrowCh-dt*2);
 if(g===0&&fireOn&&t-fireOn<2500)boom(firePos,t);
 hands.forEach(hh=>{if(fing(hh)===5){fireOn=t;firePos=palm(hh);
  burning.push(hh);[0,4,8,12,16,20,9].forEach(i=>{if(P.length>MAXP)return;const p=pt(hh[i]);
   P.push({x:p[0]+rn(-8,8),y:p[1]-6*sc,vx:rn(-90,90)*sc,vy:-rn(180,460)*sc,l:0,m:rn(.6,1.3),s:rn(2.5,5)*sc,ty:'o'});
   if(Math.random()<.5)P.push({x:p[0]+rn(-10,10),y:p[1]-20*sc,vx:rn(-30,30),vy:-rn(80,200)*sc,l:0,m:rn(.5,1.1),s:rn(4,9)*sc,ty:'g'});
   if(Math.random()<.1)P.push({x:p[0],y:p[1]-50*sc,vx:rn(-30,30),vy:-rn(40,100)*sc,l:0,m:rn(1.2,2),s:rn(20,38)*sc,ty:'k'})})}});
}

function shrinePath(cx,by,s){const p=new Path2D();
 p.rect(cx-180*s,by-40*s,360*s,40*s);p.rect(cx-100*s,by-390*s,200*s,350*s);
 for(let i=-2;i<=2;i++)p.rect(cx+i*80*s-9*s,by-195*s,18*s,155*s);
 [[235,195],[175,295],[115,390]].forEach(([hw,y])=>{const b=by-y*s;
  p.moveTo(cx-(hw+45)*s,b);p.quadraticCurveTo(cx-hw*s,b-12*s,cx-hw*.5*s,b-48*s);p.lineTo(cx+hw*.5*s,b-48*s);
  p.quadraticCurveTo(cx+hw*s,b-12*s,cx+(hw+45)*s,b);p.lineTo(cx+hw*s,b+14*s);p.lineTo(cx-hw*s,b+14*s);p.closePath()});
 return p}
const ease=p=>1-Math.pow(1-cl(p),3),easeB=p=>{p=cl(p);return 1+2.2*Math.pow(p-1,3)+1.2*Math.pow(p-1,2)};
function boneG(x0,y0,x1,y1){const g=x.createLinearGradient(x0,y0,x1,y1);g.addColorStop(0,'#f7f2e6');g.addColorStop(.55,'#d8d0bc');g.addColorStop(1,'#7f776a');return g}
function miniSkull(px,py,r){x.fillStyle='#e6dfcc';x.strokeStyle='#000';x.lineWidth=1.5*sc;x.beginPath();x.arc(px,py,r,0,6.283);x.fill();x.stroke();x.fillRect(px-r*.55,py+r*.55,r*1.1,r*.55);
 x.fillStyle='#000';x.beginPath();x.arc(px-r*.38,py,r*.27,0,6.283);x.arc(px+r*.38,py,r*.27,0,6.283);x.fill()}
function ribs(cx,by,s){x.lineCap='round';[-1,1].forEach(d=>{for(let i=0;i<4;i++){const ox=d*(135+i*36)*s,h=(170-i*16)*s,w=(17-i*2)*s;
 x.beginPath();x.moveTo(cx+ox,by);x.quadraticCurveTo(cx+ox+d*44*s,by-h*.65,cx+ox-d*14*s,by-h);
 x.strokeStyle='#000';x.lineWidth=w+6*sc;x.stroke();x.strokeStyle='#e4dcc8';x.lineWidth=w;x.stroke()}})}

function teeth(cx,cy,rx,ry,top,n,len){
 for(let i=0;i<n;i++){const f=(i+.5)/n,th=top?Math.PI*(1.1+.8*f):Math.PI*(.1+.8*f),bx=cx+Math.cos(th)*rx,by=cy+Math.sin(th)*ry,vx=cx-bx,vy=cy-by,vl=Math.hypot(vx,vy)||1,ix=vx/vl,iy=vy/vl,
   L=len*(1-1.1*Math.abs(f-.5)),tw=rx*Math.PI*.8/n*.4,px=-iy,py=ix,a=[bx-px*tw,by-py*tw],b=[bx+px*tw,by+py*tw];
  const g2=x.createLinearGradient(bx,by,bx+ix*L,by+iy*L);g2.addColorStop(0,'#c99a9a');g2.addColorStop(1,'#f4fbf8');
  x.fillStyle=g2;x.beginPath();x.moveTo(a[0],a[1]);x.lineTo(a[0]+ix*L,a[1]+iy*L);x.lineTo(b[0]+ix*L,b[1]+iy*L);x.lineTo(b[0],b[1]);x.closePath();x.fill();x.stroke()}}
function bullSkull(px,py,k,rot,t){
 x.save();x.translate(px,py);x.rotate(rot);x.scale(k,k);const bg=x.createLinearGradient(0,-80,0,120);bg.addColorStop(0,'#3a1218');bg.addColorStop(1,'#0c0306');
 x.lineJoin='round';x.shadowColor='rgba(255,40,70,.7)';x.shadowBlur=MOB?6:14;x.strokeStyle='rgba(255,70,90,.75)';x.lineWidth=2/k;x.fillStyle=bg;
 [1,-1].forEach(d=>{x.beginPath();x.moveTo(d*55,-50);x.bezierCurveTo(d*190,-75,d*270,-140,d*236,-250);x.bezierCurveTo(d*212,-170,d*150,-108,d*66,-8);x.closePath();x.fill();x.stroke()});
 x.beginPath();x.ellipse(0,0,108,80,0,0,6.283);x.fill();x.stroke();
 x.beginPath();x.moveTo(-56,40);x.lineTo(-40,125);x.lineTo(40,125);x.lineTo(56,40);x.closePath();x.fill();x.stroke();
 x.shadowBlur=0;x.fillStyle='rgba(150,60,70,.35)';x.beginPath();x.ellipse(-30,-40,40,18,-.3,0,6.283);x.fill();
 x.fillStyle='#000';[-1,1].forEach(s2=>{x.beginPath();x.ellipse(s2*46,-4,26,18,s2*.25,0,6.283);x.fill();x.beginPath();x.ellipse(s2*14,82,6,11,0,0,6.283);x.fill()});
 x.fillStyle=`rgba(255,40,70,${.35+.2*Math.sin(t/300)})`;[-1,1].forEach(s2=>{x.beginPath();x.ellipse(s2*46,-2,10,7,0,0,6.283);x.fill()});x.restore()}
function ribsAt(px,d){x.save();x.lineCap='round';for(let i=0;i<5;i++){const x0=px+d*i*30;x.beginPath();x.moveTo(x0,0);x.quadraticCurveTo(x0+d*55,-(170-i*14),x0-d*8,-(250-i*24));
 x.strokeStyle='#12050a';x.lineWidth=18-i*2;x.stroke();x.strokeStyle='rgba(255,60,80,.45)';x.lineWidth=2;x.stroke()}x.restore()}
function gate(cx,gy,gs,t,mo){
 x.save();x.translate(cx,gy);x.scale(gs,gs);const lw=n=>n/gs;x.lineJoin='round';
 let g=x.createRadialGradient(0,-300,40,0,-300,560);g.addColorStop(0,'rgba(255,40,70,.4)');g.addColorStop(1,'rgba(255,0,40,0)');x.fillStyle=g;x.fillRect(-620,-780,1240,860);
 x.strokeStyle='#000';x.lineWidth=lw(3);
 [-300,240].forEach(px=>{const pg=x.createLinearGradient(px,0,px+60,0);pg.addColorStop(0,'#150505');pg.addColorStop(.5,'#5a1812');pg.addColorStop(1,'#150505');x.fillStyle=pg;x.fillRect(px,-352,60,352);x.strokeRect(px,-352,60,352);
  x.fillStyle='rgba(255,60,50,.28)';x.fillRect(px+8,-352,5,352);for(let i=1;i<5;i++)x.fillRect(px,-i*70,60,5)});
 x.fillStyle='#3a0d0d';x.fillRect(-340,-376,680,30);x.strokeRect(-340,-376,680,30);x.fillStyle='#220708';for(let i=0;i<14;i++)x.fillRect(-326+i*48,-374,32,16);
 // ===== MỒM QUỶ há rộng trong cổng =====
 const mcy=-175+(mo<1?Math.sin(t/45)*3:0),mry=148*(.1+.9*mo),mrx=238;
 x.fillStyle='#0b0204';x.beginPath();x.ellipse(0,mcy,mrx+16,mry+16,0,0,6.283);x.fill();
 const mg=x.createRadialGradient(0,mcy-10,10,0,mcy,mrx);mg.addColorStop(0,'#b5102a');mg.addColorStop(.55,'#6a0716');mg.addColorStop(1,'#1b0308');x.fillStyle=mg;x.beginPath();x.ellipse(0,mcy,mrx,mry,0,0,6.283);x.fill();
 x.save();x.beginPath();x.ellipse(0,mcy,mrx,mry,0,0,6.283);x.clip();
 const ty=mcy+mry*.45,tg=x.createLinearGradient(0,ty-70,0,ty+70);tg.addColorStop(0,'#ee4a62');tg.addColorStop(1,'#8e1026');x.fillStyle=tg;x.beginPath();x.ellipse(0,ty+10,175,70*(.2+.8*mo),0,0,6.283);x.fill();
 x.strokeStyle='rgba(60,0,10,.6)';x.lineWidth=lw(3);x.beginPath();x.moveTo(0,ty-50*mo);x.lineTo(0,ty+40*mo);x.stroke();
 x.globalCompositeOperation='lighter';const hg=x.createRadialGradient(0,mcy,0,0,mcy,mrx);hg.addColorStop(0,`rgba(255,80,90,${.22+.1*Math.sin(t/200)})`);hg.addColorStop(1,'rgba(255,0,40,0)');x.fillStyle=hg;x.fillRect(-mrx,mcy-mry,mrx*2,mry*2);x.restore();
 x.strokeStyle='#2a0508';x.lineWidth=lw(2.5);x.shadowColor='rgba(140,255,240,.55)';x.shadowBlur=MOB?4:10;
 teeth(0,mcy,mrx,mry,true,9,78*mo+8);teeth(0,mcy,mrx,mry,false,9,70*mo+8);x.shadowBlur=0;
 // ===== MÁI ĐỀN + gai + trăng khuyết =====
 const trim=(p)=>{x.shadowColor='rgba(255,40,40,.8)';x.shadowBlur=MOB?6:14;x.strokeStyle='#d2391f';x.lineWidth=lw(3);x.stroke(p);x.shadowBlur=0};
 const rg=(y0,y1)=>{const q=x.createLinearGradient(0,y0,0,y1);q.addColorStop(0,'#40100c');q.addColorStop(1,'#150405');return q};
 const P1=new Path2D();P1.moveTo(-480,-398);P1.bezierCurveTo(-400,-392,-300,-430,-230,-505);P1.lineTo(230,-505);P1.bezierCurveTo(300,-430,400,-392,480,-398);P1.lineTo(360,-376);P1.lineTo(-360,-376);P1.closePath();
 x.fillStyle=rg(-505,-376);x.fill(P1);x.save();x.clip(P1);x.strokeStyle='rgba(255,120,60,.18)';x.lineWidth=lw(1);for(let i=-20;i<=20;i++){x.beginPath();x.moveTo(i*12,-505);x.lineTo(i*26,-376);x.stroke()}x.restore();trim(P1);
 x.strokeStyle='#e07a2a';x.lineWidth=lw(2);x.beginPath();x.moveTo(-360,-376);x.lineTo(360,-376);x.stroke();
 const P2=new Path2D();P2.moveTo(-290,-503);P2.bezierCurveTo(-210,-510,-130,-545,-90,-600);P2.lineTo(90,-600);P2.bezierCurveTo(130,-545,210,-510,290,-503);P2.lineTo(240,-488);P2.lineTo(-240,-488);P2.closePath();
 x.fillStyle=rg(-600,-488);x.fill(P2);trim(P2);
 x.fillStyle='#150408';x.beginPath();x.ellipse(0,-548,34,20,0,0,6.283);x.fill();x.stroke();x.fillStyle='#d8eee9';for(let i=0;i<6;i++){x.fillRect(-26+i*10,-559,6,9);x.fillRect(-26+i*10,-540,6,9)}
 x.fillStyle='#0e0306';x.strokeStyle='rgba(255,70,70,.8)';x.lineWidth=lw(1.5);
 for(let i=0;i<9;i++){const px=-200+i*50;x.beginPath();x.moveTo(px-10,-505);x.lineTo(px,-531-((i*7)%4)*6);x.lineTo(px+10,-505);x.closePath();x.fill();x.stroke()}
 for(let i=0;i<5;i++){const px=-80+i*40;x.beginPath();x.moveTo(px-9,-600);x.lineTo(px,-626);x.lineTo(px+9,-600);x.closePath();x.fill();x.stroke()}
 [-1,1].forEach(d=>{x.beginPath();x.moveTo(d*480,-398);x.quadraticCurveTo(d*505,-420,d*512,-456);x.lineTo(d*455,-408);x.closePath();x.fill();x.stroke()});
 x.save();x.lineCap='round';x.shadowColor='#f36';x.shadowBlur=MOB?8:20;x.strokeStyle='#ff4a6a';x.lineWidth=lw(12);x.beginPath();x.arc(0,-655,42,.1*Math.PI,.9*Math.PI);x.stroke();
 x.lineWidth=lw(7);x.beginPath();x.moveTo(0,-640);x.lineTo(0,-702);x.stroke();x.restore();
 // ===== xương sườn + sọ bò tiền cảnh =====
 ribsAt(-330,-1);ribsAt(330,1);bullSkull(-390,-14,1.25,-.1,t);bullSkull(405,-8,1.1,.09,t);
 x.restore()}
function city(t,hz){
 for(let i=0;i<11;i++){const bw=W/11*(1.05+((i*5)%3)*.25),bx=i*W/11-bw*.05,bh=H*(.22+((i*37)%7)*.04);
  x.fillStyle='rgba(18,4,22,.92)';x.fillRect(bx,hz-bh,bw,bh);x.strokeStyle='rgba(255,50,90,.5)';x.lineWidth=1.5*sc;x.strokeRect(bx,hz-bh,bw,bh);
  const cols=Math.max(2,Math.floor(bw/(14*sc))),rows=Math.floor(bh/(18*sc));
  for(let r=0;r<rows;r++)for(let c2=0;c2<cols;c2++){if(((i*13+r*7+c2*3)%5)>0)continue;const fl=((r+c2+i)%7===0)?(.5+.5*Math.sin(t/140+r)):1;
   x.fillStyle=`rgba(255,90,130,${.55*fl})`;x.fillRect(bx+(c2+.3)*bw/cols,hz-bh+(r+.3)*bh/rows,bw/cols*.4,bh/rows*.4)}}
 const gj=Math.sin(t/90)>.88?rn(-8,8):0,fs=Math.max(11,H*.022);x.font='700 '+fs+'px "Courier New",monospace';x.textAlign='left';x.textBaseline='middle';
 [0,1,2].forEach(k=>{const sx=W*.015+gj*(k%2?1:-1),sy=hz-H*.34+k*fs*1.9;x.fillStyle='rgba(30,0,10,.9)';x.fillRect(sx,sy,W*.2,fs*1.5);x.strokeStyle='#ff2a4a';x.lineWidth=2*sc;x.strokeRect(sx,sy,W*.2,fs*1.5);x.fillStyle='#ff3355';x.fillText('ERROR',sx+fs*.4,sy+fs*.78)});
 const sx=W*.8+gj,sy=hz-H*.3;x.fillStyle='rgba(30,0,10,.9)';x.fillRect(sx,sy,W*.17,fs*1.6);x.strokeStyle='#ff2a4a';x.strokeRect(sx,sy,W*.17,fs*1.6);x.fillStyle='#fff';x.fillText('404',sx+fs*.5,sy+fs*.85);
 if(Math.sin(t/130)>.7){x.fillStyle='rgba(120,255,240,.12)';x.fillRect(0,hz-H*rn(.1,.4),W,rn(2,6)*sc)}
 x.textBaseline='alphabetic'}
function domainScene(t,ti,al){
 const gs=Math.min(W/960,H*.74/700),cx=W/2,hz=H*.76,by=H*.9,pg=cl((ti-1300)/1700),rise=(1-easeB(pg))*H*.65,mo=ease((ti-3000)/900);
 x.save();x.globalAlpha=al;
 let g=x.createLinearGradient(0,0,0,hz);g.addColorStop(0,'rgba(8,2,20,.86)');g.addColorStop(.55,'rgba(70,4,34,.7)');g.addColorStop(1,'rgba(200,20,50,.66)');x.fillStyle=g;x.fillRect(0,0,W,hz);
 const mr=Math.min(W,H)*.04,my=H*.07;x.fillStyle='#f4d2d6';x.shadowColor='#f36';x.shadowBlur=MOB?8:18;x.beginPath();x.arc(cx,my,mr,0,6.283);x.fill();x.shadowBlur=0;
 x.fillStyle='rgb(10,3,22)';x.beginPath();x.arc(cx+mr*.45,my-mr*.1,mr*.9,0,6.283);x.fill();
 city(t,hz);
 g=x.createLinearGradient(0,hz,0,H);g.addColorStop(0,'rgba(200,0,36,.7)');g.addColorStop(1,'rgba(40,0,8,.9)');x.fillStyle=g;x.fillRect(0,hz,W,H-hz);
 x.save();x.globalCompositeOperation='lighter';g=x.createLinearGradient(0,hz,0,H);g.addColorStop(0,'rgba(255,255,255,.3)');g.addColorStop(1,'rgba(255,20,60,0)');
 x.fillStyle=g;x.beginPath();x.moveTo(cx-60*gs,hz);x.lineTo(cx+60*gs,hz);x.lineTo(cx+260*gs,H);x.lineTo(cx-260*gs,H);x.closePath();x.fill();
 x.lineWidth=1.5*sc;for(let j=0;j<(MOB?6:10);j++){const y0=hz+(j*j*.9+6)*sc*1.6;x.strokeStyle=`rgba(255,50,80,${.12+.025*j})`;x.beginPath();
  for(let px=0;px<=W;px+=14){const yy=y0+Math.sin(px*.012+t/600*(1+j*.15)+j)*(3+j*.8)*sc;px?x.lineTo(px,yy):x.moveTo(px,yy)}x.stroke()}x.restore();
 x.save();x.globalAlpha=al*.93;x.translate(0,rise);gate(cx,by,gs,t,mo);x.restore();
 x.save();x.globalCompositeOperation='lighter';{const fg=x.createLinearGradient(0,by-120*gs,0,by+40*gs);fg.addColorStop(0,'rgba(255,30,60,0)');fg.addColorStop(1,'rgba(255,30,60,.22)');x.fillStyle=fg;x.fillRect(0,by-120*gs,W,160*gs)}x.restore();
 if(pg<1&&P.length<MAXP&&Math.random()<.8)P.push({x:cx+rn(-300,300)*gs,y:by+rise,vx:rn(-80,80),vy:-rn(40,160)*sc,l:0,m:rn(.8,1.6),s:rn(20,45)*sc,ty:'k'});
 x.restore()}
function domainFX(t,dt){
 const ti=t-domT,on=domain,rev=on?ease((ti-1100)/1900):1,al=on?1:domA,pre=on?cl(ti/250):domA;
 x.save();x.globalCompositeOperation='saturation';x.globalAlpha=.65*pre;x.fillStyle='#808080';x.fillRect(0,0,W,H);x.restore();
 if(on){const dm=.5*cl(ti/250)*(1-rev);if(dm>.01){x.fillStyle=`rgba(0,0,0,${dm})`;x.fillRect(0,0,W,H)}
  if(!domLanded&&ti>3000){domLanded=true;sfxRoar();shake=Math.max(shake,45);flash=.45;R.push({x:W/2,y:H*.88,t0:t});shards(W/2,H*.88,MOB?10:20,700*sc)}}
 const ox=W/2,oy=H*.62,R0=rev*Math.hypot(W,H)*.8;
 if(rev>0){x.save();if(rev<1){x.beginPath();x.arc(ox,oy,R0,0,6.283);x.clip()}domainScene(t,ti,al);x.restore();
  if(rev<1){x.save();x.globalCompositeOperation='lighter';x.shadowColor='#f03';x.shadowBlur=MOB?16:40;
   x.strokeStyle='rgba(255,20,60,.6)';x.lineWidth=28*sc;x.beginPath();x.arc(ox,oy,Math.max(1,R0-12*sc),0,6.283);x.stroke();
   x.strokeStyle='#fff';x.lineWidth=5*sc;x.beginPath();x.arc(ox,oy,R0,0,6.283);x.stroke();x.restore()}
  if(rev>.4){if(!ASH.length)for(let i=0;i<(MOB?30:60);i++)ASH.push({x:rn(0,W),y:rn(0,H),v:rn(20,70),r:rn(1,2.6)});
   x.save();x.fillStyle='rgba(255,255,255,.55)';ASH.forEach(a=>{a.y+=a.v*dt*sc;a.x-=a.v*.3*dt*sc;if(a.y>H){a.y=-5;a.x=rn(0,W)}if(a.x<0)a.x=W;x.globalAlpha=al*.6;x.beginPath();x.arc(a.x,a.y,a.r*sc,0,6.283);x.fill()});x.restore();
   x.save();x.globalAlpha=al*rev;x.strokeStyle=`rgba(255,20,60,${.45+.3*Math.sin(t/260)})`;x.lineWidth=5*sc;x.shadowColor='#f03';x.shadowBlur=MOB?10:24;x.strokeRect(0,0,W,H);x.restore()}}
 if(on&&ti<4800){const k=cl(ti/250)*cl((4800-ti)/500),bh=H*.12*k;
  x.fillStyle='#000';x.fillRect(0,0,W,bh);x.fillRect(0,H-bh,W,bh);
  if(ti>250){const p=ti-250,z=1+2.2*Math.exp(-p/70),fs=Math.min(W*.17,150*Math.max(1,sc*.8));
   x.save();x.textAlign='center';x.globalAlpha=cl(p/60)*cl((4800-ti)/600);x.translate(W/2,H*.3);
   x.save();x.scale(1,.45);const ig=x.createRadialGradient(0,0,0,0,0,fs*2.4);ig.addColorStop(0,'rgba(0,0,0,.9)');ig.addColorStop(1,'rgba(0,0,0,0)');x.fillStyle=ig;x.beginPath();x.arc(0,0,fs*2.4,0,6.283);x.fill();x.restore();
   x.scale(z,z);x.font='900 '+fs+'px "Noto Serif JP",serif';x.lineJoin='round';x.lineWidth=fs*.08;x.strokeStyle='#000';x.strokeText('領域展開',0,0);
   x.shadowColor='#f03';x.shadowBlur=MOB?16:36;x.fillStyle='#fff';x.fillText('領域展開',0,0);
   if(ti>1000){const wp=cl((ti-1000)/600);x.font='700 '+fs*.38+'px "Noto Serif JP",serif';const tw=x.measureText('伏魔御廚子').width;
    x.save();x.beginPath();x.rect(-tw/2,fs*.12,tw*wp,fs*.5);x.clip();x.shadowBlur=MOB?10:22;x.fillStyle='#ff2a4a';x.strokeText('伏魔御廚子',0,fs*.5);x.fillText('伏魔御廚子',0,fs*.5);x.restore();
    x.font='600 '+fs*.15+'px system-ui,sans-serif';x.shadowBlur=8;x.fillStyle='#fff';x.fillText('D O M A I N   E X P A N S I O N',0,fs*.82)}
   x.restore()}}
}
function render(t,dt){
 x.save();
 fireSnd(t-fireOn<200);
 if(shake>.5){x.translate(W/2,H/2);x.rotate(rn(-1,1)*shake*.0005);x.translate(-W/2+rn(-shake,shake)/2,-H/2+rn(-shake,shake)/2);shake*=.9}
 // ===== chém đứt đôi màn hình =====
 if(split){const t1=t-split.t0,{px,py,a}=split,dx=Math.cos(a),dy=Math.sin(a),L=Math.hypot(W,H)*2;
  if(t1>2000){CR.push({a:[px-dx*L/2,py-dy*L/2],b:[px+dx*L/2,py+dy*L/2],t0:t});split=null}
  else{
   const o=(t1<260?1-Math.pow(1-t1/260,3):1)*(1-cl((t1-600)/1400)),off=o*(60*sc+W*.05)*(domain?1.5:1),rot=o*(domain?.05:.03);
   x.fillStyle='#000';x.fillRect(0,0,W,H);
   [1,-1].forEach(sg2=>{const nx=-dy*sg2,ny=dx*sg2;x.save();x.beginPath();
    x.moveTo(px-dx*L,py-dy*L);x.lineTo(px+dx*L,py+dy*L);x.lineTo(px+dx*L+nx*L,py+dy*L+ny*L);x.lineTo(px-dx*L+nx*L,py-dy*L+ny*L);x.closePath();x.clip();
    x.translate(nx*off,ny*off);x.translate(px,py);x.rotate(sg2*rot);x.translate(-px,-py);x.drawImage(snap,0,0);x.restore()});
   x.save();x.globalCompositeOperation='multiply';x.fillStyle='rgb(255,115,130)';x.fillRect(0,0,W,H);x.restore();
   x.save();x.globalCompositeOperation='lighter';
   x.strokeStyle=`rgba(255,20,60,${.55*o+.1*cl(1-t1/400)})`;x.shadowColor='#f03';x.shadowBlur=MOB?20:50;x.lineWidth=off*2+10*sc;
   x.beginPath();x.moveTo(px-dx*L,py-dy*L);x.lineTo(px+dx*L,py+dy*L);x.stroke();
   x.shadowBlur=0;x.strokeStyle=`rgba(255,255,255,${.8*o})`;x.lineWidth=Math.max(1,off*.25);x.stroke();
   [1,-1].forEach(sg2=>{const nx=-dy*sg2*off,ny=dx*sg2*off;x.strokeStyle=`rgba(255,255,255,${.9*cl(o*2)})`;x.lineWidth=2*sc;x.shadowColor='#f03';x.shadowBlur=MOB?8:16;
    x.beginPath();x.moveTo(px-dx*L+nx,py-dy*L+ny);x.lineTo(px+dx*L+nx,py+dy*L+ny);x.stroke()});
   x.restore();
   if(t1<260){const e=cl(t1/120),tl=Math.max(0,e-.4),a0=[px-dx*L/2,py-dy*L/2];
    slashLine([a0[0]+dx*L*tl,a0[1]+dy*L*tl],[a0[0]+dx*L*e,a0[1]+dy*L*e],1-t1/260,18*sc*(domain?1.6:1))}
   if(t1<800&&P.length<MAXP)for(let i=0;i<(MOB?1:3);i++){const u=rn(-.5,.5)*Math.hypot(W,H),sd=Math.random()<.5?1:-1;
    P.push({x:px+dx*u,y:py+dy*u,vx:-dy*sd*rn(120,520)*sc,vy:dx*sd*rn(120,520)*sc,l:0,m:rn(.3,.8),s:rn(3,6)*sc,ty:'s'})}
   if(t1<60){x.fillStyle=`rgba(255,255,255,${1-t1/60})`;x.fillRect(0,0,W,H)}
   else if(t1<140){x.fillStyle=`rgba(0,0,0,${.85*(1-(t1-60)/80)})`;x.fillRect(0,0,W,H)}}}
 // ===== viền tối + lãnh địa + mưa chém =====
 const vg=x.createRadialGradient(W/2,H/2,Math.min(W,H)*.4,W/2,H/2,Math.max(W,H)*.75);
 vg.addColorStop(0,'rgba(0,0,0,0)');vg.addColorStop(1,`rgba(0,0,0,${.35+.25*domA+.07*domA*Math.sin(t/260)})`);x.fillStyle=vg;x.fillRect(0,0,W,H);
 domA+=((domain?1:0)-domA)*Math.min(1,dt*3);
 if(domA>.02){domainFX(t,dt);if(domain&&t-domT>1300&&Math.random()<dt*4.5)(Math.random()<.35?rndSlash(560,.6,3,true):rndSlash(320,.3,.6))}
 if(domA>.3&&P.length<MAXP&&Math.random()<dt*(MOB?8:16))P.push({x:rn(0,W),y:H+10,vx:rn(-20,20),vy:-rn(40,120)*sc,l:0,m:rn(2,4),s:rn(2,4)*sc,ty:'f'});
 if(domA>.05){if(!RN.length)for(let i=0;i<(MOB?22:44);i++)RN.push({x:rn(0,W),y:rn(-H,H),l:rn(60,220),v:rn(500,1300)});
  x.save();x.globalCompositeOperation='lighter';x.lineCap='round';x.lineWidth=1.5*sc;
  RN.forEach(r=>{r.y+=r.v*dt*sc;r.x-=r.v*dt*sc*.18;if(r.y-r.l*sc>H){r.y=-10;r.x=rn(0,W*1.2)}
   x.strokeStyle=`rgba(255,40,70,${.4*domA})`;x.beginPath();x.moveTo(r.x,r.y);x.lineTo(r.x+r.l*sc*.18,r.y-r.l*sc);x.stroke()});x.restore()}
 // ===== vết nứt còn lại sau nhát chém =====
 CR=CR.filter(c2=>t-c2.t0<2600);
 CR.forEach(c2=>{const al=1-(t-c2.t0)/2600,dx=c2.b[0]-c2.a[0],dy=c2.b[1]-c2.a[1],L=Math.hypot(dx,dy)||1,nx=-dy/L*2.5*sc,ny=dx/L*2.5*sc;
  x.save();x.lineCap='round';
  x.strokeStyle=`rgba(0,0,0,${.75*al})`;x.lineWidth=5*sc;x.beginPath();x.moveTo(...c2.a);x.lineTo(...c2.b);x.stroke();
  x.lineWidth=1.3*sc;x.strokeStyle=`rgba(255,255,255,${.6*al})`;x.beginPath();x.moveTo(c2.a[0]+nx,c2.a[1]+ny);x.lineTo(c2.b[0]+nx,c2.b[1]+ny);x.stroke();
  x.strokeStyle=`rgba(255,20,60,${.6*al})`;x.beginPath();x.moveTo(c2.a[0]-nx,c2.a[1]-ny);x.lineTo(c2.b[0]-nx,c2.b[1]-ny);x.stroke();x.restore()});
 CR.length>40&&CR.splice(0,CR.length-40);
 CT=CT.filter(c2=>t-c2.t0<1100);CT.forEach(c2=>tearDraw(c2,(t-c2.t0)/1100,1,true));
 // ===== đường chém =====
 S=S.filter(s=>{if(t-s.t0>=s.life){if(s.life>=380)CR.push({a:s.a,b:s.b,t0:t});return false}return true});
 let tc=0;
 S.forEach(s=>{const p=(t-s.t0)/s.life,e=cl(p*5);if(s.tear&&tc++<(MOB?2:5))tearDraw(s,p,e);const hd=[s.a[0]+(s.b[0]-s.a[0])*e,s.a[1]+(s.b[1]-s.a[1])*e];
  if(p<.25&&P.length<MAXP&&Math.random()<.6)P.push({x:hd[0],y:hd[1],vx:rn(-300,300)*sc,vy:rn(-300,300)*sc,l:0,m:rn(.2,.5),s:rn(3,6)*sc,ty:'s'});
  slashLine(s.a,hd,1-p,s.w*sc*(1-p*.4))});
 // ===== chữ VINH =====
 if(vinh){const fade=cl((vinh.end+2200-t)/600);
  if(fade<=0)vinh=null;else{x.fillStyle=`rgba(0,0,0,${.4*fade})`;x.fillRect(0,0,W,H);
   vinh.segs.forEach(s=>{if(t<s.ts)return;
    if(!s.f){s.f=true;sfxStroke(vinh.segs.indexOf(s),s===vinh.segs[vinh.segs.length-1]);if(s===vinh.segs[vinh.segs.length-1]){R.push({x:W/2,y:H/2,t0:t});RL.push({x:W/2,y:H/2,t0:t});shake=Math.max(shake,30)}shake=Math.max(shake,16);flash=Math.max(flash,.25);burst(s.a[0],s.a[1],14,350*sc,'s')}
    const p=cl((t-s.ts)/(s.du||200)),b=[s.a[0]+(s.b[0]-s.a[0])*p,s.a[1]+(s.b[1]-s.a[1])*p];
    if(p<1&&P.length<MAXP)for(let i=0;i<2;i++)P.push({x:b[0],y:b[1],vx:rn(-300,300)*sc,vy:rn(-300,300)*sc,l:0,m:rn(.25,.6),s:rn(3,6)*sc,ty:'s'});
    x.save();x.globalAlpha=fade*(.88+.12*Math.sin(t/120));
    const sg0={a:s.a,b:s.b,w:(vinh.sw||14)/(5*sc)*(domain?1.4:1),jit:s.jit||(s.jit=Array.from({length:60},()=>rn(-1,1)))};
    tearDraw(sg0,.25,p,true,true,.65);x.restore();
    if(p>=1&&P.length<MAXP&&Math.random()<.5){const u=Math.random();P.push({x:s.a[0]+(s.b[0]-s.a[0])*u,y:s.a[1]+(s.b[1]-s.a[1])*u,vx:rn(-30,30),vy:-rn(40,140)*sc,l:0,m:rn(.6,1.2),s:rn(3,6)*sc,ty:'f'})}
    if(p<1)slashLine(s.a,b,fade,Math.max(6,(vinh.sw||14)*.6))})}}
 // ===== mũi tên đỏ nảy liên tục, chém màn hình dọc đường bay =====
 A=A.filter(a=>a.bn<a.max&&t-a.t0<(domain?14000:7000));
 A.forEach(a=>{a.x+=a.vx*dt;a.y+=a.vy*dt;let hit=false;
  if(a.x<0){a.x=0;a.vx=Math.abs(a.vx);hit=true}else if(a.x>W){a.x=W;a.vx=-Math.abs(a.vx);hit=true}
  if(a.y<0){a.y=0;a.vy=Math.abs(a.vy);hit=true}else if(a.y>H){a.y=H;a.vy=-Math.abs(a.vy);hit=true}
  if(hit){a.bn++;pushCut(a,t);arrowHit(a,t)}else if(Math.hypot(a.x-a.lx,a.y-a.ly)>80*sc)pushCut(a,t);
  a.ang=Math.atan2(a.vy,a.vx);
  for(let i=0;i<(MOB?2:4)&&P.length<MAXP*1.3;i++)P.push({x:a.x-Math.cos(a.ang)*rn(0,300)*sc,y:a.y-Math.sin(a.ang)*rn(0,300)*sc+rn(-8,8),vx:rn(-30,30),vy:rn(-60,20),l:0,m:rn(.3,.7),s:rn(6,14)*sc,ty:'f'});
  x.save();x.translate(a.x,a.y);x.rotate(a.ang);x.scale(sc,sc);x.globalCompositeOperation='lighter';
  x.shadowColor='#ff0030';x.shadowBlur=MOB?16:40;
  let lg=x.createLinearGradient(-460,0,20,0);lg.addColorStop(0,'rgba(255,0,40,0)');lg.addColorStop(.6,'rgba(255,0,48,.7)');lg.addColorStop(1,'rgba(255,255,255,.95)');
  x.fillStyle=lg;x.beginPath();x.moveTo(-460,0);x.quadraticCurveTo(-200,-16,10,-7);x.lineTo(10,7);x.quadraticCurveTo(-200,16,-460,0);x.fill();
  x.shadowBlur=MOB?10:26;x.fillStyle='rgba(255,20,60,.95)';x.beginPath();x.moveTo(90,0);x.lineTo(-20,-32);x.lineTo(-6,0);x.lineTo(-20,32);x.closePath();x.fill();
  x.shadowBlur=0;x.strokeStyle='#fff';x.lineWidth=3;x.stroke();
  x.fillStyle='#fff';x.beginPath();x.moveTo(60,0);x.lineTo(-8,-12);x.lineTo(-2,0);x.lineTo(-8,12);x.closePath();x.fill();x.restore();
  const fx=a.x+Math.cos(a.ang)*90*sc,fy=a.y+Math.sin(a.ang)*90*sc,fr=80*sc;x.save();x.globalCompositeOperation='lighter';
  const fg=x.createRadialGradient(fx,fy,0,fx,fy,fr);fg.addColorStop(0,'rgba(255,255,255,.9)');fg.addColorStop(.3,'rgba(255,30,70,.6)');fg.addColorStop(1,'rgba(255,0,40,0)');
  x.fillStyle=fg;x.beginPath();x.arc(fx,fy,fr,0,6.283);x.fill();x.restore()});
 // ===== hạt: mảnh đen → lửa/tia sáng đỏ-trắng =====
 P=P.filter(p=>(p.l+=dt)<p.m);
 P.forEach(p=>{p.x+=p.vx*dt;p.y+=p.vy*dt;if(p.ty==='e'||p.ty==='d'||p.ty==='s'||p.ty==='k'||p.ty==='o'||p.ty==='g'){p.vx*=.97;p.vy=p.vy*.97+(p.ty==='d'?500:p.ty==='s'?200:p.ty==='k'?-40:p.ty==='o'?-30:p.ty==='g'?-90:60)*dt}if(p.vr)p.r+=p.vr*dt});
 x.save();
 P.forEach(p=>{if(p.ty!=='k')return;const k=1-p.l/p.m;x.fillStyle=`rgba(6,0,4,${k*.5})`;x.beginPath();x.arc(p.x,p.y,p.s*(2-k),0,6.283);x.fill()});
 P.forEach(p=>{if(p.ty!=='d')return;const k=1-p.l/p.m;x.save();x.translate(p.x,p.y);x.rotate(p.r);x.globalAlpha=Math.min(1,k*2);
  x.fillStyle='#000';x.strokeStyle='#ff1a3c';x.lineWidth=1.5*sc;x.beginPath();x.moveTo(-p.s,-p.s*.4);x.lineTo(p.s*1.2,0);x.lineTo(-p.s*.3,p.s*.7);x.closePath();x.fill();x.stroke();x.restore()});
 x.globalCompositeOperation='lighter';x.lineCap='round';
 P.forEach(p=>{if(p.ty==='d'||p.ty==='k')return;const k=1-p.l/p.m;
  if(p.ty==='o'){x.strokeStyle=`rgba(255,${Math.round(140+100*k)},${Math.round(30+50*k)},${k})`;x.lineWidth=Math.max(1.2,p.s*.5);x.beginPath();x.moveTo(p.x,p.y);x.lineTo(p.x-p.vx*.05,p.y-p.vy*.05);x.stroke();return}
  if(p.ty==='g'){x.fillStyle=`rgba(255,${Math.round(110+120*k)},${Math.round(20+50*k)},${k*.75})`;x.beginPath();x.arc(p.x,p.y,p.s*(k+.3),0,6.283);x.fill();return}
  if(p.ty==='s'){x.strokeStyle=`rgba(255,${Math.round(120+135*k)},${Math.round(130+125*k)},${k})`;x.lineWidth=Math.max(1,p.s*.35);
   x.beginPath();x.moveTo(p.x,p.y);x.lineTo(p.x-p.vx*.04,p.y-p.vy*.04);x.stroke();return}
  const w=cl((k-.5)*2.2);x.fillStyle=`rgba(255,${Math.round(255*w)},${Math.round(40+200*w)},${k*.9})`;
  x.beginPath();x.arc(p.x,p.y,p.s*(p.ty==='f'?k+.2:1),0,6.283);x.fill()});
 // ===== sóng nổ neon =====
 R=R.filter(r=>t-r.t0<900);
 R.forEach(r=>{const p=(t-r.t0)/900,mx=Math.max(W,H),rad0=Math.max(1,p*mx*.5);
  x.globalCompositeOperation='source-over';x.fillStyle=`rgba(0,0,0,${.35*(1-p)})`;x.beginPath();x.arc(r.x,r.y,rad0*1.15,0,6.283);x.fill();x.globalCompositeOperation='lighter';
  const gr=x.createRadialGradient(r.x,r.y,0,r.x,r.y,rad0);gr.addColorStop(0,`rgba(255,255,255,${1-p})`);gr.addColorStop(.4,`rgba(255,20,60,${(1-p)*.55})`);gr.addColorStop(1,'rgba(255,0,40,0)');
  x.fillStyle=gr;x.beginPath();x.arc(r.x,r.y,rad0,0,6.283);x.fill();
  for(let k=0;k<3;k++){const q=cl(p-k*.12);if(q<=0)continue;
   x.strokeStyle=k?`rgba(255,40,80,${(1-q)*.6})`:`rgba(255,255,255,${1-q})`;x.lineWidth=(10-8*q)*sc*(k?1.6:1);
   x.beginPath();x.arc(r.x,r.y,q*mx*.75,0,6.283);x.stroke()}});
 x.restore();
 formArrow(t);drawFire(t,dt);credit(t);
 // ===== vệt năng lượng đầu ngón, tia tốc độ, chữ Hán =====
 if(hands.length&&g>=1){const q=pt(hands[0][8]),l2=TR[TR.length-1];if(!l2||Math.hypot(q[0]-l2[0],q[1]-l2[1])<W*.4)TR.push([q[0],q[1],t])}
 TR=TR.filter(p=>t-p[2]<320);
 if(TR.length>2){x.save();x.globalCompositeOperation='lighter';x.lineCap='round';x.lineJoin='round';
  for(let i=1;i<TR.length;i++){const k=i/TR.length,w=(2+10*k)*sc*(g===1?1.4:1);
   x.strokeStyle=`rgba(255,30,70,${.5*k})`;x.lineWidth=w*2.2;x.beginPath();x.moveTo(TR[i-1][0],TR[i-1][1]);x.lineTo(TR[i][0],TR[i][1]);x.stroke();
   x.strokeStyle=`rgba(255,255,255,${.8*k})`;x.lineWidth=w*.5;x.stroke()}x.restore()}
 RL=RL.filter(r=>t-r.t0<380);
 RL.forEach(r=>{const p=(t-r.t0)/380,n=MOB?36:64;x.save();x.globalCompositeOperation='lighter';x.translate(r.x,r.y);
  for(let i=0;i<n;i++){const a=i/n*6.283+Math.sin(i*12.9898)*.05,r0=(80+((i*37)%7)*30)*sc*(1+p*3),r1=r0+(200+((i*53)%9)*60)*sc*(1-p*.5);
   x.strokeStyle=`rgba(255,${i%3?255:60},${i%3?255:80},${(1-p)*.8})`;x.lineWidth=(1+(i%4))*sc;x.beginPath();x.moveTo(Math.cos(a)*r0,Math.sin(a)*r0);x.lineTo(Math.cos(a)*r1,Math.sin(a)*r1);x.stroke()}x.restore()});
 KJ=KJ.filter(k=>t-k.t0<k.life);
 KJ.forEach(k=>{const p=t-k.t0,z=1+.7*Math.exp(-p/80);x.save();x.translate(k.x,k.y);x.rotate(k.r);x.scale(z,z);x.globalAlpha=cl((k.life-p)/300);x.textAlign='center';x.textBaseline='middle';
  x.font='900 '+k.sz+'px "Noto Serif JP",serif';x.lineJoin='round';x.lineWidth=k.sz*.12;x.strokeStyle='#000';x.strokeText(k.ch,0,0);
  x.shadowColor='#f03';x.shadowBlur=MOB?14:30;x.fillStyle='#fff';x.fillText(k.ch,0,0);x.restore()});
 // ===== chỉ báo cử chỉ =====
 if(signing&&sg){x.save();x.strokeStyle='#fff';x.shadowColor='#f03';x.shadowBlur=18;x.lineWidth=5*sc;x.beginPath();x.arc(sgPos[0],sgPos[1],40*sc,-1.57,-1.57+6.283*cl((t-sg)/500));x.stroke();x.restore()}
 if(hands.length&&!signing){const h=hands[0],T=t-gS;
  if(g===1&&slashOK()){const q=pt(h[8]);
   if(T>=0&&T<1000){x.save();x.strokeStyle='#fff';x.shadowColor='#f03';x.shadowBlur=14;x.lineWidth=4*sc;x.beginPath();x.arc(q[0],q[1],28*sc,-1.57,-1.57+6.283*T/1000);x.stroke();x.restore()}
   if(red){x.save();x.globalCompositeOperation='lighter';const r=70*sc*(1+.18*Math.sin(t/55));
    const gr=x.createRadialGradient(q[0],q[1],0,q[0],q[1],r);gr.addColorStop(0,'rgba(255,255,255,1)');gr.addColorStop(.22,'rgba(255,30,70,.95)');gr.addColorStop(1,'rgba(255,0,40,0)');
    x.fillStyle=gr;x.beginPath();x.arc(q[0],q[1],r,0,6.283);x.fill();
    x.strokeStyle='rgba(255,255,255,.85)';x.lineWidth=1.8*sc;x.shadowColor='#f03';x.shadowBlur=12;
    for(let i=0;i<4;i++){const an=t/350+i*1.5708;x.beginPath();x.moveTo(q[0]+Math.cos(an)*r*.25,q[1]+Math.sin(an)*r*.25);x.lineTo(q[0]+Math.cos(an)*r*.9,q[1]+Math.sin(an)*r*.9);x.stroke()}
    x.restore();if(P.length<MAXP&&Math.random()<.6)P.push({x:q[0],y:q[1],vx:rn(-200,200)*sc,vy:rn(-260,-40)*sc,l:0,m:rn(.2,.5),s:rn(3,5)*sc,ty:'s'})}}
  }
 if(false)hands.forEach(hh=>{if(fing(hh)!==5)return;const p=palm(hh),r=150*sc;x.save();x.globalCompositeOperation='lighter';
  const gr=x.createRadialGradient(p[0],p[1],0,p[0],p[1],r);gr.addColorStop(0,'rgba(255,255,255,.55)');gr.addColorStop(.35,'rgba(255,20,60,.4)');gr.addColorStop(1,'rgba(255,0,40,0)');
  x.fillStyle=gr;x.beginPath();x.arc(p[0],p[1],r,0,6.283);x.fill();x.restore()});
 x.restore();
 if(!MOB&&shake>28){x.save();x.globalCompositeOperation='lighter';x.globalAlpha=.3;x.drawImage(c,shake*.25,0);x.globalAlpha=.2;x.drawImage(c,-shake*.25,0);x.restore()}
 if(flash>.01){x.fillStyle=flash>.55?`rgba(255,255,255,${flash*.8})`:`rgba(255,20,50,${flash*.7})`;x.fillRect(0,0,W,H);flash*=.86}
 if(blk>.01){x.fillStyle=`rgba(0,0,0,${blk*.9})`;x.fillRect(0,0,W,H);blk*=.88}
 if(inv>0){x.save();x.globalCompositeOperation='difference';x.fillStyle='#fff';x.fillRect(0,0,W,H);x.restore();inv--}
}
function frame(t){
 const dt=Math.min(.05,(t-last)/1000||.016);last=t;
 x.setTransform(1,0,0,1,0,0);
 if(v.videoWidth){vw=v.videoWidth;vh=v.videoHeight;AR=vw/vh}
 const s0=Math.min(W/vw,H/vh);dw=vw*s0;dh=vh*s0;offX=(W-dw)/2;offY=(H-dh)/2;
 x.save();x.translate(W,0);x.scale(-1,1);
 if(v.readyState>=2){x.fillStyle='#060000';x.fillRect(0,0,W,H);x.drawImage(v,offX,offY,dw,dh)}else{x.fillStyle='#111';x.fillRect(0,0,W,H)}
 x.restore();
 logic(t,dt);render(t,t<hs?dt*.15:dt);
 drawHands(t);updateHud(t);codeState(t);
 requestAnimationFrame(frame)}

addEventListener('keydown',e=>{if(e.target&&e.target.tagName==='INPUT')return;if(e.key==='d'||e.key==='D')toggleDomain(performance.now());if(e.key==='s'||e.key==='S')showSk=!showSk;if(e.key==='m'||e.key==='M')document.getElementById('bMute').click()});
document.getElementById('go').onclick=async()=>{
 const err=document.getElementById('err'),btn=document.getElementById('go');audioInit();btn.disabled=true;btn.textContent='Đang tải mô hình…';
 try{
  const hs=new Hands({locateFile:f=>`https://cdn.jsdelivr.net/npm/@mediapipe/hands@0.4.1646424915/${f}`});
  hs.setOptions({maxNumHands:2,modelComplexity:MOB?0:1,minDetectionConfidence:.6,minTrackingConfidence:.5});
  hs.onResults(r=>{processHands(r.multiHandLandmarks||[]);ready=true;detCnt++});
  await hs.initialize();v.setAttribute('playsinline','');v.muted=true;v.srcObject=await navigator.mediaDevices.getUserMedia({video:{facingMode:'user',width:{ideal:640},height:{ideal:480},frameRate:{ideal:30}},audio:false});
  await v.play();document.getElementById('start').style.display='none';
  (async function pump(){if(v.readyState>=2)await hs.send({image:v});requestAnimationFrame(pump)})();
  requestAnimationFrame(frame);
 }catch(e){btn.disabled=false;btn.textContent='Thử lại';err.textContent='Không bật được camera hoặc tải MediaPipe: '+e.message+'. Hãy mở file bằng Chrome/Edge, cho phép camera và bật internet.'}
};

const FN=['Cái','Trỏ','Giữa','Nhẫn','Út'],GN={'-2':'không thấy tay','-1':'chưa rõ',0:'nắm tay',1:'1 ngón',2:'2 ngón',3:'3 ngón',4:'4 ngón',5:'5 ngón'};
const CN=[[0,1],[1,2],[2,3],[3,4],[0,5],[5,6],[6,7],[7,8],[5,9],[9,10],[10,11],[11,12],[9,13],[13,14],[14,15],[15,16],[13,17],[17,18],[18,19],[19,20],[0,17]];
const finOf=i=>i<=4?0:Math.ceil(i/4)-1;
function drawHands(t){
 if(!showSk)return;
 hands.forEach((h,hi)=>{const e=fingE(h),p=h.map(pt),G=fing(h);
  x.save();x.lineCap='round';x.lineJoin='round';
  CN.forEach(([a,b])=>{const palmL=(a===0&&(b===5||b===17))||b-a===4;
   x.strokeStyle=palmL?'rgba(255,255,255,.6)':(e[finOf(b)]?'#ffffff':'#ff2a4a');x.lineWidth=(palmL?2:4)*Math.max(.7,sc*.8);
   x.shadowColor=x.strokeStyle;x.shadowBlur=8;x.beginPath();x.moveTo(...p[a]);x.lineTo(...p[b]);x.stroke()});
  x.shadowBlur=0;x.font='bold '+Math.round(12*Math.max(.9,sc))+'px system-ui,sans-serif';x.lineWidth=3;x.strokeStyle='#000';
  p.forEach((q,i)=>{const tip=i>0&&i%4===0,f=finOf(i);
   x.fillStyle=tip?(e[f]?'#ffffff':'#ff2a4a'):'#fff';x.beginPath();x.arc(q[0],q[1],(tip?7:4)*Math.max(.8,sc*.8),0,6.283);x.fill();
   if(tip){const tx=FN[f]+(e[f]?' ✓':' ✗');x.strokeText(tx,q[0]+10,q[1]-8);x.fillText(tx,q[0]+10,q[1]-8)}});
  const lb=`Tay ${hi+1}: ${GN[G]}`;x.fillStyle='#fff';x.strokeText(lb,p[0][0]-20,p[0][1]+28);x.fillText(lb,p[0][0]-20,p[0][1]+28);
  x.restore()})}
function updateHud(t){
 if(t-hudT<100)return;hudT=t;
 if(t-detLast>1000){detRate=detCnt;detCnt=0;detLast=t}
 const L=[],Wn=m=>L.push('<span style="color:#ffb0c0">⚠ '+m+'</span>');
 L.push(`Mô hình: ${ready?'<b>sẵn sàng</b> ('+detRate+' khung/s)':'đang tải…'} · Số tay: <b>${hands.length}</b> · Lãnh địa: <b>${domain?'ĐANG MỞ':'chưa mở'}</b>`);
 if(!ready)Wn('Đang tải mô hình nhận diện, cần internet.');
 else if(!hands.length)Wn('Không thấy tay: đưa tay vào khung hình, đủ sáng, nền không quá rối.');
 else if(detRate<8)Wn('Nhận diện chậm ('+detRate+' khung/s): đóng tab khác hoặc dùng Chrome.');
 hands.forEach((h,i)=>{const e=fingE(h),sz=dd(h[0],h[9]);
  L.push(`Tay ${i+1}: `+e.map((o,k)=>`<span style="color:${o?'#ffffff':'#ff4060'}">${FN[k]}${o?'✓':'✗'}<small>${Math.round(((h.sc||[])[k]||0)*100)}</small></span>`).join(' ')+` → <b>${GN[fing(h)]}</b>`);
  if(sz<.07)Wn(`Tay ${i+1} quá xa camera: đưa lại gần.`);
  if(sz>.4)Wn(`Tay ${i+1} quá gần camera: đưa ra xa một chút.`);
  if(h.some(l=>l.x<.02||l.x>.98||l.y<.02||l.y>.98))Wn(`Tay ${i+1} chạm mép khung hình.`)});
 if(!domain){
  if(hands.length===1)L.push('<span style="opacity:.75">Mọi cử chỉ dùng được ngay · chụm 2 tay (hoặc nút Lãnh địa) để tăng sức mạnh</span>');
  else if(hands.length===2){const z=(dd(hands[0][0],hands[0][9])+dd(hands[1][0],hands[1][9]))/2,dm=dd(hands[0][12],hands[1][12])/z,di=dd(hands[0][8],hands[1][8])/z;
   L.push(`Chụm tay: ngón giữa ${dm.toFixed(1)}/0.9 · ngón trỏ ${di.toFixed(1)}/1.5 `+(signing?`<b>→ giữ ${Math.round(cl((t-sg)/500)*100)}%</b>`:'(chưa đủ gần)'))}
 }
 if(hands.length){
  const T=t-gS;
  if(signing)L.push('Đang chụm tay…');
  else if(g===-1)Wn('Cử chỉ chưa rõ: duỗi thẳng hoặc gập hẳn từng ngón, lòng bàn tay quay về camera.');
  else if(g===0)L.push(fireOn&&t-fireOn<2500?'<b>Nắm tay → nổ!</b>':'Nắm tay (mở 5 ngón trước rồi nắm lại để nổ).');
  else if(g===1)L.push(T<1000?`Giữ 1 ngón: ${Math.round(Math.max(0,T)/10)}%`:red?'<b>Ngón đã đỏ → vung ngón để chém</b>':'Chờ chiêu tiếp…');
  else if(g===2)L.push('Chém liên tục');
  else if(g===3)L.push('Chém thành chữ '+NAME);
  else if(g===4)L.push('Mũi tên đang hình thành ('+Math.round(arrowCh*100)+'%) → gập tay lại để bắn nảy');
  else if(g===5)L.push('<b>Tay đang cháy → nắm lại để nổ</b>')}
 if(!MOB)L.push('<span style="opacity:.6">Phím S: khung xương · D: lãnh địa · C: code · M: âm thanh</span>');
 hud.innerHTML=L.join('<br>')}

document.getElementById('bDom').onclick=()=>toggleDomain(performance.now());
document.getElementById('bSk').onclick=()=>{showSk=!showSk};

// ================= ÂM THANH (tổng hợp bằng WebAudio, không cần file) =================
const AU={ctx:null,mute:false};
function audioInit(){
 if(AU.ctx){AU.ctx.resume&&AU.ctx.resume();return}
 const Ctx=window.AudioContext||window.webkitAudioContext;if(!Ctx)return;
 const a=AU.ctx=new Ctx();a.resume&&a.resume();
 AU.master=a.createGain();AU.master.gain.value=AU.mute?0:.8;
 const cp=a.createDynamicsCompressor();AU.master.connect(cp);cp.connect(a.destination);
 const nb=a.createBuffer(1,a.sampleRate*2,a.sampleRate),d=nb.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;AU.noise=nb;
 // tiếng ù nền của lãnh địa
 const o1=a.createOscillator(),o2=a.createOscillator(),lp=a.createBiquadFilter(),dg=a.createGain(),lf=a.createOscillator(),lg=a.createGain();
 o1.type=o2.type='sawtooth';o1.frequency.value=55;o2.frequency.value=55.6;lp.type='lowpass';lp.frequency.value=180;dg.gain.value=0;
 o1.connect(lp);o2.connect(lp);lp.connect(dg);dg.connect(AU.master);lf.frequency.value=.15;lg.gain.value=70;lf.connect(lg);lg.connect(lp.frequency);
 o1.start();o2.start();lf.start();AU.dg=dg;
 // tiếng lửa cháy
 const fs=a.createBufferSource(),fb=a.createBiquadFilter(),fg=a.createGain();fs.buffer=AU.noise;fs.loop=true;fb.type='bandpass';fb.frequency.value=900;fb.Q.value=.6;fg.gain.value=0;
 fs.connect(fb);fb.connect(fg);fg.connect(AU.master);fs.start();AU.fg=fg}
const au=()=>AU.ctx&&!AU.mute?AU.ctx:null;
function nz(dur,type,f0,f1,q,vol,dl=0){const a=au();if(!a)return;const t=a.currentTime+dl,s=a.createBufferSource(),f=a.createBiquadFilter(),g=a.createGain();
 s.buffer=AU.noise;s.loop=true;f.type=type;f.Q.value=q;f.frequency.setValueAtTime(f0,t);f.frequency.exponentialRampToValueAtTime(Math.max(20,f1),t+dur);
 g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(Math.max(.0002,vol),t+Math.min(.02,dur*.2));g.gain.exponentialRampToValueAtTime(.0001,t+dur);
 s.connect(f);f.connect(g);g.connect(AU.master);s.start(t,Math.random());s.stop(t+dur+.05)}
function tone(type,f0,f1,dur,vol,dl=0){const a=au();if(!a)return;const t=a.currentTime+dl,o=a.createOscillator(),g=a.createGain();
 o.type=type;o.frequency.setValueAtTime(f0,t);o.frequency.exponentialRampToValueAtTime(Math.max(20,f1),t+dur);
 g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(Math.max(.0002,vol),t+Math.min(.015,dur*.2));g.gain.exponentialRampToValueAtTime(.0001,t+dur);
 o.connect(g);g.connect(AU.master);o.start(t);o.stop(t+dur+.05)}
function bell(v=1,dl=0){[196,392,588,784,1176].forEach((f,i)=>tone('sine',f,f*.998,3.2-i*.4,.14*v/(i+1),dl))}
let lastSl=0;
function sfxSlash(v=1){if(!au())return;const n=performance.now();if(n-lastSl<80)return;lastSl=n;
 nz(.2,'bandpass',7000,700,1.1,.45*v);nz(.08,'highpass',5000,5000,.6,.25*v);tone('triangle',2600,1900,.3,.07*v);tone('sine',3900,3500,.35,.04*v)}
function sfxStroke(i,last){nz(.16,'bandpass',5000,900,1.2,.5);tone('triangle',1800+i*120,1400+i*80,.3,.08);if(last){tone('sine',90,32,1.2,.9);nz(1,'lowpass',1200,80,.7,.6);bell(.3)}}
function sfxSplit(){nz(.4,'bandpass',9000,250,.8,.8);tone('sine',150,34,.7,.95,.04);nz(.5,'highpass',3500,1800,.5,.45,.08);nz(.9,'lowpass',2200,100,.6,.55,.05);tone('sine',1800,1700,1.4,.07,.1);tone('triangle',3200,3000,.9,.04,.12)}
function sfxBoom(){tone('sine',95,26,1.7,1);nz(1.8,'lowpass',2800,60,.7,1);nz(.6,'highpass',2500,700,.5,.55);for(let i=0;i<9;i++)nz(.05,'bandpass',rn(1500,5000),rn(800,3000),1,.25,.3+i*.07+Math.random()*.05)}
function sfxDomain(){tone('sine',70,28,1.6,1);nz(1.1,'bandpass',150,5000,2.5,.5);bell(1,1.1);nz(1.8,'lowpass',500,100,.8,.6,1.3);
 for(let i=0;i<8;i++)nz(.06,'bandpass',rn(800,3000),rn(500,2000),2,.3,1.5+i*.18);
 tone('sine',55,26,1.4,1,3);nz(1,'lowpass',1500,60,.8,.8,3);bell(.6,3);tone('sawtooth',110,55,3,.1,1.3)}
function sfxDomainOff(){nz(1,'lowpass',2500,80,.7,.5);tone('sine',120,30,1,.6)}
function sfxCharge(){tone('sine',180,950,1,.18);tone('triangle',360,1900,1,.07);nz(1,'bandpass',300,5000,3,.12)}
function sfxRed(){tone('sine',1900,2600,.35,.2);tone('sine',3800,5200,.4,.08);nz(.15,'highpass',6000,6000,.5,.25)}
function sfxArrowCharge(){tone('sawtooth',90,420,.5,.1);nz(.5,'bandpass',200,2500,2,.3)}
function sfxArrow(){nz(1,'bandpass',400,3500,1.4,.8);tone('sawtooth',320,70,.9,.3);nz(1.3,'lowpass',2000,200,.7,.5);tone('sine',70,35,.5,.7)}
function sfxIgnite(){nz(.6,'bandpass',250,2800,1.2,.55);tone('sawtooth',110,260,.5,.1)}
function sfxSign(){tone('sine',140,420,.5,.2);tone('triangle',280,840,.5,.07)}
function drone(on){const a=AU.ctx;if(a&&AU.dg)AU.dg.gain.setTargetAtTime(on?.16:0,a.currentTime,on?.8:.4)}
function fireSnd(on){const a=AU.ctx;if(!a||!AU.fg)return;AU.fg.gain.setTargetAtTime(on?.28:0,a.currentTime,.1);if(on&&Math.random()<.35)nz(.03,'highpass',4000,4000,.5,.18)}
function pop(ch,px,py,sz,life=900){KJ.push({ch,x:px,y:py,t0:performance.now(),life,sz,r:rn(-.25,.25)})}
document.getElementById('bMute').onclick=e=>{audioInit();AU.mute=!AU.mute;if(AU.master)AU.master.gain.value=AU.mute?0:.8;e.target.textContent='Âm thanh: '+(AU.mute?'Tắt':'Bật')};

// ================= CHÉM XÉ MÀN HÌNH =================
function tearDraw(s,p,e,cheap,light,flat=0){
 const dx=s.b[0]-s.a[0],dy=s.b[1]-s.a[1],L=Math.hypot(dx,dy)||1,ux=dx/L,uy=dy/L,nx=-uy,ny=ux,m=Math.max(2,Math.floor(L*e/24));
 const g0=s.w*sc*5*(p<.25?p/.25:1-(p-.25)/.75*.85),eL=[],eR=[];
 for(let i=0;i<=m;i++){const u=i/m*L*e,gw=g0*(flat+(1-flat)*Math.pow(Math.sin(Math.PI*i/m),.6))/2,j=s.jit[i%60]*9*sc,bx=s.a[0]+ux*u+nx*j,by=s.a[1]+uy*u+ny*j;
  eL.push([bx+nx*gw,by+ny*gw]);eR.push([bx-nx*gw,by-ny*gw])}
 const band=70*sc,off=g0*.45,path=(ed)=>{x.beginPath();ed.forEach((q,i)=>i?x.lineTo(q[0],q[1]):x.moveTo(q[0],q[1]))};
 (cheap?[]:[[eL,1],[eR,-1]]).forEach(([ed,sg])=>{x.save();path(ed);for(let i=ed.length-1;i>=0;i--)x.lineTo(ed[i][0]+nx*sg*band,ed[i][1]+ny*sg*band);x.closePath();x.clip();
  x.setTransform(1,0,0,1,0,0);x.drawImage(c,nx*sg*off,ny*sg*off);x.restore()});
 path(eL);for(let i=eR.length-1;i>=0;i--)x.lineTo(eR[i][0],eR[i][1]);x.closePath();if(light){x.save();x.globalCompositeOperation='lighter';x.shadowColor='#f03';x.shadowBlur=MOB?16:38;x.fillStyle='rgba(255,235,240,.92)';x.fill();x.restore()}else{x.fillStyle='rgba(0,0,0,.93)';x.fill()}
 x.save();x.globalCompositeOperation='lighter';x.lineJoin='round';x.shadowColor='#f03';x.shadowBlur=MOB?8:18;
 [eL,eR].forEach(ed=>{path(ed);x.strokeStyle='rgba(255,255,255,.9)';x.lineWidth=1.6*sc;x.stroke()});x.restore()}
function sfxTear(v=1){nz(.4,'highpass',1200,7000,.7,.5*v);nz(.3,'bandpass',300,100,1,.7*v);for(let i=0;i<6;i++)nz(.03,'highpass',3000,3000,.5,.3*v,i*.04+Math.random()*.03)}
// ================= DÒNG CREDIT =================
function credit(t){if(!introT)introT=t;const p=t-introT;if(p>4200)return;
 const k=cl(p/500)*cl((4200-p)/600),fs=Math.min(W*.085,60*Math.max(1,sc*.8));
 x.save();x.globalAlpha=k;x.textAlign='center';x.translate(W/2,H*.5);
 if(p<500)slashLine([-W*.45,0],[-W*.45+W*.9*cl(p/260),0],1-p/500,8*sc);
 x.beginPath();x.rect(-W/2,-fs*1.3,W*cl((p-120)/380),fs*2.8);x.clip();
 x.font='900 '+fs+'px "Noto Serif JP",system-ui,sans-serif';x.lineJoin='round';x.lineWidth=fs*.1;x.strokeStyle='#000';x.strokeText('HIỆU ỨNG SUKUNA',0,0);
 x.shadowColor='#f03';x.shadowBlur=MOB?14:30;x.fillStyle='#fff';x.fillText('HIỆU ỨNG SUKUNA',0,0);
 x.font='700 '+fs*.46+'px system-ui,sans-serif';x.lineWidth=fs*.06;x.strokeText('làm bởi TikTok: vinhvinh',0,fs*.8);x.fillStyle='#ff2a4a';x.fillText('làm bởi TikTok: vinhvinh',0,fs*.8);
 x.restore()}
// ================= CODE ĐANG CHẠY (bật bằng nút "Code" hoặc phím C) =================
const CODE={on:false,last:{}},SRC={},GATE_SLASH=false,slashOK=()=>!GATE_SLASH||domain;
function pretty(src){let o='',d=0,p=0,q='';
 for(let i=0;i<src.length;i++){const ch=src[i];
  if(q){o+=ch;if(ch===q&&src[i-1]!=='\\')q='';continue}
  if(ch==="'"||ch==='"'||ch==='`'){q=ch;o+=ch;continue}
  if(ch==='(')p++;if(ch===')')p--;
  if(ch==='{'){d++;o+='{\n'+'  '.repeat(d);continue}
  if(ch==='}'){d=Math.max(0,d-1);o=o.replace(/\s+$/,'')+'\n'+'  '.repeat(d)+'}';const n=src[i+1];if(n&&!';),}\n'.includes(n))o+='\n'+'  '.repeat(d);continue}
  if(ch===';'&&p<=0){o+=';\n'+'  '.repeat(d);continue}
  o+=ch}
 return o.replace(/[ \t]+\n/g,'\n').replace(/\n\s*\n/g,'\n')}
function hl(code){return code.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;')
 .replace(/(\/\/.*)|('[^'\n]*'|"[^"\n]*"|`[^`]*`)|\b(function|const|let|var|if|else|for|return|new|of|in|true|false|null)\b|\b(\d+\.?\d*)\b/g,
  (m,cm,st,kw,nu)=>cm?'<i class="c">'+cm+'</i>':st?'<i class="s">'+st+'</i>':kw?'<i class="k">'+kw+'</i>':'<i class="n">'+nu+'</i>')}
function codeLog(name,src,note){if(!CODE.on)return;const n=performance.now(),L=CODE.last[name],log=document.getElementById('codeLog');
 if(L&&n-L.t<450){L.c++;L.t=n;L.el.querySelector('.cc').textContent='×'+L.c;return}
 const el=document.createElement('div');el.className='ce';
 el.innerHTML='<span class="cn">'+name+'</span> <span class="ct">'+(n/1000).toFixed(2)+'s</span> <span class="cc"></span>'+(note?'<div class="ct">'+note+'</div>':'')+'<pre>'+hl(pretty(src).split('\n').slice(0,16).join('\n'))+'</pre>';
 log.insertBefore(el,log.firstChild);while(log.children.length>14)log.removeChild(log.lastChild);CODE.last[name]={t:n,c:1,el}}
let cst=0,fpsC=0,fpsT=0,fpsV=0;
function codeState(t){fpsC++;if(t-fpsT>1000){fpsV=fpsC;fpsC=0;fpsT=t}
 if(!CODE.on||t-cst<200)return;cst=t;
 document.getElementById('codeSt').textContent=`g=${g} lãnh_địa=${domain} tay=${hands.length} hạt=${P.length} chém=${S.length} fps=${fpsV}`}
const LSRC=logic.toString();
function onGesture(t,og){if(og===4&&g!==4&&arrowCh>.25)launchArrow(null,t);
 if(g===3&&slashOK())buildVinh(t);if(g===1&&slashOK())sfxCharge();if(g===4)sfxArrowCharge();if(g===5)sfxIgnite();
 if(!CODE.on)return;
 const K={1:['if(g===1&&slashOK()){','if(g===2&&'],2:['if(g===2&&','if(g===4)'],4:['if(g===4)','if(g===0&&'],0:['if(g===0&&','hands.forEach(hh=>'],5:['hands.forEach(hh=>','\n}']}[g];
 if(g===3)codeLog('cử chỉ 3 ngón → viết tên',SRC.buildVinh||'','hàm buildVinh() dựng các nét chữ');
 else if(K){const i=LSRC.indexOf(K[0]),j=LSRC.indexOf(K[1],i+1);if(i>=0)codeLog('cử chỉ '+(g===0?'nắm tay':g+' ngón'),LSRC.slice(i,j>i?j:i+500),'đoạn trong logic() chạy khi nhận cử chỉ này')}}
['toggleDomain','boom','launchArrow','buildVinh','rndSlash','shards','sfxSplit','sfxBoom','sfxArrow','sfxDomain','sfxRed','sfxCharge','sfxIgnite','sfxStroke','sfxTear','tearDraw','arrowHit','bigSlash'].forEach(nm=>{
 const f=globalThis[nm];if(typeof f!=='function')return;const src=f.toString();SRC[nm]=src;
 if(nm==='tearDraw')return;globalThis[nm]=function(...a){if(CODE.on)codeLog(nm+'()',src);return f.apply(this,a)}});
document.getElementById('bCode').onclick=()=>{CODE.on=!CODE.on;document.getElementById('code').classList.toggle('on',CODE.on);
 if(CODE.on)codeLog('bắt đầu theo dõi','function ghiLog(){/* mỗi hiệu ứng chạy sẽ hiện mã nguồn của nó ở đây */}','làm cử chỉ hoặc bấm nút để xem code chạy')};
addEventListener('keydown',e=>{if(e.target&&e.target.tagName==='INPUT')return;if(e.key==='c'||e.key==='C')document.getElementById('bCode').click()});

// ================= CHÉM 2 NGÓN: dài + nặng =================
function bigSlash(t,h){
 const q=pt(h[8]),q2=pt(h[12]),cx=(q[0]+q2[0])/2+rn(-.15,.15)*W,cy=(q[1]+q2[1])/2+rn(-.15,.15)*H,a=rn(0,3.1416),L=Math.hypot(W,H)*rn(1,1.4)*(domain?1.35:1);
 const mk=an=>S.push({a:[cx-Math.cos(an)*L/2,cy-Math.sin(an)*L/2],b:[cx+Math.cos(an)*L/2,cy+Math.sin(an)*L/2],t0:t,life:700,w:rn(6,9)*(domain?1.6:1),tear:true,jit:Array.from({length:60},()=>rn(-1,1))});
 sfxSlash(1);sfxTear(1.3);tone('sine',120,40,.4,.6);mk(a);if(Math.random()<(domain?.85:.4))mk(a+rn(.9,2.2));if(domain)mk(a+rn(-.5,.5));
 shake=Math.max(shake,28*(domain?1.4:1));hs=t+55;flash=Math.max(flash,.22);burst(cx,cy,MOB?10:22,600*sc,'s');
 if(t-lastPop>260){lastPop=t;pop(Math.random()<.5?'解':'捌',cx,cy,Math.min(W,H)*.2,650)}}
// ================= MŨI TÊN: hình thành dần, bắn nảy, chém dọc đường bay =================
function pushCut(a,t){CT.push({a:[a.lx,a.ly],b:[a.x,a.y],t0:t,w:rn(3,5),jit:Array.from({length:60},()=>rn(-1,1))});a.lx=a.x;a.ly=a.y;if(CT.length>(domain?110:70))CT.shift()}
function sfxBounce(){tone('sine',160,50,.35,.7);nz(.25,'highpass',2000,6000,.7,.45);tone('triangle',2200,1500,.3,.08);sfxTear(.8)}
function arrowHit(a,t){
 shake=Math.max(shake,26);flash=Math.max(flash,.3);R.push({x:a.x,y:a.y,t0:t});burst(a.x,a.y,MOB?24:50,700*sc,'s');shards(a.x,a.y,MOB?4:8,600*sc);hs=t+70;sfxBounce();
 if(a.bn>=a.max){boom([a.x,a.y],t);return}
 S.push({a:[a.x,a.y],b:[a.x+a.vx*.4,a.y+a.vy*.4],t0:t,life:520,w:rn(5,8),tear:true,jit:Array.from({length:60},()=>rn(-1,1))});
 if(a.bn===1)inv=1;if(a.bn%2===1)pop('開',a.x,a.y,Math.min(W,H)*.16,600)}
function formArrow(t){const c0=arrowCh;if(c0<=0||!aim)return;
 const dx=Math.cos(aim.ang),dy=Math.sin(aim.ang),len=(60+360*c0)*sc,tx=aim.x+dx*40*sc,ty=aim.y+dy*40*sc,hx=tx+dx*len,hy=ty+dy*len,rr=(40+80*c0)*sc;
 x.save();x.globalCompositeOperation='lighter';x.lineCap='round';
 let gr=x.createRadialGradient(aim.x,aim.y,0,aim.x,aim.y,rr);gr.addColorStop(0,'rgba(255,255,255,.9)');gr.addColorStop(.35,'rgba(255,20,60,.6)');gr.addColorStop(1,'rgba(255,0,40,0)');
 x.fillStyle=gr;x.beginPath();x.arc(aim.x,aim.y,rr,0,6.283);x.fill();
 x.shadowColor='#f03';x.shadowBlur=MOB?12:30;
 x.strokeStyle=`rgba(255,30,70,${.35+.5*c0})`;x.lineWidth=(10+10*c0)*sc;x.beginPath();x.moveTo(tx,ty);x.lineTo(hx,hy);x.stroke();
 x.strokeStyle=`rgba(255,255,255,${.4+.55*c0})`;x.lineWidth=(3+3*c0)*sc;x.stroke();
 if(c0>.5){const k=cl((c0-.5)/.5),r=(14+34*k)*sc;
  x.fillStyle=`rgba(255,40,70,${.4+.6*k})`;x.beginPath();x.moveTo(hx+dx*r*1.7,hy+dy*r*1.7);x.lineTo(hx-dy*r,hy+dx*r);x.lineTo(hx+dy*r,hy-dx*r);x.closePath();x.fill();
  x.fillStyle=`rgba(255,255,255,${.5+.5*k})`;x.beginPath();x.moveTo(hx+dx*r*1.1,hy+dy*r*1.1);x.lineTo(hx-dy*r*.5,hy+dx*r*.5);x.lineTo(hx+dy*r*.5,hy-dx*r*.5);x.closePath();x.fill()}
 x.shadowBlur=MOB?6:14;x.strokeStyle='#fff';x.lineWidth=3*sc;x.beginPath();x.arc(aim.x,aim.y,(46+10*Math.sin(t/120))*sc,-1.57,-1.57+6.283*c0);x.stroke();
 if(c0>=1){x.strokeStyle=`rgba(255,255,255,${.5+.5*Math.sin(t/60)})`;x.lineWidth=4*sc;x.beginPath();x.arc(aim.x,aim.y,70*sc,0,6.283);x.stroke()}
 x.restore();
 if(P.length<MAXP&&Math.random()<.7){const an=rn(0,6.283),r=rn(140,260)*sc;P.push({x:aim.x+Math.cos(an)*r,y:aim.y+Math.sin(an)*r,vx:-Math.cos(an)*r*2.2,vy:-Math.sin(an)*r*2.2,l:0,m:.45,s:rn(3,6)*sc,ty:'s'})}}
// ================= LỬA TRÊN TAY (5 ngón) — kiểu anime: đỏ sẫm → cam → vàng → trắng vàng + vân nứt sáng =================
const FCOL=[[142,18,4],[232,64,12],[255,138,26],[255,201,60],[255,243,184]],FSZ=[[1,1],[.86,.92],[.72,.82],[.54,.66],[.3,.45]],FJ=[[1,2,3,4],[5,6,7,8],[9,10,11,12],[13,14,15,16],[17,18,19,20]];
function tongue(bx,by,hh,ww,sw,dx,dy,c,comp){
 const nx=-dy,ny=dx,Pt=(u,v)=>[bx+dx*u+nx*v,by+dy*u+ny*v],A=Pt(0,-ww),B=Pt(hh*.3,-ww*1.25),C=Pt(hh*.68,-ww*.45+sw*.8),D=Pt(hh,sw*1.3),E=Pt(hh*.62,ww*.55+sw*.7),F=Pt(hh*.25,ww*1.2),G=Pt(0,ww);
 const gr=x.createLinearGradient(bx,by,D[0],D[1]),cs=`${c[0]},${c[1]},${c[2]}`;gr.addColorStop(0,`rgba(${cs},1)`);gr.addColorStop(.72,`rgba(${cs},.88)`);gr.addColorStop(1,`rgba(${cs},0)`);
 x.globalCompositeOperation=comp;x.fillStyle=gr;x.beginPath();x.moveTo(A[0],A[1]);x.bezierCurveTo(B[0],B[1],C[0],C[1],D[0],D[1]);x.bezierCurveTo(E[0],E[1],F[0],F[1],G[0],G[1]);x.closePath();x.fill()}
function aflame(bx,by,hh,ww,t,ph,dx,dy,big){
 const sw=(Math.sin(t/120+ph)*.55+Math.sin(t/53+ph*2.1)*.3)*ww,nx=-dy,ny=dx;
 FCOL.forEach((c,k)=>{if(k===0&&!big&&MOB)return;const wk=FSZ[k][0],hk=FSZ[k][1],comp=k<3?'source-over':'lighter';
  tongue(bx,by,hh*hk,ww*wk,sw*hk,dx,dy,c,comp);
  if(big&&k<4)tongue(bx+nx*ww*.9,by+ny*ww*.9,hh*hk*.62,ww*wk*.6,sw*hk*1.4,dx,dy,c,comp)});
 if(big){x.globalCompositeOperation='lighter';x.strokeStyle='rgba(255,226,110,.85)';x.lineWidth=1.6*sc;x.lineCap='round';
  for(let v=0;v<(MOB?2:3);v++){x.beginPath();for(let i=0;i<=5;i++){const u=hh*(.12+.14*i),off=(v-1)*ww*.45+Math.sin(t/90+i*2.3+v*1.7+ph)*ww*.14,px=bx+dx*u+nx*off,py=by+dy*u+ny*off;i?x.lineTo(px,py):x.moveTo(px,py)}x.stroke()}}}
function drawFire(t,dt){
 const burn=burning.length>0;fireRamp+=((burn?1:0)-fireRamp)*Math.min(1,dt*(burn?3:6));if(burn)lastBurn=burning;
 if(fireRamp<.03)return;const r=fireRamp;
 x.save();
 lastBurn.forEach((h,hi)=>{const p2=h.map(pt),hs2=Math.hypot(p2[9][0]-p2[0][0],p2[9][1]-p2[0][1])||80*sc,pc=palm(h);
  x.globalCompositeOperation='source-over';let g=x.createRadialGradient(pc[0],pc[1],hs2*.5,pc[0],pc[1],hs2*5);g.addColorStop(0,'rgba(40,4,0,0)');g.addColorStop(1,`rgba(25,2,0,${.45*r})`);x.fillStyle=g;x.fillRect(0,0,W,H);
  x.globalCompositeOperation='lighter';g=x.createRadialGradient(pc[0],pc[1],0,pc[0],pc[1],hs2*3);g.addColorStop(0,`rgba(255,170,60,${.65*r})`);g.addColorStop(.4,`rgba(255,90,20,${.4*r})`);g.addColorStop(1,'rgba(200,30,0,0)');
  x.fillStyle=g;x.beginPath();x.arc(pc[0],pc[1],hs2*3,0,6.283);x.fill();
  const ax=(p2[0][0]-p2[9][0])/hs2,ay=(p2[0][1]-p2[9][1])/hs2;
  (MOB?[.5,1.3]:[.4,1,1.7]).forEach((u,i)=>aflame(p2[0][0]+ax*hs2*u,p2[0][1]+ay*hs2*u,hs2*(1.35-.2*i)*r,hs2*.3*r,t,i*2.7+hi*5,Math.sin(i*.3-.2)*.25,-.97,true));
  for(let k=-3;k<=3;k++){if(MOB&&Math.abs(k)>2)continue;const an=k*.17;
   aflame(pc[0]+k*hs2*.22,pc[1]+hs2*.08*Math.abs(k),hs2*(1.75-.17*Math.abs(k))*(1+.12*Math.sin(t/80+k))*r,hs2*.26*r,t,k*1.3+hi,Math.sin(an),-Math.cos(an),true)}
  FJ.forEach((j,f)=>{(MOB?[2,3]:[1,2,3]).forEach(q=>{const a=p2[j[q]],b=p2[j[q-1]],ex=q===3;let dx=a[0]-b[0],dy=a[1]-b[1];const L=Math.hypot(dx,dy)||1;dx=dx/L*.5;dy=dy/L*.5-.9;const L2=Math.hypot(dx,dy);
   aflame(ex?a[0]:b[0],ex?a[1]:b[1],hs2*(ex?1.05:.7)*r*(1+.14*Math.sin(t/95+f*1.9+q)),hs2*(ex?.17:.14)*r,t,f*1.9+q*.7+hi*3,dx/L2,dy/L2,false)})})});
 x.restore()}
function sfxRoar(){nz(1.6,'lowpass',1200,120,1.8,.9);tone('sawtooth',85,48,1.4,.45);tone('sawtooth',128,70,1.2,.25);nz(.9,'bandpass',500,2500,2,.35,.3)}
// ================= TÊN TUỲ CHỈNH KHI GIƠ 3 NGÓN (font nét: A–Z, 0–9) =================
const GW={I:.3,J:.7,L:.85,1:.6},GLY={A:'0,1 .5,0 1,1;.22,.62 .78,.62',B:'0,0 0,1;0,0 .75,0 .95,.15 .95,.35 .75,.5 0,.5;.75,.5 1,.65 1,.85 .75,1 0,1',C:'1,.15 .75,0 .25,0 0,.2 0,.8 .25,1 .75,1 1,.85',
 D:'0,0 0,1;0,0 .6,0 1,.25 1,.75 .6,1 0,1',E:'1,0 0,0 0,1 1,1;0,.5 .7,.5',F:'1,0 0,0 0,1;0,.5 .7,.5',G:'1,.15 .75,0 .25,0 0,.2 0,.8 .25,1 .75,1 1,.8 1,.5 .55,.5',H:'0,0 0,1;1,0 1,1;0,.5 1,.5',I:'.5,0 .5,1',
 J:'.75,0 .75,.8 .5,1 .2,1 0,.8',K:'0,0 0,1;1,0 0,.55 1,1',L:'0,0 0,1 1,1',M:'0,1 0,0 .5,.6 1,0 1,1',N:'0,1 0,0 1,1 1,0',O:'.25,0 .75,0 1,.2 1,.8 .75,1 .25,1 0,.8 0,.2 .25,0',
 P:'0,1 0,0 .75,0 1,.15 1,.4 .75,.55 0,.55',Q:'.25,0 .75,0 1,.2 1,.8 .75,1 .25,1 0,.8 0,.2 .25,0;.6,.7 1,1.05',R:'0,1 0,0 .75,0 1,.15 1,.4 .75,.55 0,.55;.5,.55 1,1',
 S:'1,.15 .75,0 .25,0 0,.18 0,.4 .25,.5 .75,.5 1,.62 1,.85 .75,1 .25,1 0,.85',T:'0,0 1,0;.5,0 .5,1',U:'0,0 0,.8 .25,1 .75,1 1,.8 1,0',V:'0,0 .5,1 1,0',W:'0,0 .25,1 .5,.4 .75,1 1,0',X:'0,0 1,1;1,0 0,1',Y:'0,0 .5,.5 1,0;.5,.5 .5,1',Z:'0,0 1,0 0,1 1,1',
 0:'.25,0 .75,0 1,.2 1,.8 .75,1 .25,1 0,.8 0,.2 .25,0;.75,.2 .25,.8',1:'.3,.2 .55,0 .55,1',2:'0,.2 .25,0 .75,0 1,.2 1,.4 0,1 1,1',3:'0,.1 .25,0 .75,0 1,.2 1,.4 .7,.5 .35,.5;.7,.5 1,.6 1,.85 .75,1 .25,1 0,.9',
 4:'.75,1 .75,0 0,.65 1,.65',5:'1,0 .1,0 0,.45 .7,.4 1,.6 1,.85 .75,1 .25,1 0,.9',6:'.9,.1 .6,0 .3,0 0,.25 0,.8 .25,1 .75,1 1,.8 1,.6 .75,.45 .25,.45 0,.6',7:'0,0 1,0 .4,1',
 8:'.25,0 .75,0 1,.15 1,.35 .75,.5 .25,.5 0,.35 0,.15 .25,0;.25,.5 0,.65 0,.85 .25,1 .75,1 1,.85 1,.65 .75,.5',9:'1,.4 .75,.55 .25,.55 0,.4 0,.2 .25,0 .75,0 1,.2 1,.75 .7,1 .3,1 .1,.9'};
const nameIn=document.getElementById('nameIn'),cleanName=v=>(v||'').normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[đĐ]/g,'d').toUpperCase().replace(/[^A-Z0-9 ]/g,'').replace(/\s+/g,' ').trim().slice(0,10)||'VINH';
nameIn.addEventListener('input',()=>{NAME=cleanName(nameIn.value);document.getElementById('nameShow').textContent=NAME});
nameIn.addEventListener('keydown',e=>{if(e.key==='Enter')nameIn.blur()});
