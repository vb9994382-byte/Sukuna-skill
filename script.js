const c=document.getElementById('c'),x=c.getContext('2d'),v=document.getElementById('v'),hud=document.getElementById('hud');
let W,H,sc=1,vw=640,vh=480,AR=1.33,offX=0,offY=0,dw=1,dh=1;
const MOB=/Android|iPhone|iPad|iPod|Mobile/i.test(navigator.userAgent)||(navigator.maxTouchPoints>1&&innerWidth<900),MAXP=MOB?800:1800;
const rs=()=>{const d=Math.min(devicePixelRatio||1,MOB?1.5:1.25);W=c.width=Math.round(innerWidth*d);H=c.height=Math.round(innerHeight*d);sc=Math.min(2,Math.max(.6,Math.min(W,H)/650))};
rs();addEventListener('resize',rs);addEventListener('orientationchange',()=>setTimeout(rs,300));
const snap=document.createElement('canvas'),sx=snap.getContext('2d');
const cl=(a,b=0,d=1)=>Math.min(d,Math.max(b,a)),rn=(a,b)=>a+Math.random()*(b-a);
const pt=l=>[(MIRROR?W-(offX+l.x*dw):offX+l.x*dw),offY+l.y*dh],dd=(a,b)=>Math.hypot((a.x-b.x)*AR,a.y-b.y);
let CR=[],RN=[],blk=0,KJ=[],RL=[],TR=[],hs=0,inv=0,lastPop=0,domLanded=false,ASH=[],introT=0,BF=[],domOff=-1e9,MIRROR=true,camBusy=false,camMsg='',camMsgT=0,domBite=false,domEnd=false,MZ=[],bfWas=false,bfNext=0,bfStrike=null,NAME='VINH',lastBoom=-1e9,CT=[],aim=null,arrowCh=0,arrowCool=0,burning=[],lastBurn=[],fireRamp=0;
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
 const pc=[0,5,9,13,17].reduce((a2,i)=>[a2[0]+p[i][0]/5,a2[1]+p[i][1]/5,a2[2]+p[i][2]/5],[0,0,0]),qq=len(sub(p[4],pc))/len(sub(p[9],w));
 o.unshift(cl((qq-.5)/.4));return o}
let sm=[],st=[],hist=[],cand=-2;
function processHands(list){
 hands=list.slice().sort((a,b)=>a[0].x-b[0].x);
 hands.forEach((h,i)=>{const r=rawScores(h);
  if(!sm[i]){sm[i]=r.slice();st[i]=r.map(o=>o>.5)}
  else r.forEach((o,k)=>{sm[i][k]=sm[i][k]*.5+o*.5;st[i][k]=st[i][k]?sm[i][k]>(k?.4:.35):sm[i][k]>(k?.6:.55)});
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

function toggleDomain(t){domain=!domain;domT=t;RN=[];domLanded=false;TL.fill(false);roarNext=t+7000;birdNext=t+5000;SOUL=[];BUB=[];BIRD=[];if(domain)domA=1;
 if(domain){sfxDomain();drone(true);inv=2;RL.push({x:W/2,y:H*.6,t0:t})}else{sfxDomainOff();drone(false);domOff=t;domBite=false;domEnd=false;if(CUT_ANIM)for(let i=0;i<10;i++)setTimeout(()=>rndSlash(520,.6,2.2,true),250+i*70);shake=Math.max(shake,40);flash=.5;inv=1}
 if(domain){flash=1;blk=1;shake=55;R.push({x:W/2,y:H*.6,t0:t});shards(W/2,H*.6,MOB?10:20,800*sc);if(CUT_ANIM)for(let i=0;i<18;i++)setTimeout(()=>rndSlash(520,.5),i*80)}else{red=false}}
function boom(p,t){if(t-lastBoom<500)return;lastBoom=t;fireOn=0;flash=1;shake=70;setTimeout(()=>{blk=1},90);RL.push({x:p[0],y:p[1],t0:t});pop('爆',p[0],p[1],Math.min(W,H)*.3,1100);web(p[0],p[1],Math.min(W,H)*.3,t);inv=2;hs=t+130;sfxBoom();
 for(let i=0;i<(MOB?14:30)&&P.length<MAXP;i++)P.push({x:p[0]+rn(-40,40)*sc,y:p[1]+rn(-40,40)*sc,vx:rn(-160,160)*sc,vy:rn(-200,40)*sc,l:0,m:rn(1.2,2.2),s:rn(30,70)*sc,ty:'k'});
 R.push({x:p[0],y:p[1],t0:t});burst(p[0],p[1],MOB?150:260,900*sc,'e');burst(p[0],p[1],MOB?30:60,1300*sc,'s');shards(p[0],p[1],MOB?14:28,1000*sc);
 const n=MOB?8:14;for(let i=0;i<n;i++){const a=i/n*6.283+rn(-.2,.2),L=Math.max(W,H);S.push({a:[p[0],p[1]],b:[p[0]+Math.cos(a)*L,p[1]+Math.sin(a)*L],t0:t,life:700,w:rn(4,9),tear:i<(MOB?2:4),jit:Array.from({length:60},()=>rn(-1,1))})}}
function buildVinh(t){
 const chars=Array.from(NAME).map(c=>c===' '?{base:' ',m:{}}:parseCh(c)),adv=o=>o.base===' '?.45:(GW[o.base]||1),lu=cs=>cs.reduce((a,o)=>a+adv(o)*.7,0)+Math.max(0,cs.length-1)*.28;
 const m2=Math.ceil(chars.length/2),lines=chars.length>5?[chars.slice(0,m2),chars.slice(m2)]:[chars];
 const mu=Math.max(...lines.map(lu)),hh=Math.min(lines.length>1?H*.18:H*.36,W*.92/mu),gap=hh*.62,tot=lines.length*hh+(lines.length-1)*gap,segs=[];
 lines.forEach((cs,li)=>{let ox=(W-lu(cs)*hh)/2;const y0=H/2-tot/2+li*(hh+gap);
  cs.forEach(o=>{const wl=adv(o)*.7*hh,cx0=ox+wl/2,m=o.m,add=(pts,ax,ay)=>{for(let i=1;i<pts.length;i++)segs.push({a:[ax+pts[i-1][0]*hh,ay+pts[i-1][1]*hh],b:[ax+pts[i][0]*hh,ay+pts[i][1]*hh],f:false})};
   (GLY[o.base]||'').split(';').filter(Boolean).forEach(st=>{const pts=st.split(' ').map(p=>p.split(',').map(Number));
    for(let i=1;i<pts.length;i++)segs.push({a:[ox+pts[i-1][0]*wl,y0+pts[i-1][1]*hh],b:[ox+pts[i][0]*wl,y0+pts[i][1]*hh],f:false})});
   if(m.bar)segs.push({a:[ox-.1*hh,y0+.5*hh],b:[ox+.32*hh,y0+.5*hh],f:false});
   if(m.horn){const hx=ox+wl*.92;segs.push({a:[hx,y0+.1*hh],b:[hx+.16*hh,y0-.02*hh],f:false},{a:[hx+.16*hh,y0-.02*hh],b:[hx+.17*hh,y0+.2*hh],f:false})}
   if(m.circ)add(MK.circ,cx0,y0);if(m.breve)add(MK.breve,cx0,y0);
   if(m.tone){let dx=0,dy=0;if(m.circ||m.breve){if(m.tone==='acute'){dx=.17;dy=-.03}else if(m.tone==='grave'){dx=-.17;dy=-.03}else if(m.tone!=='dot')dy=-.1}add(MK[m.tone],cx0+dx*hh,y0+dy*hh)}
   ox+=wl+hh*.28})});
 const n=Math.max(1,segs.length),dl=Math.min(230,2200/n),du=Math.min(200,Math.max(70,dl*1.8));
 segs.forEach((s2,i)=>{s2.ts=t+i*dl;s2.du=du});
 vinh={t0:t,segs,end:t+n*dl+du,sw:Math.max(7,hh*.11)}}

function launchArrow(h,t){const a0=aim||{x:W/2,y:H*.6,ang:-1.2},sp=1300*sc*(domain?1.15:1);
 (domain?[-.3,0,.3]:[0]).forEach(o=>{const an=a0.ang+o;A.push({x:a0.x,y:a0.y,vx:Math.cos(an)*sp,vy:Math.sin(an)*sp,t0:t,bn:0,max:domain?18:7,lx:a0.x,ly:a0.y})});
 arrowCh=0;arrowCool=t+1200;MZ.push({x:a0.x,y:a0.y,ang:a0.ang,t0:t});hs=t+90;shake=Math.max(shake,24);flash=.4;R.push({x:a0.x,y:a0.y,t0:t});RL.push({x:a0.x,y:a0.y,t0:t});sfxArrow();pop('開',a0.x,a0.y,Math.min(W,H)*.2,800)}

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
   if(sp<=W*1.2){const w5=pt(h[5]);ang=Math.atan2(q[1]-w5[1],q[0]-w5[0])}
   sx.canvas.width=W;sx.canvas.height=H;sx.drawImage(c,0,0);
   split={t0:t,px:q[0],py:q[1],a:ang};flash=.5;shake=40;gS=t+1000;red=false;shards(q[0],q[1],(MOB?14:26)*(domain?2:1),900*sc);R.push({x:q[0],y:q[1],t0:t});RL.push({x:q[0],y:q[1],t0:t});pop('斬',q[0]+rn(-.15,.15)*W,q[1]-H*.14,Math.min(W,H)*.22);inv=2;hs=t+110;web(q[0],q[1],Math.min(W,H)*(domain?.35:.25),t);sfxSplit()}
 }else{prevQ=null;red=false}
 if(g===2&&slashOK()&&t-lastS>170){lastS=t;bigSlash(t,h)}
 if(g===4){const p=palm(h),m=pt(h[9]),w=pt(h[0]);aim={x:p[0],y:p[1],ang:Math.atan2(m[1]-w[1],m[0]-w[0])};if(t>arrowCool)arrowCh=Math.min(1,arrowCh+dt/1.2);if(arrowCh>=1&&t-gS>3500)launchArrow(null,t)}else arrowCh=Math.max(0,arrowCh-dt*2);
 if(g===0&&fireOn&&t-fireOn<2500)boomBig(firePos,t);
 hands.forEach(hh=>{if(fing(hh)===5){fireOn=t;firePos=palm(hh);
  burning.push(hh);[4,8,12,16,20,9].forEach(i=>{if(P.length>MAXP)return;const p=pt(hh[i]);if(Math.random()<.6)P.push({x:p[0]+rn(-6,6),y:p[1]+rn(-6,6),vx:rn(-160,160)*sc,vy:rn(-160,160)*sc,l:0,m:rn(.25,.6),s:rn(2.5,5)*sc,ty:'r'});if(Math.random()<.08)P.push({x:p[0],y:p[1],vx:rn(-120,120)*sc,vy:rn(-160,40)*sc,l:0,m:rn(.6,1.1),s:rn(5,10)*sc,ty:'d',r:rn(0,6.28),vr:rn(-9,9)})})}});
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

function teeth(cx,cy,rx,ry,top,n,len,t){
 const tips=[];
 x.save();x.shadowBlur=0;x.strokeStyle='#3a0610';x.lineWidth=16;x.lineCap='round';x.beginPath();x.ellipse(cx,cy,rx,ry,0,top?Math.PI*1.08:Math.PI*.08,top?Math.PI*1.92:Math.PI*.92);x.stroke();
 x.strokeStyle='rgba(255,60,90,.35)';x.lineWidth=3;x.stroke();x.restore();
 for(let pass=0;pass<2;pass++){
  const nn=pass?n:n+1,ln=pass?len:len*.55;
  for(let i=0;i<nn;i++){
   const f=(i+.5)/nn,th=top?Math.PI*(1.1+.8*f):Math.PI*(.1+.8*f),bx=cx+Math.cos(th)*rx,by=cy+Math.sin(th)*ry,vx=cx-bx,vy=cy-by,vl=Math.hypot(vx,vy)||1,ix=vx/vl,iy=vy/vl,
    j=fr(i*3.7+pass*9+(top?0:50)),can=(pass&&(i===2||i===nn-3))?1.3:1,chip=pass&&j>.86,
    L=ln*(1-1.0*Math.abs(f-.5))*(i%2?1:.74)*can*(chip?.55:1),tw=rx*Math.PI*.8/nn*(pass?.5:.4),px=-iy,py=ix,
    a=[bx-px*tw,by-py*tw],b=[bx+px*tw,by+py*tw],cv=(i%2?1:-1)*tw*(.3+.5*j),tip=[bx+ix*L+px*cv,by+iy*L+py*cv];
   const g2=x.createLinearGradient(bx,by,tip[0],tip[1]);
   if(pass){g2.addColorStop(0,'#8a4a4a');g2.addColorStop(.35,'#e8d8cf');g2.addColorStop(1,'#ffffff')}else{g2.addColorStop(0,'#5a2a2e');g2.addColorStop(1,'#b9a39c')}
   x.fillStyle=g2;x.beginPath();x.moveTo(a[0],a[1]);
   if(chip){x.lineTo(a[0]+ix*L,a[1]+iy*L);x.lineTo(b[0]+ix*L*.8,b[1]+iy*L*.8)}
   else{x.quadraticCurveTo(a[0]+ix*L*.62,a[1]+iy*L*.62,tip[0],tip[1]);x.quadraticCurveTo(b[0]+ix*L*.62,b[1]+iy*L*.62,b[0],b[1])}
   x.lineTo(b[0],b[1]);x.closePath();x.fill();x.stroke();
   if(!pass)continue;
   tips.push(tip);
   x.save();x.shadowBlur=0;x.strokeStyle='rgba(255,255,255,.5)';x.lineWidth=1;x.beginPath();x.moveTo(a[0]+ix*L*.12,a[1]+iy*L*.12);x.lineTo(tip[0]-ix*L*.1-px*cv*.2,tip[1]-iy*L*.1);x.stroke();
   if(fr(i*5.1+(top?1:7))>.45){x.strokeStyle='rgba(200,10,30,.75)';x.lineWidth=tw*.35;x.lineCap='round';const q=.3+.35*fr(i*2.3);x.beginPath();x.moveTo(bx,by);x.lineTo(bx+ix*L*q,by+iy*L*q);x.stroke()}
   x.restore();
   if(top&&fr(i*7.7)>.5){const ph=((t||0)/900+fr(i))%1;x.fillStyle=`rgba(210,15,35,${.9*(1-ph)})`;x.beginPath();x.arc(tip[0],tip[1]+ph*40,2.2*(1-ph*.4),0,6.283);x.fill()}}}
 return tips}
function saliva(tT,tB,t,mo){if(mo<.8)return;x.save();x.lineCap='round';
 for(let i=1;i<Math.min(tT.length,tB.length)-1;i+=2){const a=tT[i],b=tB[i];if(Math.abs(a[0]-b[0])>60)continue;const sag=18+8*Math.sin(t/400+i),sw=Math.sin(t/500+i)*4;
  x.strokeStyle=`rgba(230,240,255,${.22+.1*Math.sin(t/250+i)})`;x.lineWidth=1.6;x.beginPath();x.moveTo(a[0],a[1]);x.quadraticCurveTo((a[0]+b[0])/2+sw,(a[1]+b[1])/2+sag,b[0],b[1]);x.stroke();
  x.fillStyle='rgba(255,255,255,.55)';x.beginPath();x.arc((a[0]+b[0])/2+sw*.5,(a[1]+b[1])/2+sag*.45,1.6,0,6.283);x.fill()}
 x.restore()}
function gableMouth(t){
 x.save();x.fillStyle='#0c1214';x.beginPath();x.ellipse(0,-478,64,40,0,0,6.283);x.fill();x.stroke();
 x.save();x.beginPath();x.ellipse(0,-478,62,38,0,0,6.283);x.clip();
 const g=x.createRadialGradient(0,-478,4,0,-478,60);g.addColorStop(0,`rgba(255,40,70,${.7+.2*Math.sin(t/180)})`);g.addColorStop(1,'rgba(40,0,10,.9)');x.fillStyle=g;x.fillRect(-64,-520,128,80);
 const fang=(px,py,dy,L,w)=>{const gr=x.createLinearGradient(px,py,px,py+dy*L);gr.addColorStop(0,'#a86a6a');gr.addColorStop(.5,'#efe6e0');gr.addColorStop(1,'#fff');
  x.fillStyle=gr;x.beginPath();x.moveTo(px-w,py);x.quadraticCurveTo(px-w*.6,py+dy*L*.6,px+w*.2*dy,py+dy*L);x.quadraticCurveTo(px+w*.6,py+dy*L*.6,px+w,py);x.closePath();x.fill();x.stroke()};
 const yTop=px=>-478-Math.sqrt(Math.max(0,1-(px/62)**2))*37,yBot=px=>-478+Math.sqrt(Math.max(0,1-(px/62)**2))*37;
 for(let i=0;i<8;i++){const px=-52+i*15,L=(16+11*Math.abs(Math.sin(i*1.7)))*(i%2?1:.75);fang(px,yTop(px),1,L,6.5);
  if(i%3===0){x.save();x.strokeStyle='rgba(220,20,40,.8)';x.lineWidth=2;x.beginPath();x.moveTo(px,yTop(px));x.lineTo(px,yTop(px)+L*.6);x.stroke();x.restore()}}
 for(let i=0;i<7;i++){const px=-45+i*15,L=(14+10*Math.abs(Math.sin(i*2.3)))*(i%2?.8:1);fang(px,yBot(px),-1,L,6)}
 x.restore();x.restore()}
function ribsAt(px,d){x.save();x.lineCap='round';for(let i=0;i<6;i++){const x0=px+d*i*34;x.beginPath();x.moveTo(x0,0);x.quadraticCurveTo(x0+d*70,-(190-i*16),x0+d*10,-(260-i*28));
 x.strokeStyle='#2a0a0e';x.lineWidth=19-i*2;x.stroke();x.strokeStyle='rgba(215,150,150,.75)';x.lineWidth=13-i*2;x.stroke()}x.restore()}
const bez=(a,b,c,d,f)=>{const m=1-f;return[m*m*m*a[0]+3*m*m*f*b[0]+3*m*f*f*c[0]+f*f*f*d[0],m*m*m*a[1]+3*m*m*f*b[1]+3*m*f*f*c[1]+f*f*f*d[1]]};
let ROOF=null;
function roofPts(){if(ROOF)return ROOF;const L=[];
 for(let i=0;i<=10;i++)L.push(bez([-440,-452],[-410,-392],[-360,-388],[-310,-402],i/10));
 for(let i=1;i<=12;i++)L.push(bez([-310,-402],[-240,-422],[-210,-490],[-110,-520],i/12));
 const R=L.slice().reverse().map(p=>[-p[0],p[1]]);return ROOF=L.concat([[-55,-520],[0,-520],[55,-520]],R)}
function gate(cx,gy,gs,t,mo){
 x.save();x.translate(cx,gy);x.scale(gs,gs);const lw=n=>n/gs;x.lineJoin='round';
 let g=x.createRadialGradient(0,-300,40,0,-300,560);g.addColorStop(0,`rgba(255,40,70,${.4+.22*Math.pow(Math.max(0,Math.sin(t/420)),6)})`);g.addColorStop(1,'rgba(255,0,40,0)');x.fillStyle=g;x.fillRect(-620,-780,1240,860);
 x.strokeStyle='#000';x.lineWidth=lw(3);
 [-230,150].forEach(px=>{const pg=x.createLinearGradient(px,0,px+80,0);pg.addColorStop(0,'#1a0606');pg.addColorStop(.45,'#6a1c14');pg.addColorStop(1,'#1a0606');x.fillStyle=pg;x.fillRect(px,-326,80,326);x.strokeRect(px,-326,80,326);x.fillStyle='rgba(255,70,50,.25)';x.fillRect(px+12,-326,6,326)});
 const bg2=x.createLinearGradient(0,-380,0,-322);bg2.addColorStop(0,'#5a1a12');bg2.addColorStop(1,'#2a0907');x.fillStyle=bg2;x.fillRect(-330,-380,660,58);x.strokeRect(-330,-380,660,58);
 [-1,1].forEach(d=>{x.fillStyle='#3a0e0b';x.beginPath();x.arc(d*345,-352,22,0,6.283);x.fill();x.stroke()});
 const gb=Math.floor(t/120);for(let i=0;i<18;i++){const h=(i*97+gb*13)%100;if(h<30){x.fillStyle=h%2?'rgba(120,255,235,.35)':'rgba(255,60,80,.45)';x.fillRect(-330+((i*53+gb*7)%620),-380+((i*29)%50),8+(h%5)*8,5+(h%3)*4)}}
 // ===== MỒM QUỶ há rộng trong vòm cổng =====
 const op=new Path2D();op.moveTo(-150,0);op.lineTo(-150,-210);op.bezierCurveTo(-150,-280,-80,-318,0,-318);op.bezierCurveTo(80,-318,150,-280,150,-210);op.lineTo(150,0);op.closePath();
 x.fillStyle='#0b0204';x.fill(op);x.stroke(op);x.save();x.clip(op);
 const cy0=-165,mrx=150,mry=150*(.1+.9*mo)*(1+.1*roarAmp),jv=(mo<1?Math.sin(t/45)*3:Math.sin(t/60)*1.6)+Math.sin(t/25)*3*roarAmp;
 let mg=x.createRadialGradient(0,cy0,10,0,cy0,160);mg.addColorStop(0,'#b5102a');mg.addColorStop(.6,'#5a0614');mg.addColorStop(1,'#16030a');x.fillStyle=mg;x.fillRect(-160,-330,320,340);
 const tg=x.createRadialGradient(-30,-125,10,0,-95,125);tg.addColorStop(0,'#ff6a7c');tg.addColorStop(.5,'#c01a34');tg.addColorStop(1,'#5a0818');
 x.fillStyle=tg;x.beginPath();x.ellipse(0,-95+jv,118*(1+.015*Math.sin(t/300)),80*(.2+.8*mo),Math.sin(t/900)*.05,0,6.283);x.fill();
 x.strokeStyle='rgba(70,0,14,.55)';x.lineWidth=lw(3);x.beginPath();x.moveTo(0,-95-60*mo+jv);x.lineTo(0,-95+45*mo+jv);x.stroke();
 x.fillStyle='rgba(255,170,180,.35)';x.beginPath();x.ellipse(-35,-125+jv,40,16*mo+2,-.3,0,6.283);x.fill();
 x.strokeStyle='#2a0508';x.lineWidth=lw(2.5);x.shadowColor='rgba(140,255,240,.55)';x.shadowBlur=MOB?4:10;
 const tT=teeth(0,cy0,mrx,mry,true,11,128*mo+8,t),tB=teeth(0,cy0+jv,mrx,mry,false,11,116*mo+8,t);saliva(tT,tB,t,mo);x.shadowBlur=0;
 x.globalCompositeOperation='lighter';mg=x.createRadialGradient(0,cy0,0,0,cy0,160);mg.addColorStop(0,`rgba(255,80,90,${.2+.1*Math.sin(t/200)})`);mg.addColorStop(1,'rgba(255,0,40,0)');x.fillStyle=mg;x.fillRect(-160,-330,320,340);x.restore();
 // ===== MÁI ĐỀN: ngói xanh đen có viền đỏ, mép lượn sóng, gai đen, viền vàng cam =====
 const pts=roofPts(),rp=new Path2D();pts.forEach((p,i)=>i?rp.lineTo(p[0],p[1]):rp.moveTo(p[0],p[1]));
 rp.quadraticCurveTo(410,-400,360,-378);rp.lineTo(-360,-378);rp.quadraticCurveTo(-410,-400,-440,-452);rp.closePath();
 const rg=x.createLinearGradient(0,-520,0,-378);rg.addColorStop(0,'#1f4f4a');rg.addColorStop(1,'#0a1c1e');x.fillStyle=rg;x.fill(rp);
 for(let i=0;i<pts.length;i+=2){x.beginPath();x.arc(pts[i][0],pts[i][1],10,0,6.283);x.fill()}
 x.save();x.clip(rp);x.strokeStyle='rgba(255,90,90,.18)';x.lineWidth=lw(1.5);[30,60,90].forEach(o=>{x.beginPath();pts.forEach((p,i)=>i?x.lineTo(p[0],p[1]+o):x.moveTo(p[0],p[1]+o));x.stroke()});
 x.globalCompositeOperation='lighter';x.fillStyle='rgba(255,30,60,.14)';x.fillRect(-460,-540,920,170);x.restore();
 x.save();x.shadowColor='rgba(255,40,40,.8)';x.shadowBlur=MOB?6:14;x.strokeStyle='#d2391f';x.lineWidth=lw(3);for(let i=0;i<pts.length;i+=2){x.beginPath();x.arc(pts[i][0],pts[i][1],10,Math.PI,2*Math.PI);x.stroke()}x.stroke(rp);x.restore();
 x.strokeStyle='#e8962a';x.lineWidth=lw(5);x.beginPath();x.moveTo(-360,-378);x.lineTo(360,-378);x.stroke();x.fillStyle='#c9751e';for(let i=0;i<32;i++)x.fillRect(-352+i*22,-376,12,9);
 x.fillStyle='#080205';x.strokeStyle='rgba(255,60,60,.8)';x.lineWidth=lw(1.5);
 for(let i=2;i<pts.length-2;i+=3){const a=pts[i-1],b=pts[i+1],tx=b[0]-a[0],ty=b[1]-a[1],tl=Math.hypot(tx,ty)||1,nx=ty/tl,ny=-tx/tl,p=pts[i];
  x.beginPath();x.moveTo(p[0]-tx/tl*8,p[1]-ty/tl*8);x.lineTo(p[0]+nx*28,p[1]+ny*28);x.lineTo(p[0]+tx/tl*8,p[1]+ty/tl*8);x.closePath();x.fill();x.stroke()}
 [-1,1].forEach(d=>{for(let j=0;j<3;j++){x.beginPath();x.moveTo(d*(436-j*22),-448+j*16);x.lineTo(d*(505-j*24),-548+j*40);x.lineTo(d*(452-j*22),-430+j*16);x.closePath();x.fill();x.stroke()}});
 gableMouth(t);
 x.save();x.lineCap='round';x.shadowColor='#f36';x.shadowBlur=MOB?8:20;x.strokeStyle='#ff5a78';x.lineWidth=lw(16);x.beginPath();x.arc(0,-560,52,.05*Math.PI,.95*Math.PI);x.stroke();
 x.lineWidth=lw(9);x.beginPath();x.arc(0,-556,28,.1*Math.PI,.9*Math.PI);x.stroke();x.lineWidth=lw(8);x.beginPath();x.moveTo(0,-545);x.lineTo(0,-610);x.stroke();x.fillStyle='#ff5a78';x.beginPath();x.arc(0,-618,9,0,6.283);x.fill();x.restore();
 // ===== xương sườn tiền cảnh =====
 ribsAt(-250,-1);ribsAt(250,1);skullPile(-1,t);skullPile(1,t);
 x.restore()}
function skull(px,py,r,rot,t,gl){
 x.save();x.translate(px,py);x.rotate(rot);
 const bg=x.createRadialGradient(-r*.3,-r*.4,r*.1,0,0,r*1.2);bg.addColorStop(0,'#f2e8d8');bg.addColorStop(.6,'#cbbca8');bg.addColorStop(1,'#6a5d52');
 x.fillStyle=bg;x.strokeStyle='#1a0709';x.lineWidth=Math.max(1,r*.07);x.lineJoin='round';
 x.shadowColor='rgba(255,40,70,.55)';x.shadowBlur=MOB?3:8;
 x.beginPath();x.ellipse(0,-r*.1,r,r*.92,0,0,6.283);x.fill();x.stroke();
 x.beginPath();x.moveTo(-r*.62,r*.5);x.quadraticCurveTo(-r*.7,r*1.02,-r*.28,r*1.12);x.lineTo(r*.28,r*1.12);x.quadraticCurveTo(r*.7,r*1.02,r*.62,r*.5);x.closePath();x.fill();x.stroke();x.shadowBlur=0;
 x.fillStyle='#0a0204';[-1,1].forEach(d=>{x.beginPath();x.ellipse(d*r*.38,-r*.05,r*.26,r*.3,d*.15,0,6.283);x.fill()});
 if(gl){x.save();x.globalCompositeOperation='lighter';x.shadowColor='#f03';x.shadowBlur=MOB?4:10;x.fillStyle=`rgba(255,40,70,${.55+.35*Math.sin(t/260+px)})`;[-1,1].forEach(d=>{x.beginPath();x.arc(d*r*.38,-r*.03,r*.1,0,6.283);x.fill()});x.restore()}
 x.fillStyle='#0a0204';x.beginPath();x.moveTo(0,r*.18);x.lineTo(-r*.1,r*.45);x.lineTo(r*.1,r*.45);x.closePath();x.fill();
 x.strokeStyle='#2a1015';x.lineWidth=Math.max(1,r*.05);for(let i=-2;i<=2;i++){x.beginPath();x.moveTo(i*r*.16,r*.72);x.lineTo(i*r*.16,r*1.08);x.stroke()}
 x.beginPath();x.moveTo(-r*.34,r*.72);x.lineTo(r*.34,r*.72);x.stroke();
 x.strokeStyle='rgba(40,20,15,.45)';x.beginPath();x.moveTo(r*.25,-r*.95);x.lineTo(r*.1,-r*.55);x.lineTo(r*.22,-r*.3);x.stroke();
 x.restore()}
function skullPile(d,t){
 [[1,69,-116],[2,46,-84],[3,23,-52],[4,0,-20]].forEach(([n,ox,yy],ri)=>{for(let k=0;k<n;k++){const i=ri*5+k;skull(d*(250+ox+k*46),yy,24,((i*7)%5-2)*.12,t,i%3===0)}})}
function seaSkulls(t,hz,br){
 const n=MOB?5:9;
 for(let i=0;i<n;i++){const dep=.15+.75*fr(i*3.3+1),px=W*(.06+.88*fr(i*7.7+2)),py=hz+(H-hz)*dep,r=(9+34*dep)*sc,bob=Math.sin(t/700+i*1.7)*2*sc;
  if(Math.abs(px-W/2)<W*.12&&dep<.4)continue;
  x.save();x.beginPath();x.rect(0,0,W,py+r*.3+bob);x.clip();x.globalAlpha*=.92*br;skull(px,py+bob,r,(fr(i)-.5)*.5,t,true);x.restore();
  x.save();x.globalCompositeOperation='lighter';x.strokeStyle=`rgba(255,60,90,${.35*br})`;x.lineWidth=1.5*sc;const ph=((t/1500)+i*.31)%1;
  x.beginPath();x.ellipse(px,py+r*.3+bob,r*(1+.8*ph),r*.28*(1+.8*ph),0,0,6.283);x.stroke();x.restore()}}
function city(t,hz,br){
 for(let ly=0;ly<2;ly++){const nb=ly?9:13,far=ly===0;
  for(let i=0;i<nb;i++){const bw=W/nb*(1.05+((i*5+ly*3)%3)*.25),bx=i*W/nb-bw*.05+(far?W*.02:0),bh=H*((far?.18:.24)+((i*37+ly*11)%7)*(far?.03:.05))*(1+(i===0||i===nb-1?.35:0));
   x.fillStyle=far?'rgba(22,6,34,.85)':'rgba(16,4,22,.94)';x.fillRect(bx,hz-bh,bw,bh);
   x.strokeStyle=`rgba(255,50,90,${(far?.25:.55)*br})`;x.lineWidth=(far?1:1.6)*sc;x.strokeRect(bx,hz-bh,bw,bh);
   if(!far){if(i%3===0){x.fillStyle=`rgba(255,40,80,${.5*br})`;x.fillRect(bx+bw*.08,hz-bh*.9,3*sc,bh*.6)}
    if((i+Math.floor(t/500))%4===0){x.fillStyle=`rgba(255,60,60,${.9*br})`;x.beginPath();x.arc(bx+bw*.5,hz-bh-4*sc,3*sc,0,6.283);x.fill()}}
   const cols=Math.max(2,Math.floor(bw/(14*sc))),rows=Math.floor(bh/(18*sc));
   for(let r=0;r<rows;r++)for(let c2=0;c2<cols;c2++){if(((i*13+r*7+c2*3+ly*5)%5)>0)continue;if(fr(r*3.1+c2*7.7+i*1.3+ly)>br)continue;const fl=((r+c2+i)%7===0)?(.5+.5*Math.sin(t/140+r)):1;
    x.fillStyle=`rgba(255,${far?70:90},130,${(far?.3:.6)*fl*br})`;x.fillRect(bx+(c2+.3)*bw/cols,hz-bh+(r+.3)*bh/rows,bw/cols*.4,bh/rows*.4)}}}
 const sa=cl((br-.4)/.6);
 if(sa>0){const gj=Math.sin(t/90)>.88?rn(-8,8):0,fs=Math.max(11,H*.022);
  x.save();x.globalAlpha=sa*(Math.sin(t/37)>.93?.4:1);x.font='700 '+fs+'px "Courier New",monospace';x.textAlign='left';x.textBaseline='middle';
  const sign=(sx,sy,w,h,txt,col)=>{x.fillStyle='rgba(30,0,10,.9)';x.fillRect(sx,sy,w,h);x.strokeStyle='#ff2a4a';x.lineWidth=2*sc;x.strokeRect(sx,sy,w,h);
   if(gj){x.fillStyle='rgba(120,255,240,.55)';x.fillText(txt,sx+fs*.4-3*sc,sy+h/2);x.fillStyle='rgba(255,40,80,.55)';x.fillText(txt,sx+fs*.4+3*sc,sy+h/2)}
   x.fillStyle=col;x.fillText(txt,sx+fs*.4,sy+h/2)};
  [0,1,2].forEach(k=>sign(W*.015+gj*(k%2?1:-1),hz-H*.4+k*fs*1.9,W*.2,fs*1.5,'ERROR','#ff3355'));
  sign(W*.8+gj,hz-H*.36,W*.17,fs*1.6,'404','#fff');
  const wx=W*.03,wy=hz-H*.22,ws=fs*1.8;x.strokeStyle='#ff3355';x.lineWidth=3*sc;x.beginPath();x.moveTo(wx+ws/2,wy);x.lineTo(wx+ws,wy+ws*.9);x.lineTo(wx,wy+ws*.9);x.closePath();x.stroke();x.fillStyle='#ff3355';x.fillText('!',wx+ws*.42,wy+ws*.62);
  if(Math.sin(t/130)>.7){x.fillStyle='rgba(120,255,240,.12)';x.fillRect(0,hz-H*rn(.1,.4),W,rn(2,6)*sc)}
  x.restore();x.textBaseline='alphabetic'}}
function domainScene(t,ti,al){
 const by=H*.7,gs=Math.min(W/920,(by-H*.05)/660),cx=W/2,hz=by,pg=cl((ti-1300)/1700),rise=(1-easeB(pg))*H*.7+(domain?0:ease((t-domOff)/1500)*H*.5),mo=domain?ease((ti-3000)/900):1-ease((t-domOff)/300),br=domain?ease((ti-1200)/1800):1-ease((t-domOff-100)/1000);
 x.save();x.globalAlpha=al;
 let g=x.createLinearGradient(0,0,0,hz);g.addColorStop(0,'rgba(4,6,22,.9)');g.addColorStop(.45,'rgba(38,6,40,.74)');g.addColorStop(.8,'rgba(120,10,44,.7)');g.addColorStop(1,'rgba(230,30,60,.7)');x.fillStyle=g;x.fillRect(0,0,W,hz);
 x.save();x.globalCompositeOperation='lighter';
 for(let i=0;i<5;i++){const cy=hz*(.18+.14*i),cxp=((t/(90+i*40)+i*W*.37)%(W*1.4))-W*.2,cg=x.createRadialGradient(cxp,cy,0,cxp,cy,W*.35);cg.addColorStop(0,`rgba(255,30,70,${.07*br})`);cg.addColorStop(1,'rgba(255,30,70,0)');
  x.fillStyle=cg;x.save();x.translate(cxp,cy);x.scale(1,.18);x.translate(-cxp,-cy);x.beginPath();x.arc(cxp,cy,W*.35,0,6.283);x.fill();x.restore()}x.restore();
 skyBolt(t,hz,br);
 const mr=Math.min(W,H)*.04,my=H*.07;x.save();x.globalAlpha=al*br;g=x.createRadialGradient(cx,my,mr*.5,cx,my,mr*4);g.addColorStop(0,'rgba(255,200,215,.35)');g.addColorStop(1,'rgba(255,60,100,0)');x.fillStyle=g;x.beginPath();x.arc(cx,my,mr*4,0,6.283);x.fill();
 x.fillStyle='#f4d2d6';x.shadowColor='#f36';x.shadowBlur=MOB?8:18;x.beginPath();x.arc(cx,my,mr,0,6.283);x.fill();x.shadowBlur=0;x.fillStyle='rgb(8,6,22)';x.beginPath();x.arc(cx+mr*.45,my-mr*.1,mr*.9,0,6.283);x.fill();x.restore();
 city(t,hz,br);
 x.save();x.globalCompositeOperation='lighter';g=x.createLinearGradient(0,hz-H*.12,0,hz+H*.05);g.addColorStop(0,'rgba(255,30,70,0)');g.addColorStop(.7,`rgba(255,40,70,${.22*br})`);g.addColorStop(1,'rgba(255,40,70,0)');x.fillStyle=g;x.fillRect(0,hz-H*.12,W,H*.17);x.restore();
 g=x.createLinearGradient(0,hz,0,H);g.addColorStop(0,'rgba(190,10,40,.78)');g.addColorStop(.5,'rgba(70,0,20,.9)');g.addColorStop(1,'rgba(18,0,8,.94)');x.fillStyle=g;x.fillRect(0,hz,W,H-hz);
 x.save();x.beginPath();x.rect(0,hz,W,H-hz);x.clip();
 for(let i=0;i<14;i++){const rx=((i*83)%100)/100*W,rw=W*.05,rh=(H-hz)*(.3+((i*37)%6)*.08),rg=x.createLinearGradient(0,hz,0,hz+rh);rg.addColorStop(0,`rgba(255,60,100,${.28*br})`);rg.addColorStop(1,'rgba(255,60,100,0)');x.fillStyle=rg;x.fillRect(rx+Math.sin(t/500+i)*6*sc,hz,rw,rh)}
 x.restore();
 x.save();x.globalCompositeOperation='lighter';g=x.createLinearGradient(0,hz,0,H);g.addColorStop(0,'rgba(255,255,255,.3)');g.addColorStop(1,'rgba(255,20,60,0)');
 x.fillStyle=g;x.beginPath();x.moveTo(cx-60*gs,hz);x.lineTo(cx+60*gs,hz);x.lineTo(cx+260*gs,H);x.lineTo(cx-260*gs,H);x.closePath();x.fill();
 x.lineWidth=1.5*sc;for(let j=0;j<(MOB?6:10);j++){const y0=hz+(j*j*.9+6)*sc*1.6;x.strokeStyle=`rgba(255,50,80,${.12+.025*j})`;x.beginPath();
  for(let px=0;px<=W;px+=14){const yy=y0+Math.sin(px*.012+t/600*(1+j*.15)+j)*(3+j*.8)*sc;px?x.lineTo(px,yy):x.moveTo(px,yy)}x.stroke()}
 for(let k=0;k<3;k++){const ph=((t/1800)+k/3)%1;x.strokeStyle=`rgba(255,70,90,${.3*(1-ph)*br})`;x.lineWidth=2*sc;x.beginPath();x.ellipse(cx,hz+10*sc,W*(.1+.45*ph),(H-hz)*(.04+.2*ph),0,0,6.283);x.stroke()}
 x.restore();
 seaSkulls(t,hz,br);
 g=x.createRadialGradient(cx,H*.5,Math.min(W,H)*.35,cx,H*.5,Math.max(W,H)*.8);g.addColorStop(0,'rgba(0,0,0,0)');g.addColorStop(1,'rgba(10,0,10,.55)');x.fillStyle=g;x.fillRect(0,0,W,H);
 x.save();x.globalAlpha=al*.93;x.translate(0,rise);gate(cx,by,gs,t,mo);x.restore();
 if(ti>3000&&ti<6800){x.save();x.globalCompositeOperation='lighter';x.lineWidth=3*sc;
  for(let k=0;k<4;k++){const q=ti-3000-k*260;if(q<0)continue;const ph=(q%1000)/1000;x.strokeStyle=`rgba(255,50,70,${.4*(1-ph)*cl((6800-ti)/800)})`;x.beginPath();x.arc(cx,by-165*gs,gs*(160+520*ph),0,6.283);x.stroke()}x.restore()}
 x.save();x.globalCompositeOperation='lighter';{const fg=x.createLinearGradient(0,by-120*gs,0,by+40*gs);fg.addColorStop(0,'rgba(255,30,60,0)');fg.addColorStop(1,'rgba(255,30,60,.22)');x.fillStyle=fg;x.fillRect(0,by-120*gs,W,160*gs)}x.restore();
 if(pg<1&&P.length<MAXP&&Math.random()<.8)P.push({x:cx+rn(-300,300)*gs,y:by+rise,vx:rn(-80,80),vy:-rn(40,160)*sc,l:0,m:rn(.8,1.6),s:rn(20,45)*sc,ty:'k'});
 x.restore()}
function domainFX(t,dt){
 const on=domain,ti=on?t-domT:9999,rev=on?ease((ti-1100)/1900):cl(1-(t-domOff)/1500),al=on?1:cl(rev*2),pre=on?cl(ti/250):domA;
 x.save();x.globalCompositeOperation='saturation';x.globalAlpha=.65*pre;x.fillStyle='#808080';x.fillRect(0,0,W,H);x.restore();
 if(on){const dm=.5*cl(ti/250)*(1-rev);if(dm>.01){x.fillStyle=`rgba(0,0,0,${dm})`;x.fillRect(0,0,W,H)}
  {const hb=.6+.4*(.5+.5*Math.sin(ti/90)),vg2=x.createRadialGradient(W/2,H/2,Math.min(W,H)*.3,W/2,H/2,Math.max(W,H)*.75);vg2.addColorStop(0,'rgba(120,0,20,0)');vg2.addColorStop(1,`rgba(150,0,25,${.45*cl(ti/250)*(1-rev)*hb})`);x.fillStyle=vg2;x.fillRect(0,0,W,H)}
  if(ti<1100&&P.length<MAXP)for(let i=0;i<2;i++){const an=rn(0,6.283),rr=Math.max(W,H)*.6;P.push({x:W/2+Math.cos(an)*rr,y:H*.62+Math.sin(an)*rr,vx:-Math.cos(an)*rr*3.4,vy:-Math.sin(an)*rr*3.4,l:0,m:.45,s:rn(3,6)*sc,ty:'r'})}
  if(!domLanded&&ti>3000){domLanded=true;sfxRoar();web(W/2,H*.72,Math.min(W,H)*.35,t);shake=Math.max(shake,45);flash=.45;R.push({x:W/2,y:H*.88,t0:t});shards(W/2,H*.88,MOB?10:20,700*sc)}}
 const ox=W/2,oy=H*.62,R0=rev*Math.hypot(W,H)*.8;
 if(rev>0){x.save();if(rev<1){x.beginPath();x.arc(ox,oy,R0,0,6.283);x.clip()}domainScene(t,ti,al);x.restore();
  if(rev<1){x.save();x.globalCompositeOperation='lighter';x.shadowColor='#f03';x.shadowBlur=MOB?16:40;
   x.strokeStyle='rgba(255,20,60,.6)';x.lineWidth=28*sc;x.beginPath();x.arc(ox,oy,Math.max(1,R0-12*sc),0,6.283);x.stroke();
   x.strokeStyle='rgba(120,255,240,.5)';x.lineWidth=3*sc;x.beginPath();x.arc(ox,oy,R0+4*sc,0,6.283);x.stroke();x.strokeStyle='rgba(255,60,80,.6)';x.beginPath();x.arc(ox,oy,Math.max(1,R0-5*sc),0,6.283);x.stroke();
   x.strokeStyle='#fff';x.lineWidth=5*sc;x.beginPath();x.arc(ox,oy,R0,0,6.283);x.stroke();x.restore();
   for(let i=0;i<(MOB?2:5)&&P.length<MAXP;i++){const an=rn(0,6.283);P.push({x:ox+Math.cos(an)*R0,y:oy+Math.sin(an)*R0,vx:Math.cos(an)*rn(100,500)*sc,vy:Math.sin(an)*rn(100,500)*sc,l:0,m:rn(.3,.7),s:rn(3,6)*sc,ty:'r'})}}
  if(rev>.4){if(!ASH.length)for(let i=0;i<(MOB?30:60);i++)ASH.push({x:rn(0,W),y:rn(0,H),v:rn(20,70),r:rn(1,2.6)});
   x.save();x.fillStyle='rgba(255,255,255,.55)';ASH.forEach(a=>{a.y+=a.v*dt*sc;a.x-=a.v*.3*dt*sc;if(a.y>H){a.y=-5;a.x=rn(0,W)}if(a.x<0)a.x=W;x.globalAlpha=al*.6;x.beginPath();x.arc(a.x,a.y,a.r*sc,0,6.283);x.fill()});x.restore();
   x.save();x.globalAlpha=al*rev;x.strokeStyle=`rgba(255,20,60,${.45+.3*Math.sin(t/260)})`;x.lineWidth=5*sc;x.shadowColor='#f03';x.shadowBlur=MOB?10:24;x.strokeRect(0,0,W,H);x.restore()}}
 if(on&&ti<4800){const k=cl(ti/250)*cl((4800-ti)/500),bh=H*.12*k;
  x.fillStyle='#000';x.fillRect(0,0,W,bh);x.fillRect(0,H-bh,W,bh);
  if(ti>120&&ti<520)slashLine([W*.08,H*.3],[W*.08+W*.84*cl((ti-120)/200),H*.3],1-(ti-120)/400,10*sc);
  if(ti>250){const p=ti-250,z=1+2.2*Math.exp(-p/70),fs=Math.min(W*.17,150*Math.max(1,sc*.8));
   x.save();x.textAlign='center';x.globalAlpha=cl(p/60)*cl((4800-ti)/600);x.translate(W/2,H*.3);
   x.save();x.scale(1,.45);const ig=x.createRadialGradient(0,0,0,0,0,fs*2.4);ig.addColorStop(0,'rgba(0,0,0,.9)');ig.addColorStop(1,'rgba(0,0,0,0)');x.fillStyle=ig;x.beginPath();x.arc(0,0,fs*2.4,0,6.283);x.fill();x.restore();
   x.font='900 '+fs+'px "Noto Serif JP",serif';x.lineJoin='round';x.lineWidth=fs*.08;
   [...'領域展開'].forEach((ch,i)=>{const pi=p-i*90;if(pi<0)return;const zi=1+2.2*Math.exp(-pi/70),gx=(i-1.5)*fs*1.04;
    if(!TL[i]){TL[i]=true;shake=Math.max(shake,8);sfxSlash(.7);if(i===3)R.push({x:W/2,y:H*.3,t0:t,z:.6});
     for(let k=0;k<10&&P.length<MAXP;k++){const an=rn(0,6.283),sp2=rn(150,500)*sc;P.push({x:W/2+gx,y:H*.3,vx:Math.cos(an)*sp2,vy:Math.sin(an)*sp2,l:0,m:rn(.3,.7),s:rn(3,6)*sc,ty:'r'})}}
    x.save();x.translate(gx,0);
    if(pi<300){x.save();const k2=cl(pi/300);x.fillStyle=`rgba(176,0,28,${.8*(1-k2)})`;
     for(let k=0;k<12;k++){const an=fr(i*7+k)*6.283,d=(fs*.35+fs*.9*fr(k*3+i))*cl(pi/200);x.beginPath();x.arc(Math.cos(an)*d,Math.sin(an)*d,(2+5*fr(k+i*2))*sc,0,6.283);x.fill()}
     x.strokeStyle=`rgba(255,60,80,${.7*(1-k2)})`;x.lineWidth=3*sc;x.beginPath();x.arc(0,0,fs*.6*k2+fs*.3,0,6.283);x.stroke();x.restore()}
    x.scale(zi,zi);x.globalAlpha*=cl(pi/60);
    if(Math.sin(ti/53+i)>.82){x.save();x.globalCompositeOperation='lighter';x.fillStyle='rgba(120,255,240,.45)';x.fillText(ch,-5*sc,0);x.fillStyle='rgba(255,40,70,.5)';x.fillText(ch,5*sc,0);x.restore()}
    x.strokeStyle='#000';x.strokeText(ch,0,0);x.shadowColor='#f03';x.shadowBlur=MOB?16:36;
    const b=cl((ti-1000)/900),lg=x.createLinearGradient(-2.2*fs-gx,0,2.2*fs-gx,0);lg.addColorStop(0,'#fff');lg.addColorStop(cl(b-.08),'#fff');lg.addColorStop(b,'#ff3355');lg.addColorStop(cl(b+.08),'#fff');lg.addColorStop(1,'#fff');
    x.fillStyle=b>0&&b<1?lg:'#fff';x.fillText(ch,0,0);x.restore()});
   if(ti>4200&&P.length<MAXP&&Math.random()<.7)P.push({x:W/2+rn(-2,2)*fs,y:H*.3+rn(-.4,.4)*fs,vx:rn(-80,80),vy:-rn(40,140)*sc,l:0,m:rn(.5,1),s:rn(2,4)*sc,ty:'r'});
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
   const o=(t1<260?easeB(t1/260):1)*(1-Math.pow(cl((t1-900)/900),2.2)),off=o*(60*sc+W*.05)*(domain?1.5:1),rot=o*(domain?.05:.03);if(!split.slam&&t1>1780){split.slam=true;slamFx(px,py,dx,dy,t)}
   x.fillStyle='#000';x.fillRect(0,0,W,H);
   [1,-1].forEach(sg2=>{const nx=-dy*sg2,ny=dx*sg2;x.save();x.beginPath();
    x.moveTo(px-dx*L,py-dy*L);x.lineTo(px+dx*L,py+dy*L);x.lineTo(px+dx*L+nx*L,py+dy*L+ny*L);x.lineTo(px-dx*L+nx*L,py-dy*L+ny*L);x.closePath();x.clip();
    x.translate(nx*off,ny*off);x.translate(px,py);x.rotate(sg2*rot);x.scale(1+.04*o,1+.04*o);x.translate(-px,-py);x.drawImage(snap,0,0);x.restore()});
   x.save();x.globalCompositeOperation='multiply';x.fillStyle='rgb(255,115,130)';x.fillRect(0,0,W,H);x.restore();
   // chiều sâu: bóng tối sát mép + khe nhiều lớp (tối ở miệng khe, đỏ rực ở đáy)
   x.save();x.lineCap='butt';
   [1,-1].forEach(sg2=>{for(let k=0;k<6;k++){const d=(off+k*7*sc)*sg2;x.strokeStyle=`rgba(0,0,0,${.32*(1-k/6)*o})`;x.lineWidth=8*sc;x.beginPath();x.moveTo(px-dx*L-dy*d,py-dy*L+dx*d);x.lineTo(px+dx*L-dy*d,py+dy*L+dx*d);x.stroke()}});
   [[1,'rgba(8,0,2,.95)','source-over'],[.78,'rgba(70,0,12,.85)','source-over'],[.55,'rgba(190,10,40,.75)','lighter'],[.32,'rgba(255,60,80,.8)','lighter'],[.12,'rgba(255,235,235,.95)','lighter']].forEach(([k,col,comp])=>{
    x.globalCompositeOperation=comp;x.strokeStyle=col;x.lineWidth=Math.max(1,off*2*k);x.beginPath();x.moveTo(px-dx*L,py-dy*L);x.lineTo(px+dx*L,py+dy*L);x.stroke()});
   x.restore();
   x.save();x.globalCompositeOperation='lighter';
   [1,-1].forEach(sg2=>{const nx=-dy*sg2*off,ny=dx*sg2*off;x.strokeStyle=`rgba(255,255,255,${.9*cl(o*2)})`;x.lineWidth=2*sc;x.shadowColor='#f03';x.shadowBlur=MOB?8:16;
    x.beginPath();x.moveTo(px-dx*L+nx,py-dy*L+ny);x.lineTo(px+dx*L+nx,py+dy*L+ny);x.stroke()});
   x.restore();
   if(t1<260){const e=cl(t1/120),tl=Math.max(0,e-.4),a0=[px-dx*L/2,py-dy*L/2];
    slashLine([a0[0]+dx*L*tl,a0[1]+dy*L*tl],[a0[0]+dx*L*e,a0[1]+dy*L*e],1-t1/260,18*sc*(domain?1.6:1))}
   rayBurst(px,py,dx,dy,t1);if(t1<800&&P.length<MAXP)for(let i=0;i<(MOB?1:3);i++){const u=rn(-.5,.5)*Math.hypot(W,H),sd=Math.random()<.5?1:-1;
    P.push({x:px+dx*u,y:py+dy*u,vx:-dy*sd*rn(120,520)*sc,vy:dx*sd*rn(120,520)*sc,l:0,m:rn(.3,.8),s:rn(3,6)*sc,ty:'s'})}
   if(t1<60){x.fillStyle=`rgba(255,255,255,${1-t1/60})`;x.fillRect(0,0,W,H)}
   else if(t1<140){x.fillStyle=`rgba(0,0,0,${.85*(1-(t1-60)/80)})`;x.fillRect(0,0,W,H)}}}
 // ===== viền tối + lãnh địa + mưa chém =====
 const vg=x.createRadialGradient(W/2,H/2,Math.min(W,H)*.4,W/2,H/2,Math.max(W,H)*.75);
 vg.addColorStop(0,'rgba(0,0,0,0)');vg.addColorStop(1,`rgba(0,0,0,${.35+.25*domA+.07*domA*Math.sin(t/260)})`);x.fillStyle=vg;x.fillRect(0,0,W,H);
 domA+=((domain||t-domOff<1500?1:0)-domA)*Math.min(1,dt*3);
 if(domA>.02){domainFX(t,dt);domainEnd(t,dt);domainIdle(t,dt);}
 if(domA>.3&&P.length<MAXP&&Math.random()<dt*(MOB?8:16))P.push({x:rn(0,W),y:H+10,vx:rn(-20,20),vy:-rn(40,120)*sc,l:0,m:rn(2,4),s:rn(2,4)*sc,ty:'f'});
 if(domA>.05){if(!RN.length)for(let i=0;i<(MOB?22:44);i++)RN.push({x:rn(0,W),y:rn(-H,H),l:rn(60,220),v:rn(500,1300)});
  x.save();x.globalCompositeOperation='lighter';x.lineCap='round';x.lineWidth=1.5*sc;
  RN.forEach(r=>{r.y+=r.v*dt*sc;r.x-=r.v*dt*sc*.18;if(r.y-r.l*sc>H){r.y=-10;r.x=rn(0,W*1.2)}
   x.strokeStyle=`rgba(255,40,70,${.4*domA})`;x.beginPath();x.moveTo(r.x,r.y);x.lineTo(r.x+r.l*sc*.18,r.y-r.l*sc);x.stroke()});x.restore()}
 // ===== vết nứt còn lại sau nhát chém =====
 CR=CR.filter(c2=>t-c2.t0<(c2.cr?3000:2600));
 CR.forEach(c2=>{if(c2.cr){crackStroke(c2.cr,cl((t-c2.t0)/350),1-cl((t-c2.t0-1200)/1800),cl((c2.w||5)/5,.6,2.2),(t-c2.t0)>700);return}const al=1-(t-c2.t0)/2600,dx=c2.b[0]-c2.a[0],dy=c2.b[1]-c2.a[1],L=Math.hypot(dx,dy)||1,nx=-dy/L*2.5*sc,ny=dx/L*2.5*sc;
  x.save();x.lineCap='round';
  x.strokeStyle=`rgba(0,0,0,${.75*al})`;x.lineWidth=5*sc;x.beginPath();x.moveTo(...c2.a);x.lineTo(...c2.b);x.stroke();
  x.lineWidth=1.3*sc;x.strokeStyle=`rgba(255,255,255,${.6*al})`;x.beginPath();x.moveTo(c2.a[0]+nx,c2.a[1]+ny);x.lineTo(c2.b[0]+nx,c2.b[1]+ny);x.stroke();
  x.strokeStyle=`rgba(255,20,60,${.6*al})`;x.beginPath();x.moveTo(c2.a[0]-nx,c2.a[1]-ny);x.lineTo(c2.b[0]-nx,c2.b[1]-ny);x.stroke();x.restore()});
 CR.length>40&&CR.splice(0,CR.length-40);
 CT=CT.filter(c2=>t-c2.t0<3200);CT.forEach(c2=>{if(!c2.cr)c2.cr=buildCrack(c2.a,c2.b,1)});
 [[0,1100,1],[1100,2200,.6],[2200,3200,.3]].forEach(([a0,a1,al])=>{const gp=CT.filter(c2=>{const ag=t-c2.t0;return ag>=a0&&ag<a1});if(gp.length)crackStroke(gp.flatMap(c2=>c2.cr),1,al,1,true)});
 // ===== đường chém =====
 S=S.filter(s=>{if(t-s.t0>=s.life){if(s.life>=380)CR.push({a:s.a,b:s.b,t0:s.cr?t-350:t,cr:s.cr,w:s.w});return false}return true});
 let tc=0;
 S.forEach(s=>{const p=(t-s.t0)/s.life,e=cl(p*5);if(s.tear)crackDraw(s,p,e,!(tc++<(MOB?2:5)));const hd=[s.a[0]+(s.b[0]-s.a[0])*e,s.a[1]+(s.b[1]-s.a[1])*e];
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
 MZ=MZ.filter(m=>t-m.t0<260);
 MZ.forEach(m=>{const p=(t-m.t0)/260,L2=Math.hypot(W,H)*.9*cl(p*3),sp=.28*(1-p*.5);x.save();x.globalCompositeOperation='lighter';const g=x.createLinearGradient(m.x,m.y,m.x+Math.cos(m.ang)*L2,m.y+Math.sin(m.ang)*L2);g.addColorStop(0,`rgba(255,255,255,${.85*(1-p)})`);g.addColorStop(.4,`rgba(255,40,70,${.5*(1-p)})`);g.addColorStop(1,'rgba(255,0,40,0)');x.fillStyle=g;x.beginPath();x.moveTo(m.x,m.y);x.lineTo(m.x+Math.cos(m.ang-sp)*L2,m.y+Math.sin(m.ang-sp)*L2);x.lineTo(m.x+Math.cos(m.ang+sp)*L2,m.y+Math.sin(m.ang+sp)*L2);x.closePath();x.fill();x.restore()});
 // ===== mũi tên đỏ nảy liên tục, chém màn hình dọc đường bay =====
 A=A.filter(a=>a.bn<a.max&&t-a.t0<(domain?14000:7000));
 A.forEach(a=>{a.x+=a.vx*dt;a.y+=a.vy*dt;let hit=false;
  if(a.x<0){a.x=0;a.vx=Math.abs(a.vx);hit=true}else if(a.x>W){a.x=W;a.vx=-Math.abs(a.vx);hit=true}
  if(a.y<0){a.y=0;a.vy=Math.abs(a.vy);hit=true}else if(a.y>H){a.y=H;a.vy=-Math.abs(a.vy);hit=true}
  if(hit){a.bn++;pushCut(a,t);arrowHit(a,t)}else if(Math.hypot(a.x-a.lx,a.y-a.ly)>80*sc)pushCut(a,t);
  a.ang=Math.atan2(a.vy,a.vx);(a.h||(a.h=[])).push([a.x,a.y]);if(a.h.length>18)a.h.shift();drawTrail(a.h);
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
 P.forEach(p=>{p.x+=p.vx*dt;p.y+=p.vy*dt;if(p.ty==='e'||p.ty==='d'||p.ty==='s'||p.ty==='k'||p.ty==='o'||p.ty==='g'||p.ty==='w'||p.ty==='r'){p.vx*=.97;p.vy=p.vy*.97+(p.ty==='d'?500:p.ty==='s'?200:p.ty==='k'?-40:p.ty==='o'?-30:p.ty==='g'?-90:p.ty==='w'?-50:60)*dt}if(p.vr)p.r+=p.vr*dt});
 x.save();
 P.forEach(p=>{if(p.ty!=='w')return;const k=1-p.l/p.m;x.fillStyle=`rgba(255,255,255,${k*.13})`;x.beginPath();x.arc(p.x,p.y,p.s*(2.2-k),0,6.283);x.fill()});
 P.forEach(p=>{if(p.ty!=='k')return;const k=1-p.l/p.m;x.fillStyle=`rgba(6,0,4,${k*.5})`;x.beginPath();x.arc(p.x,p.y,p.s*(2-k),0,6.283);x.fill()});
 P.forEach(p=>{if(p.ty!=='d')return;const k=1-p.l/p.m;x.save();x.translate(p.x,p.y);x.rotate(p.r);x.globalAlpha=Math.min(1,k*2);
  x.fillStyle='#000';x.strokeStyle='#ff1a3c';x.lineWidth=1.5*sc;x.beginPath();x.moveTo(-p.s,-p.s*.4);x.lineTo(p.s*1.2,0);x.lineTo(-p.s*.3,p.s*.7);x.closePath();x.fill();x.stroke();x.restore()});
 x.globalCompositeOperation='lighter';x.lineCap='round';
 P.forEach(p=>{if(p.ty==='d'||p.ty==='k'||p.ty==='w')return;const k=1-p.l/p.m;
  if(p.ty==='r'){x.strokeStyle=`rgba(255,${Math.round(20+60*k)},${Math.round(40+50*k)},${k})`;x.lineWidth=Math.max(1.2,p.s*.5);x.beginPath();x.moveTo(p.x,p.y);x.lineTo(p.x-p.vx*.04,p.y-p.vy*.04);x.stroke();return}
  if(p.ty==='o'){x.strokeStyle=`rgba(255,${Math.round(140+100*k)},${Math.round(30+50*k)},${k})`;x.lineWidth=Math.max(1.2,p.s*.5);x.beginPath();x.moveTo(p.x,p.y);x.lineTo(p.x-p.vx*.05,p.y-p.vy*.05);x.stroke();return}
  if(p.ty==='g'){x.fillStyle=`rgba(255,${Math.round(110+120*k)},${Math.round(20+50*k)},${k*.75})`;x.beginPath();x.arc(p.x,p.y,p.s*(k+.3),0,6.283);x.fill();return}
  if(p.ty==='s'){x.strokeStyle=`rgba(255,${Math.round(120+135*k)},${Math.round(130+125*k)},${k})`;x.lineWidth=Math.max(1,p.s*.35);
   x.beginPath();x.moveTo(p.x,p.y);x.lineTo(p.x-p.vx*.04,p.y-p.vy*.04);x.stroke();return}
  const w=cl((k-.5)*2.2);x.fillStyle=`rgba(255,${Math.round(255*w)},${Math.round(40+200*w)},${k*.9})`;
  x.beginPath();x.arc(p.x,p.y,p.s*(p.ty==='f'?k+.2:1),0,6.283);x.fill()});
 // ===== sóng nổ neon =====
 R=R.filter(r=>t-r.t0<900);
 R.forEach(r=>{const p=(t-r.t0)/900,mx=Math.max(W,H),rad0=Math.max(1,p*mx*.5*(r.z||1));
  x.globalCompositeOperation='source-over';x.fillStyle=`rgba(0,0,0,${.35*(1-p)})`;x.beginPath();x.arc(r.x,r.y,rad0*1.15,0,6.283);x.fill();x.globalCompositeOperation='lighter';
  const gr=x.createRadialGradient(r.x,r.y,0,r.x,r.y,rad0);gr.addColorStop(0,`rgba(255,255,255,${1-p})`);gr.addColorStop(.4,`rgba(255,20,60,${(1-p)*.55})`);gr.addColorStop(1,'rgba(255,0,40,0)');
  x.fillStyle=gr;x.beginPath();x.arc(r.x,r.y,rad0,0,6.283);x.fill();
  for(let k=0;k<3;k++){const q=cl(p-k*.12);if(q<=0)continue;
   x.strokeStyle=k?`rgba(255,40,80,${(1-q)*.6})`:`rgba(255,255,255,${1-q})`;x.lineWidth=(10-8*q)*sc*(k?1.6:1);
   x.beginPath();x.arc(r.x,r.y,q*mx*.75*(r.z||1),0,6.283);x.stroke()}});
 x.restore();
 formArrow(t);runeRing(t);drawFlash(t,dt);credit(t);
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
 BF=BF.filter(b=>t-b.t0<b.life);
 BF.forEach(b=>{const p=(t-b.t0)/b.life,bk2=Math.floor(t/50),len=b.len*cl(p*6),x1=b.x+Math.cos(b.a)*len,y1=b.y+Math.sin(b.a)*len;
  boltFork(b.x,b.y,x1,y1,b.sd+bk2*3.7,(5+7*(1-p))*sc,1-p*.8,.42,MOB?4:5,MOB?2:3)});
 // ===== chỉ báo cử chỉ =====
 if(signing&&sg){x.save();x.strokeStyle='#fff';x.shadowColor='#f03';x.shadowBlur=18;x.lineWidth=5*sc;x.beginPath();x.arc(sgPos[0],sgPos[1],40*sc,-1.57,-1.57+6.283*cl((t-sg)/500));x.stroke();x.restore()}
 if(hands.length&&!signing){const h=hands[0],T=t-gS;
  if(g===1&&slashOK()){const q=pt(h[8]);guideLine(q,h,t,T);if(T>=0&&T<1000){x.save();x.strokeStyle='#fff';x.shadowColor='#f03';x.shadowBlur=14;x.lineWidth=4*sc;x.beginPath();x.arc(q[0],q[1],28*sc,-1.57,-1.57+6.283*T/1000);x.stroke();x.restore()}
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
 x.save();if(MIRROR){x.translate(W,0);x.scale(-1,1)}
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
  await hs.initialize();v.setAttribute('playsinline','');v.muted=true;v.srcObject=await navigator.mediaDevices.getUserMedia({video:{facingMode:'user',width:{ideal:640},height:{ideal:480},frameRate:{ideal:30}},audio:false});MIRROR=v.srcObject.getVideoTracks()[0].getSettings().facingMode!=='environment';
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
 if(performance.now()<camMsgT)Wn(camMsg);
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
  else if(g===5)L.push('<b>Hắc thiểm đang tích tụ → nắm tay để nổ lớn</b>')}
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
function sfxDomainOff(){tone('sine',120,28,1.4,.8);nz(1.6,'lowpass',2500,60,.7,.7);bell(.5,.2);for(let i=0;i<10;i++)nz(.06,'bandpass',rn(600,3000),rn(300,1500),2,.3,.3+i*.12)}
function sfxBite(){tone('sine',90,30,.35,1);nz(.2,'highpass',2500,6000,.6,.7);nz(.25,'lowpass',900,100,1,.6)}
function sfxCharge(){tone('sine',180,950,1,.18);tone('triangle',360,1900,1,.07);nz(1,'bandpass',300,5000,3,.12)}
function sfxRed(){tone('sine',1900,2600,.35,.2);tone('sine',3800,5200,.4,.08);nz(.15,'highpass',6000,6000,.5,.25)}
function sfxArrowCharge(){tone('sawtooth',90,420,.5,.1);nz(.5,'bandpass',200,2500,2,.3)}
function sfxArrow(){nz(1,'bandpass',400,3500,1.4,.8);tone('sawtooth',320,70,.9,.3);nz(1.3,'lowpass',2000,200,.7,.5);tone('sine',70,35,.5,.7)}
function sfxIgnite(){nz(.5,'highpass',2500,9000,.8,.45);tone('sawtooth',55,130,.6,.22);tone('square',1800,260,.25,.07);nz(.7,'lowpass',600,100,.8,.4)}
function sfxSign(){tone('sine',140,420,.5,.2);tone('triangle',280,840,.5,.07)}
function drone(on){const a=AU.ctx;if(a&&AU.dg)AU.dg.gain.setTargetAtTime(on?.16:0,a.currentTime,on?.8:.4)}
function fireSnd(on){const a=AU.ctx;if(!a||!AU.fg)return;AU.fg.gain.setTargetAtTime(on?.2:0,a.currentTime,.1);if(on&&Math.random()<.45)nz(.04,'highpass',5000,9000,.6,.3);if(on&&Math.random()<.08)tone('square',rn(900,2400),200,.08,.06)}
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
 shake=Math.max(shake,26);flash=Math.max(flash,.3);R.push({x:a.x,y:a.y,t0:t});if(a.bn%2===0)web(a.x,a.y,Math.min(W,H)*.2,t);burst(a.x,a.y,MOB?24:50,700*sc,'s');shards(a.x,a.y,MOB?4:8,600*sc);hs=t+70;sfxBounce();
 if(a.bn>=a.max){boom([a.x,a.y],t);endBurst(a);return}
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
// ================= HẮC THIỂM (Black Flash): tia sét đen viền đỏ quanh bàn tay 5 ngón =================
const fr=n=>{const v=Math.sin(n*127.1+311.7)*43758.5453;return v-Math.floor(v)};
function boltPts(x0,y0,x1,y1,seed,jag,depth){let pts=[[x0,y0],[x1,y1]];
 for(let d=0;d<depth;d++){const np=[pts[0]];for(let i=1;i<pts.length;i++){const a=pts[i-1],b=pts[i],mx=(a[0]+b[0])/2,my=(a[1]+b[1])/2,dx=b[0]-a[0],dy=b[1]-a[1],L=Math.hypot(dx,dy)||1,off=(fr(seed+d*31+i*7)-.5)*jag*L;np.push([mx-dy/L*off,my+dx/L*off],b)}pts=np}
 return pts}
function drawBolt(pts,w,al){
 const n=pts.length-1;if(n<1)return;const TP=[1,.66,.38];
 const chunk=ch=>{x.beginPath();const a=Math.floor(n*ch/3),b=Math.min(n,Math.ceil(n*(ch+1)/3));for(let i=a;i<=b;i++)i===a?x.moveTo(pts[i][0],pts[i][1]):x.lineTo(pts[i][0],pts[i][1])};
 x.save();x.lineCap='round';x.lineJoin='round';
 x.globalCompositeOperation='lighter';x.shadowColor='#f02';x.shadowBlur=MOB?8:18;x.strokeStyle=`rgba(255,20,50,${.5*al})`;for(let ch=0;ch<3;ch++){x.lineWidth=w*4*TP[ch];chunk(ch);x.stroke()}
 x.shadowBlur=0;x.strokeStyle=`rgba(255,70,80,${.85*al})`;for(let ch=0;ch<3;ch++){x.lineWidth=w*2.3*TP[ch];chunk(ch);x.stroke()}
 x.globalCompositeOperation='source-over';x.strokeStyle=`rgba(0,0,0,${.96*al})`;for(let ch=0;ch<3;ch++){x.lineWidth=w*1.25*TP[ch];chunk(ch);x.stroke()}
 x.globalCompositeOperation='lighter';x.fillStyle=`rgba(255,200,200,${.8*al})`;for(let i=2;i<n;i+=3){x.beginPath();x.arc(pts[i][0],pts[i][1],w*.7,0,6.283);x.fill()}
 x.restore()}
function boltFork(x0,y0,x1,y1,seed,w,al,jag,depth,forks){
 const pts=boltPts(x0,y0,x1,y1,seed,jag,depth);drawBolt(pts,w,al);
 for(let f=0;f<forks;f++){const k=Math.floor(pts.length*(.25+.5*fr(seed+f*5.3))),q=pts[k],an=Math.atan2(y1-y0,x1-x0)+(f%2?1:-1)*(.5+.5*fr(seed+f*9.1)),L=Math.hypot(x1-x0,y1-y0)*(.25+.15*fr(seed+f*2.2));
  drawBolt(boltPts(q[0],q[1],q[0]+Math.cos(an)*L,q[1]+Math.sin(an)*L,seed+f*17,jag,Math.max(2,depth-1)),w*.55,al*.9)}}
function drawFlash(t,dt){
 const burn=burning.length>0;fireRamp+=((burn?1:0)-fireRamp)*Math.min(1,dt*(burn?3:2.5));if(burn)lastBurn=burning;
 if(burn&&!bfWas&&lastBurn[0]){const p0=palm(lastBurn[0]);R.push({x:p0[0],y:p0[1],t0:t,z:.5});shake=Math.max(shake,12);flash=Math.max(flash,.2)}
 bfWas=burn;
 if(fireRamp<.03)return;const r=fireRamp;
 // cao trào: khi tích đầy, thỉnh thoảng một tia sét lớn từ trên đánh xuống bàn tay
 if(burn&&r>.9&&t>bfNext&&lastBurn[0]){bfNext=t+rn(1500,2300);const p0=palm(lastBurn[0]);bfStrike={t0:t,x:p0[0],y:p0[1],sx:rn(.2,.8)*W,sd:Math.random()*1000};
  R.push({x:p0[0],y:p0[1],t0:t,z:.8});shake=Math.max(shake,16);flash=Math.max(flash,.28);hs=t+50;shards(p0[0],p0[1],MOB?5:10,700*sc);sfxZap()}
 if(bfStrike){const q=t-bfStrike.t0;if(q>180)bfStrike=null;else boltFork(bfStrike.sx,0,bfStrike.x,bfStrike.y,bfStrike.sd,Math.max(3,Math.min(W,H)*.012)*sc,1-q/180,.32,MOB?4:5,MOB?1:3)}
 // tàn: tay hạ xuống thì tia điện tản dần, bắn tia lửa đỏ và khói đen
 if(!burn&&lastBurn[0]&&P.length<MAXP){const p0=palm(lastBurn[0]);
  if(Math.random()<.5)P.push({x:p0[0]+rn(-30,30)*sc,y:p0[1]+rn(-30,30)*sc,vx:rn(-120,120)*sc,vy:rn(-160,40)*sc,l:0,m:rn(.4,.9),s:rn(2.5,4.5)*sc,ty:'r'});
  if(Math.random()<.15)P.push({x:p0[0],y:p0[1],vx:rn(-30,30),vy:-rn(30,90)*sc,l:0,m:rn(1.2,2),s:rn(20,36)*sc,ty:'k'})}
 x.save();
 lastBurn.forEach((h,hi)=>{const p2=h.map(pt),hs2=Math.hypot(p2[9][0]-p2[0][0],p2[9][1]-p2[0][1])||80*sc,pc=palm(h),pu=1+.06*Math.sin(t/120);
  const tips=[4,8,12,16,20].map(i=>p2[i]),segs=[];
  for(let i=0;i<4;i++)segs.push([tips[i],tips[i+1],.4,0,.7]);
  tips.forEach(tp=>segs.push([tp,pc,.35,1,.8]));
  const nOut=MOB?5:9;for(let i=0;i<nOut;i++){const an=fr(i*2.3+hi*17+Math.floor(t/900)*5)*6.283,L2=hs2*(1.3+1.2*fr(i*5.1))*r;segs.push([[pc[0]+Math.cos(an)*hs2*.45,pc[1]+Math.sin(an)*hs2*.45],[pc[0]+Math.cos(an)*L2*1.6,pc[1]+Math.sin(an)*L2*1.6],.45,2,1.4])}
  // nhịp phóng điện: mỗi tia loé sáng rồi tắt nhanh, đổi hình ở lần loé sau
  let sur=0;const live=[];
  segs.forEach((sg,i)=>{const cyc=.16+.14*fr(i*1.7+hi),u=(t/1000+fr(i*3.7+hi*5))/cyc,bucket=Math.floor(u),ph=u-bucket;if(fr(bucket*3.1+i*7.3)>.35+.55*r)return;
   const al=ph<.5?1-ph/.5:0;if(al<=.02)return;sur=Math.max(sur,al);live.push([sg,al,bucket*13+i*5.1+hi*9,ph])});
  // quầng tối viền đỏ (không gian bị bóp méo), mạnh lên khi có tia đánh
  x.globalCompositeOperation='source-over';
  let g=x.createRadialGradient(pc[0],pc[1],hs2*.3,pc[0],pc[1],hs2*1.7*pu);g.addColorStop(0,'rgba(0,0,0,0)');g.addColorStop(.6,`rgba(12,0,4,${.4*r})`);g.addColorStop(.88,`rgba(30,0,8,${.45*r})`);g.addColorStop(1,'rgba(30,0,8,0)');
  x.fillStyle=g;x.beginPath();x.arc(pc[0],pc[1],hs2*1.7*pu,0,6.283);x.fill();
  x.globalCompositeOperation='lighter';g=x.createRadialGradient(pc[0],pc[1],hs2*1.1*pu,pc[0],pc[1],hs2*1.9*pu);g.addColorStop(0,'rgba(255,20,50,0)');g.addColorStop(.4,`rgba(255,20,50,${(.28+.3*sur)*r})`);g.addColorStop(1,'rgba(255,20,50,0)');
  x.fillStyle=g;x.beginPath();x.arc(pc[0],pc[1],hs2*1.9*pu,0,6.283);x.fill();
  for(let k=0;k<2;k++){const ph=((t/700)+k*.5)%1;x.strokeStyle=`rgba(255,40,60,${.35*r*(1-ph)})`;x.lineWidth=2*sc;x.beginPath();x.arc(pc[0],pc[1],hs2*(.6+1.4*ph),0,6.283);x.stroke()}
  for(let k=0;k<3;k++){const a0=t/600*(k%2?-1:1)+k*2.1,len=1.2+.8*fr(k+Math.floor(t/300));x.strokeStyle=`rgba(255,40,60,${.3*r})`;x.lineWidth=2*sc;x.beginPath();x.arc(pc[0],pc[1],hs2*(.9+.35*k)*pu,a0,a0+len);x.stroke()}
  live.forEach(([sg,al,seed,ph])=>{
   if(ph<.1&&P.length<MAXP&&Math.random()<.6)for(let k=0;k<2;k++)P.push({x:sg[1][0],y:sg[1][1],vx:rn(-200,200)*sc,vy:rn(-200,200)*sc,l:0,m:rn(.25,.5),s:rn(2.5,4.5)*sc,ty:'r'});
   boltFork(sg[0][0],sg[0][1],sg[1][0],sg[1][1],seed,Math.max(1.4,hs2*.03)*sg[4],al*r,sg[2],MOB?2:3,MOB?0:sg[3])})});
 x.restore()}
function boomBig(p,t){
 if(t-lastBoom<500)return;boom(p,t);const K=MOB?.6:1;
 R.push({x:p[0],y:p[1],t0:t,z:2.2});
 burst(p[0],p[1],Math.round(220*K),1500*sc,'e');burst(p[0],p[1],Math.round(70*K),1800*sc,'s');shards(p[0],p[1],Math.round(40*K),1400*sc);
 const nb=MOB?12:20;for(let i=0;i<nb;i++)BF.push({x:p[0],y:p[1],a:i/nb*6.283+rn(-.15,.15),len:Math.hypot(W,H)*rn(.5,1.1),t0:t,life:rn(500,900),sd:Math.random()*1000});
 web(p[0],p[1],Math.max(W,H)*.5,t);pop('黒閃',W/2,H*.28,Math.min(W,H)*.3,1400);
 shake=110;hs=t+260;inv=3;flash=1;blk=1;sfxBlackFlash()}
function sfxBlackFlash(){tone('sine',70,20,2.4,1.3);nz(2.4,'lowpass',3600,40,.7,1.3);nz(.5,'highpass',3500,10000,.8,.9);for(let i=0;i<10;i++)nz(.06,'highpass',2500,8000,.6,.5,.05+i*.06+Math.random()*.04);tone('sawtooth',50,28,1.8,.4)}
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
const nameIn=document.getElementById('nameIn'),cleanName=v=>{const r=Array.from((v||'').normalize('NFC').toUpperCase()).filter(c=>{if(c===' '||c==='Đ')return true;const d=c.normalize('NFD');return /^[A-Z0-9]$/.test(d[0])&&/^[\u0300-\u036f]*$/.test(d.slice(1))}).join('').replace(/\s+/g,' ').trim();return Array.from(r).slice(0,10).join('')||'VINH'};
nameIn.addEventListener('input',()=>{NAME=cleanName(nameIn.value);document.getElementById('nameShow').textContent=NAME});
nameIn.addEventListener('keydown',e=>{if(e.key==='Enter')nameIn.blur()});

// ================= VẾT NỨT KÍNH: toả nhánh, trong suốt, có chiều sâu =================
function buildCrack(a,b,det=2){
 const dx=b[0]-a[0],dy=b[1]-a[1],L=Math.hypot(dx,dy)||1,ux=dx/L,uy=dy/L,nx=-uy,ny=ux,n=Math.max(3,Math.floor(L/(MOB?26:18))),out=[],main=[],base=Math.atan2(dy,dx);
 for(let i=0;i<=n;i++){const u=i/n*L,j=(i===0||i===n)?0:rn(-1,1)*10*sc;main.push([a[0]+ux*u+nx*j,a[1]+uy*u+ny*j])}
 out.push({pts:main,w:1,k:0,g:1});
 const branch=(px,py,ang,len,lv,k)=>{len=Math.min(len,260*sc);const m=Math.max(2,Math.floor(len/(14*sc))),pts=[[px,py]];let cx=px,cy=py,an=ang;
  for(let i=1;i<=m;i++){an+=rn(-.5,.5);const st=len/m;cx+=Math.cos(an)*st;cy+=Math.sin(an)*st;pts.push([cx,cy])}
  out.push({pts,w:lv===1?.55:.3,k,g:.2});
  if(lv<det&&Math.random()<.55){const q=pts[Math.floor(pts.length/2)];branch(q[0],q[1],an+(Math.random()<.5?-1:1)*rn(.5,1.1),len*.5,lv+1,k+.1)}};
 for(let i=1;i<n;i++){if(Math.random()<(det>1?.3:.12)){const side=Math.random()<.5?-1:1,m=main[i];branch(m[0],m[1],base+side*rn(.4,1.2),rn(.05,.22)*L+30*sc,1,i/n)}}
 for(let i=1;i<n;i++)if(Math.random()<.15){const m=main[i],an=base+(Math.random()<.5?-1:1)*rn(.6,1.5),ln=rn(8,26)*sc;out.push({pts:[[m[0],m[1]],[m[0]+Math.cos(an)*ln,m[1]+Math.sin(an)*ln]],w:.3,k:i/n,g:.1})}
 return out}
function buildWeb(px,py,R){
 const out=[],rad=[],n=MOB?6:9;
 for(let i=0;i<n;i++){const an=i/n*6.283+rn(-.15,.15),len=R*rn(.6,1.1),m=Math.max(3,Math.floor(len/(16*sc))),pts=[[px,py]];let cx=px,cy=py,a2=an;
  for(let k=1;k<=m;k++){a2+=rn(-.12,.12);const st=len/m;cx+=Math.cos(a2)*st;cy+=Math.sin(a2)*st;pts.push([cx,cy])}
  rad.push(pts);out.push({pts,w:1.1-.3*Math.random(),k:0,g:.5});
  if(Math.random()<.6){const q=pts[Math.floor(m*rn(.3,.7))],a3=a2+(Math.random()<.5?-1:1)*rn(.5,1),bl=len*.3;
   out.push({pts:[[q[0],q[1]],[q[0]+Math.cos(a3)*bl*.5+rn(-4,4),q[1]+Math.sin(a3)*bl*.5+rn(-4,4)],[q[0]+Math.cos(a3)*bl,q[1]+Math.sin(a3)*bl]],w:.45,k:.2,g:.4})}}
 for(let r=1;r<=2;r++){const rr=R*(.18+.22*r),pts=[];for(let i=0;i<=n;i++){const an=i/n*6.283,rj=rr*(1+rn(-.12,.12));pts.push([px+Math.cos(an)*rj,py+Math.sin(an)*rj])}out.push({pts,w:.5,k:.1+r*.1,g:.45})}
 for(let i=0;i<n;i++){const A=rad[i],B=rad[(i+1)%n];if(A.length>4&&B.length>4)out.push({facet:[A[2],A[4],B[4],B[2]],al:rn(.02,.1),w:0,k:0,g:1});if(A.length>8&&B.length>8)out.push({facet:[A[4],A[8],B[8],B[4]],al:rn(.015,.07),w:0,k:0,g:1})}
 return out}
function crackStroke(cr,e,al,wm,lite){al*=GLASS;wm*=.85;
 const WG=[1,.55,.3],TP=[1,.72,.48],G=[[],[],[]],chs=lite?1:3;
 cr.forEach(c2=>{if(!c2.facet)G[c2.w>=.8?0:c2.w>=.4?1:2].push(c2)});
 if(e>.3)cr.forEach(c2=>{if(!c2.facet)return;x.save();x.globalCompositeOperation='lighter';x.fillStyle=`rgba(255,255,255,${c2.al*al*cl((e-.3)/.4)})`;
  x.beginPath();c2.facet.forEach((q,i)=>i?x.lineTo(q[0],q[1]):x.moveTo(q[0],q[1]));x.closePath();x.fill();x.restore()});
 const pass=(style,lw,ox,oy,comp)=>{x.save();x.globalCompositeOperation=comp;x.strokeStyle=style;x.lineCap='round';x.lineJoin='round';
  G.forEach((g2,gi)=>{if(!g2.length)return;for(let ch=0;ch<chs;ch++){x.lineWidth=lw*WG[gi]*(lite?.75:TP[ch])*wm;x.beginPath();
   g2.forEach(c2=>{const f=cl((e-c2.k)/c2.g);if(f<=0)return;const m=c2.pts.length-1,end=f*m;
    for(let i=1;i<=Math.ceil(end);i++){if(!lite&&Math.min(2,Math.floor((i-1)/m*3))!==ch)continue;const pa=c2.pts[i-1],pb=c2.pts[i],fr=Math.min(1,end-(i-1));
     x.moveTo(pa[0]+ox,pa[1]+oy);x.lineTo(pa[0]+(pb[0]-pa[0])*fr+ox,pa[1]+(pb[1]-pa[1])*fr+oy)}});x.stroke()}});x.restore()};
 if(!lite)pass(`rgba(255,255,255,${.06*al})`,10*sc,0,0,'lighter');
 pass(`rgba(0,0,0,${.6*al})`,3*sc,1.8*sc,1.8*sc,'source-over');
 pass(`rgba(255,255,255,${.92*al})`,1.4*sc,0,0,'lighter');
 if(!lite){pass(`rgba(120,255,240,${.3*al})`,1*sc,-1.1*sc,0,'lighter');pass(`rgba(255,60,80,${.35*al})`,1*sc,1.1*sc,0,'lighter')}
 pass(`rgba(255,40,70,${.22*al})`,4*sc,0,0,'lighter')}
function crackDraw(s,p,e,cheap){
 if(!s.cr)s.cr=buildCrack(s.a,s.b,cheap?1:2);
 const al=p<.7?1:1-(p-.7)/.3,wm=cl(s.w/5,.6,2.2),m=s.cr[0].pts;
 if(!cheap){const dx=s.b[0]-s.a[0],dy=s.b[1]-s.a[1],L=Math.hypot(dx,dy)||1,nx=-dy/L,ny=dx/L,band=50*sc,off=(1+1.5*e)*sc*al,mm=m.slice(0,Math.max(2,Math.ceil(e*(m.length-1))+1));
  [1,-1].forEach(sg=>{x.save();x.beginPath();mm.forEach((q,i)=>i?x.lineTo(q[0],q[1]):x.moveTo(q[0],q[1]));for(let i=mm.length-1;i>=0;i--)x.lineTo(mm[i][0]+nx*sg*band,mm[i][1]+ny*sg*band);x.closePath();x.clip();
   x.setTransform(1,0,0,1,0,0);x.drawImage(c,nx*sg*off,ny*sg*off);x.restore()})}
 crackStroke(s.cr,e,al,wm);
 if(p<.15){x.save();x.globalCompositeOperation='lighter';x.strokeStyle=`rgba(255,255,255,${.5*(1-p/.15)})`;x.lineWidth=8*sc*wm;x.lineCap='round';x.beginPath();
  m.slice(0,Math.max(2,Math.ceil(e*(m.length-1))+1)).forEach((q,i)=>i?x.lineTo(q[0],q[1]):x.moveTo(q[0],q[1]));x.stroke();x.restore()}}
function web(px,py,R,t){CR.push({cr:buildWeb(px,py,R*.66),t0:t,w:5,a:[px,py],b:[px,py]});sfxGlass()}
function sfxGlass(){nz(.15,'highpass',6000,9000,.4,.18);tone('sine',2400,1800,.2,.05);tone('sine',3700,3000,.25,.04,.03)}

const GLASS=.55; // độ đậm của hiệu ứng nứt kính (0 = tắt, 1 = như bản cũ)

// ================= CHÉM 1 NGÓN: mở / cao trào / tàn =================
function guideLine(q,h,t,T){if(T<0)return;
 const w=pt(h[5]),an=Math.atan2(q[1]-w[1],q[0]-w[0]),L=Math.hypot(W,H),k=cl(T/1000),al=.12+.5*k*(T>1000?1:.6);
 x.save();x.globalCompositeOperation='lighter';x.setLineDash([14*sc,10*sc]);x.lineDashOffset=-t/30;x.strokeStyle=`rgba(255,60,80,${al*(.7+.3*Math.sin(t/70))})`;x.lineWidth=2*sc;
 x.beginPath();x.moveTo(q[0]-Math.cos(an)*L,q[1]-Math.sin(an)*L);x.lineTo(q[0]+Math.cos(an)*L,q[1]+Math.sin(an)*L);x.stroke();x.restore();
 if(T<1000&&P.length<MAXP)for(let i=0;i<2;i++){const a2=rn(0,6.283),rr=rn(120,220)*sc;P.push({x:q[0]+Math.cos(a2)*rr,y:q[1]+Math.sin(a2)*rr,vx:-Math.cos(a2)*rr*3,vy:-Math.sin(a2)*rr*3,l:0,m:.4,s:rn(3,5)*sc,ty:'r'})}}
function rayBurst(px,py,dx,dy,t1){if(t1>420)return;
 const k=1-t1/420,nx=-dy,ny=dx,D=Math.hypot(W,H);x.save();x.globalCompositeOperation='lighter';x.lineCap='round';
 for(let i=0;i<(MOB?10:18);i++){const u=(fr(i*1.7)-.5)*D*.9,len=(60+200*fr(i*3.3))*sc*k,sd=fr(i*5.1)<.5?1:-1,bx=px+dx*u,by=py+dy*u,w2=fr(i)<.5;
  x.strokeStyle=`rgba(255,${w2?255:80},${w2?255:100},${.7*k})`;x.lineWidth=(1+2*fr(i*2.2))*sc;x.beginPath();x.moveTo(bx,by);x.lineTo(bx+nx*sd*len,by+ny*sd*len);x.stroke()}
 x.restore()}
function slamFx(px,py,dx,dy,t){shake=Math.max(shake,30);sfxSlam();R.push({x:px,y:py,t0:t});const D=Math.hypot(W,H);
 for(let i=0;i<(MOB?14:30)&&P.length<MAXP;i++){const u=rn(-.5,.5)*D;P.push({x:px+dx*u,y:py+dy*u,vx:rn(-60,60)*sc,vy:-rn(80,260)*sc,l:0,m:rn(.7,1.4),s:rn(2.5,5)*sc,ty:'r'})}}
function sfxSlam(){tone('sine',110,34,.5,.9);nz(.3,'lowpass',1500,100,.8,.6);nz(.1,'highpass',3000,5000,.6,.3)}
// ================= MŨI TÊN: vòng ấn quay, vệt đuôi, tản tia lửa =================
function runeRing(t){const c0=arrowCh;if(c0<=.02||!aim)return;
 x.save();x.translate(aim.x,aim.y);x.globalCompositeOperation='lighter';x.shadowColor='#f03';x.shadowBlur=MOB?6:14;
 [[70,1,[6,10]],[96,-1.6,[2,8]],[124,.8,[12,6]]].forEach(([r0,sp,dash],i)=>{const rr=r0*sc*cl(c0*1.6-i*.2);if(rr<2)return;
  x.save();x.rotate(t/1000*sp);x.setLineDash(dash.map(d=>d*sc));x.strokeStyle=`rgba(255,${i?120:255},${i?140:255},${.35+.4*c0})`;x.lineWidth=(i?1.5:2.5)*sc;x.beginPath();x.arc(0,0,rr,0,6.283);x.stroke();x.restore()});
 for(let i=0;i<6;i++){const an=t/500+i*1.047,rr=(70+30*Math.sin(t/200+i))*sc*c0;x.fillStyle='rgba(255,230,230,.9)';x.beginPath();x.arc(Math.cos(an)*rr,Math.sin(an)*rr,2.5*sc,0,6.283);x.fill()}
 x.restore()}
function drawTrail(h){if(h.length<3)return;x.save();x.globalCompositeOperation='lighter';x.lineCap='round';
 for(let i=1;i<h.length;i++){const k=i/h.length;x.strokeStyle=`rgba(255,40,70,${.5*k})`;x.lineWidth=(3+16*k)*sc;x.beginPath();x.moveTo(h[i-1][0],h[i-1][1]);x.lineTo(h[i][0],h[i][1]);x.stroke();
  x.strokeStyle=`rgba(255,255,255,${.8*k})`;x.lineWidth=(1+4*k)*sc;x.stroke()}x.restore()}
function endBurst(a){burst(a.x,a.y,40,900*sc,'s');
 for(let i=0;i<(MOB?10:22)&&P.length<MAXP;i++)P.push({x:a.x+rn(-40,40),y:a.y,vx:rn(-80,80),vy:-rn(40,200)*sc,l:0,m:rn(.8,1.6),s:rn(3,6)*sc,ty:'r'})}
// ================= LÃNH ĐỊA: sét đỏ trên trời; HẮC THIỂM: sét lớn đánh xuống =================
function skyBolt(t,hz,br){const k=Math.floor(t/2600),st=(t%2600)/2600;if(st>.14||fr(k*1.3)<.35||br<.8)return;const a=1-st/.14;
 x.save();x.globalCompositeOperation='lighter';x.fillStyle=`rgba(255,40,70,${.16*a})`;x.fillRect(0,0,W,hz);
 const pts=boltPts(W*(.2+.6*fr(k+1)),0,W*(.2+.6*fr(k+2)),hz,k*7,.35,5);x.lineCap='round';x.lineJoin='round';
 [[8,.35,'255,30,60'],[3.5,.85,'255,120,140'],[1.5,1,'255,255,255']].forEach(([w2,al2,c2])=>{x.strokeStyle=`rgba(${c2},${al2*a})`;x.lineWidth=w2*sc;x.beginPath();pts.forEach((q,i)=>i?x.lineTo(q[0],q[1]):x.moveTo(q[0],q[1]));x.stroke()});x.restore()}
function sfxZap(){nz(.2,'highpass',3000,9000,.8,.7);tone('square',2200,300,.15,.1);tone('sine',80,30,.4,.7)}

// ================= KẾT THÚC LÃNH ĐỊA: cắn sập → cắt vụn → đền sụp đổ → sét → chữ 領域崩壊 → trả lại màu thật =================
function domainEnd(t,dt){
 if(domain)return;const q=t-domOff;if(q<0||q>1900)return;
 const gs=Math.min(W/920,(H*.7-H*.05)/660),by=H*.7;
 if(!domBite&&q>280){domBite=true;shake=Math.max(shake,35);sfxBite();R.push({x:W/2,y:by-165*gs,t0:t});shards(W/2,by-165*gs,MOB?8:16,800*sc)}
 if(q<1100&&P.length<MAXP)for(let i=0;i<(MOB?1:2);i++){
  P.push({x:W/2+rn(-.4,.4)*W,y:by-rn(0,420)*gs,vx:rn(-60,60)*sc,vy:rn(-40,80)*sc,l:0,m:rn(.8,1.5),s:rn(6,16)*sc,ty:'d',r:rn(0,6.28),vr:rn(-6,6)});
  P.push({x:W/2+rn(-.4,.4)*W,y:by-rn(0,300)*gs,vx:rn(-30,30),vy:-rn(40,120)*sc,l:0,m:rn(1,2),s:rn(18,34)*sc,ty:'k'});
  if(Math.random()<.6)P.push({x:rn(0,W),y:H*.75,vx:rn(-30,30),vy:-rn(80,220)*sc,l:0,m:rn(.8,1.6),s:rn(2.5,4.5)*sc,ty:'r'})}
 if(q<300)boltFork(W*.35,0,W*.5,H*.6,77,Math.max(3,Math.min(W,H)*.014)*sc,1-q/300,.32,MOB?4:5,MOB?1:3);
 if(q>80&&q<380)boltFork(W*.65,0,W*.52,H*.62,91,Math.max(3,Math.min(W,H)*.012)*sc,1-(q-80)/300,.32,MOB?4:5,MOB?1:3);
 if(!domEnd&&q>1450){domEnd=true;flash=Math.max(flash,.35)}
 const k=cl(q/200)*cl((1900-q)/400),bh=H*.1*k;x.fillStyle='#000';x.fillRect(0,0,W,bh);x.fillRect(0,H-bh,W,bh);
 if(q>250&&q<1700){const p=q-250,a=cl(p/200)*cl((1700-q)/300),fs=Math.min(W*.14,120*Math.max(1,sc*.8)),z=1.25-.25*ease(p/300),jit=p<400?rn(-3,3)*sc:0;
  x.save();x.textAlign='center';x.globalAlpha=a;x.translate(W/2+jit,H*.3);x.scale(z,z);x.font='900 '+fs+'px "Noto Serif JP",serif';x.lineJoin='round';x.lineWidth=fs*.08;x.strokeStyle='#000';x.strokeText('領域崩壊',0,0);
  x.shadowColor='#f03';x.shadowBlur=MOB?14:30;x.fillStyle='#fff';x.fillText('領域崩壊',0,0);
  x.font='600 '+fs*.15+'px system-ui,sans-serif';x.shadowBlur=8;x.fillStyle='#ff4a5e';x.fillText('D O M A I N   C O L L A P S E',0,fs*.6);x.restore()}}

// ================= CHÉM TỰ ĐỘNG: tắt hết. Đặt true nếu muốn lại loạt chém trang trí lúc mở/đóng lãnh địa =================
const CUT_ANIM=false;
// ================= ĐỔI CAMERA TRƯỚC / SAU (camera sau không lật gương) =================
const camStream=face=>navigator.mediaDevices.getUserMedia({video:{facingMode:{ideal:face},width:{ideal:640},height:{ideal:480},frameRate:{ideal:30}},audio:false});
async function switchCam(){
 if(camBusy||!v.srcObject)return;camBusy=true;
 const btn=document.getElementById('bCam'),want=MIRROR?'environment':'user';
 try{v.srcObject.getTracks().forEach(tk=>tk.stop());
  const ns=await camStream(want);v.srcObject=ns;await v.play();
  const f=ns.getVideoTracks()[0].getSettings().facingMode;MIRROR=f!=='environment';
  hands=[];cand=-2;hist=[];sm.length=0;st.length=0;
  btn.textContent=MIRROR?'Camera: trước':'Camera: sau';
  if(want==='environment'&&MIRROR){camMsg='Thiết bị không có camera sau';camMsgT=performance.now()+3500}
 }catch(e){
  try{const ns=await camStream('user');v.srcObject=ns;await v.play();MIRROR=true;btn.textContent='Camera: trước'}catch(e2){}
  camMsg='Không đổi được camera: '+(e&&e.name||'lỗi');camMsgT=performance.now()+3500}
 camBusy=false}
document.getElementById('bCam').onclick=switchCam;

// ================= DẤU TIẾNG VIỆT: mũ â ê ô, trăng ă, râu ơ ư, gạch đ và 5 dấu thanh (vẽ bằng nét chém) =================
const MK={acute:[[-.1,-.1],[.1,-.3]],grave:[[-.1,-.3],[.1,-.1]],hook:[[-.1,-.28],[.02,-.34],[.1,-.26],[0,-.18],[0,-.12]],tilde:[[-.16,-.18],[-.07,-.28],[.05,-.15],[.16,-.25]],dot:[[0,1.1],[0,1.2]],circ:[[-.17,-.1],[0,-.28],[.17,-.1]],breve:[[-.16,-.27],[-.08,-.15],[.08,-.15],[.16,-.27]]};
const TONE={'\u0301':'acute','\u0300':'grave','\u0309':'hook','\u0303':'tilde','\u0323':'dot'};
function parseCh(c){const d=c.normalize('NFD'),m={bar:false,horn:false,circ:false,breve:false,tone:null};let base=d[0];
 if(c==='Đ'||c==='đ'){base='D';m.bar=true}
 for(const k of d.slice(1)){if(k==='\u0302')m.circ=true;else if(k==='\u0306')m.breve=true;else if(k==='\u031b')m.horn=true;else if(TONE[k])m.tone=TONE[k]}
 return{base,m}}

const TL=[false,false,false,false];let SOUL=[],BUB=[],BIRD=[],roarAmp=0,roarT0=-1e9,roarNext=0,birdNext=0;
function domainIdle(t,dt){
 if(!domain)return;const ti=t-domT;if(ti<3600)return;
 const by=H*.7,hz=by,gs=Math.min(W/920,(by-H*.05)/660),idle=g<=0;
 roarAmp*=Math.pow(.94,dt*60);
 // hồn ma bốc lên từ biển máu
 if(SOUL.length<(MOB?5:10)&&Math.random()<dt*2.5)SOUL.push({x:rn(.05,.95)*W,y:rn(hz+H*.03,H),vx:rn(-12,12)*sc,vy:-rn(30,70)*sc,ph:rn(0,6.28),r:rn(5,11)*sc,tr:[]});
 SOUL=SOUL.filter(o=>o.y>H*.05);
 x.save();x.globalCompositeOperation='lighter';x.lineCap='round';
 SOUL.forEach(o=>{o.ph+=dt*2;o.x+=(o.vx+Math.sin(o.ph)*22*sc)*dt;o.y+=o.vy*dt;o.tr.push([o.x,o.y]);if(o.tr.length>10)o.tr.shift();
  const fade=cl((o.y-H*.05)/(H*.2))*cl((H-o.y)/(H*.08)+.3);
  for(let i=1;i<o.tr.length;i++){const k=i/o.tr.length;x.strokeStyle=`rgba(255,120,150,${.35*k*fade})`;x.lineWidth=o.r*.9*k;x.beginPath();x.moveTo(o.tr[i-1][0],o.tr[i-1][1]);x.lineTo(o.tr[i][0],o.tr[i][1]);x.stroke()}
  const g2=x.createRadialGradient(o.x,o.y,0,o.x,o.y,o.r*2.4);g2.addColorStop(0,`rgba(255,235,240,${.9*fade})`);g2.addColorStop(.35,`rgba(255,70,100,${.55*fade})`);g2.addColorStop(1,'rgba(255,30,70,0)');
  x.fillStyle=g2;x.beginPath();x.arc(o.x,o.y,o.r*2.4,0,6.283);x.fill()});
 x.restore();
 // bong bóng máu nổi lên rồi vỡ thành gợn sóng
 if(BUB.length<(MOB?6:12)&&Math.random()<dt*3)BUB.push({x:rn(.04,.96)*W,y:rn(hz+H*.04,H*.97),t0:t,life:rn(900,1500)});
 BUB=BUB.filter(b=>t-b.t0<b.life+700);
 x.save();BUB.forEach(b=>{const q=t-b.t0,sz=(5+9*(b.y-hz)/(H-hz))*sc;
  if(q<b.life){const k=q/b.life;x.fillStyle=`rgba(255,90,110,${.35*(1-k*.3)})`;x.strokeStyle='rgba(255,200,210,.5)';x.lineWidth=1.2*sc;x.beginPath();x.ellipse(b.x,b.y-k*4*sc,sz*(.3+.7*k),sz*(.3+.7*k)*.6,0,0,6.283);x.fill();x.stroke()}
  else{const k=(q-b.life)/700;x.strokeStyle=`rgba(255,110,130,${.5*(1-k)})`;x.lineWidth=1.6*sc;x.beginPath();x.ellipse(b.x,b.y,sz*(1+2.4*k),sz*(1+2.4*k)*.3,0,0,6.283);x.stroke()}});x.restore();
 // đàn quạ bay ngang bầu trời đỏ
 if(t>birdNext){birdNext=t+rn(9000,15000);const dir=Math.random()<.5?1:-1,n=3+Math.floor(Math.random()*3),y0=rn(.08,.3)*H;
  for(let i=0;i<n;i++)BIRD.push({x:dir>0?-30*sc-i*45*sc:W+30*sc+i*45*sc,y:y0+rn(-20,20)*sc+i*6*sc,vx:dir*rn(110,150)*sc,ph:rn(0,6.28),s:rn(9,14)*sc})}
 BIRD=BIRD.filter(b=>b.x>-200*sc&&b.x<W+200*sc);
 x.save();x.strokeStyle='#05000a';x.lineCap='round';x.lineWidth=2.2*sc;x.shadowColor='rgba(255,40,70,.6)';x.shadowBlur=MOB?3:6;
 BIRD.forEach(b=>{b.x+=b.vx*dt;b.ph+=dt*9;const w2=Math.sin(b.ph)*b.s*.7;x.beginPath();x.moveTo(b.x-b.s,b.y-w2*.3);x.quadraticCurveTo(b.x-b.s*.5,b.y-w2,b.x,b.y);x.quadraticCurveTo(b.x+b.s*.5,b.y-w2,b.x+b.s,b.y-w2*.3);x.stroke()});x.restore();
 // mồm quỷ thỉnh thoảng gầm khi người dùng để yên
 if(idle&&t>roarNext){roarNext=t+rn(8000,12000);roarAmp=1;roarT0=t;shake=Math.max(shake,18);flash=Math.max(flash,.12);sfxRoar();R.push({x:W/2,y:by-165*gs,t0:t,z:.9})}
 const rq=t-roarT0;
 if(rq>=0&&rq<1200){x.save();x.globalCompositeOperation='lighter';x.lineWidth=3*sc;
  for(let k=0;k<3;k++){const q2=rq-k*200;if(q2<0)continue;const ph=q2/1000;if(ph>1)continue;x.strokeStyle=`rgba(255,50,70,${.4*(1-ph)})`;x.beginPath();x.arc(W/2,by-165*gs,gs*(160+520*ph),0,6.283);x.stroke()}x.restore()}
 // đầu ngón tay phát sáng đỏ khi chưa làm cử chỉ
 if(idle&&hands.length)hands.forEach(h=>{[4,8,12,16,20].forEach(i=>{const p=pt(h[i]);
  x.save();x.globalCompositeOperation='lighter';const gg=x.createRadialGradient(p[0],p[1],0,p[0],p[1],26*sc);gg.addColorStop(0,`rgba(255,60,90,${.28+.12*Math.sin(t/200+i)})`);gg.addColorStop(1,'rgba(255,30,60,0)');
  x.fillStyle=gg;x.beginPath();x.arc(p[0],p[1],26*sc,0,6.283);x.fill();x.restore();
  if(P.length<MAXP&&Math.random()<.12)P.push({x:p[0]+rn(-4,4),y:p[1],vx:rn(-20,20),vy:-rn(40,110)*sc,l:0,m:rn(.6,1.2),s:rn(2,3.5)*sc,ty:'r'})})})}
