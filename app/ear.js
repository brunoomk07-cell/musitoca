// Ouve o cavaquinho pelo microfone e diz se o acorde pedido soou. Nada é gravado nem enviado.
const EAR=(()=>{
  let m=null,want=null,cb=null,armed=true,run=0,low=1,floor=.002,mute=0;
  const N=8192;
  const unit=v=>{let a=0,n=0;for(const x of v)a+=x/12;for(let i=0;i<12;i++){v[i]-=a;n+=v[i]*v[i]}n=Math.sqrt(n)||1;return v.map(x=>x/n)};
  const tp=pcs=>{const v=Array(12).fill(0);pcs.forEach(p=>{v[p]+=1;v[(p+7)%12]+=.18;v[(p+4)%12]+=.06});return unit(v)};
  const RIV=[];for(let r=0;r<12;r++)for(const q of[[0,4,7],[0,3,7],[0,4,7,10],[0,3,7,10]])RIV.push(q.map(x=>(x+r)%12));
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),key=p=>[...new Set(p)].sort((a,b)=>a-b).join();
  // espectro -> nota mais provável de cada altura, só na região do cavaquinho
  function chroma(sp,sr,db){const v=Array(12).fill(0);for(let k=Math.ceil(250*N/sr);k<1500*N/sr;k++){const f=k*sr/N,x=69+12*Math.log2(f/440),d=x-Math.round(x);if(Math.abs(d)>.35)continue;const a=db?10**(sp[k]/20):sp[k];v[((Math.round(x)%12)+12)%12]+=Math.sqrt(a)*Math.exp(-d*d/.05)*(f<900?1:.6)}return unit(v)}
  function judge(c,pcs){const k=key(pcs),me=dot(c,tp([...new Set(pcs)]));let best=-1;for(const r of RIV){const kk=key(r);if(kk===k||r.every(x=>pcs.includes(x))||[...new Set(pcs)].every(x=>r.includes(x)))continue;best=Math.max(best,dot(c,tp(r)))}return{me,best,ok:me>.55&&me>best-.02}}
  // altura de uma nota só (autocorrelação), para o afinador e as escalas
  function pitch(t,sr){const n=4096,o=t.length-n;let r0=0;for(let i=0;i<n/2;i++)r0+=t[o+i]*t[o+i];if(r0<1e-7)return 0;const a=Math.floor(sr/1300),b=Math.ceil(sr/200),v=[];
    for(let l=a;l<=b;l++){let s=0,z=0;for(let i=0;i<n/2;i++){const x=t[o+i],y=t[o+i+l];s+=x*y;z+=x*x+y*y}v.push(z?2*s/z:0)}
    let mx=0;for(let i=1;i<v.length-1;i++)if(v[i]>v[i-1]&&v[i]>=v[i+1])mx=Math.max(mx,v[i]);if(mx<.8)return 0;for(let i=1;i<v.length-1;i++)if(v[i]>v[i-1]&&v[i]>=v[i+1]&&v[i]>mx*.93){const d=(v[i-1]-v[i+1])/(2*(v[i-1]-2*v[i]+v[i+1]));return sr/(a+i+d)}return 0}
  // medição fina: acha a nota e depois mede só a fundamental, comparando a fase dela em dois instantes (erro bem menor que 1 centésimo de semitom)
  let hw=null;
  function ph(t,o,n,f,sr){let a=0,b=0;const w=2*Math.PI*f/sr,c=Math.cos(w),s=Math.sin(w);let x=1,y=0;for(let i=0;i<n;i++){const v=t[o+i]*hw[i];a+=v*x;b-=v*y;const z=x*c-y*s;y=x*s+y*c;x=z}return[Math.atan2(b,a),Math.hypot(a,b)]}
  function fine(t,sr){let f=pitch(t,sr);if(!f)return 0;const H=2048,n=t.length-H;if(!hw||hw.length!==n)hw=Float32Array.from({length:n},(_,i)=>.5-.5*Math.cos(2*Math.PI*i/(n-1)));{const mg=x=>x>sr*.45?0:ph(t,0,n,x,sr)[1];for(const[c,k]of[[f/3,3],[f/2,2],[f,1]]){if(c<190)continue;if(k===1){let o=0,e=0;for(let h=1;h<7;h++)h%2?o+=mg(f*h):e+=mg(f*h);if(o<e*.13&&f<600)f*=2;break}const a=[1,2,3,4,5,6].map(h=>mg(c*h));let on1=0,off=0;a.forEach((v,i)=>(i+1)%k?off+=v:on1+=v);if(a[0]>.06*Math.max(...a)&&off>on1*.24){f=c;break}}}const f0=f;
    for(let k=0;k<2;k++){const[p,m]=ph(t,0,n,f,sr),[q,r]=ph(t,H,n,f,sr);if(m<1e-3||r<m*.15)return f0;let d=q-p-2*Math.PI*f*H/sr;d-=2*Math.PI*Math.round(d/(2*Math.PI));f+=d*sr/(2*Math.PI*H)}
    return Math.abs(1200*Math.log2(f/f0))<45?f:f0}
  // ouvido do afinador: procura no som a escadinha de harmônicos de uma corda de cavaquinho. Não depende do volume e tolera barulho e outras cordas vibrando
  const M=16384,re=new Float64Array(M),im=new Float64Array(M),mag=new Float64Array(M/2),pk=new Float64Array(M/2);let hn=null,co=null,si=null;
  function fft(){for(let i=1,j=0;i<M;i++){let b=M>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j){let x=re[i];re[i]=re[j];re[j]=x}}im.fill(0);
    for(let L=2;L<=M;L<<=1){const h=L>>1,st=M/L;for(let i=0;i<M;i+=L)for(let k=0;k<h;k++){const c=co[k*st],s=si[k*st],a=i+k,b=a+h,x=re[b]*c-im[b]*s,y=re[b]*s+im[b]*c;re[b]=re[a]-x;im[b]=im[a]-y;re[a]+=x;im[a]+=y}}}
  function corda(t,sr,lo=185,hi=860){
    if(!hn){hn=Float64Array.from({length:N},(_,i)=>.5-.5*Math.cos(2*Math.PI*i/(N-1)));co=new Float64Array(M/2);si=new Float64Array(M/2);for(let i=0;i<M/2;i++){co[i]=Math.cos(2*Math.PI*i/M);si[i]=-Math.sin(2*Math.PI*i/M)}}
    re.fill(0);for(let i=0;i<N;i++)re[i]=t[i]*hn[i];fft();
    const B=sr/M,a=Math.floor(150/B),z=Math.min(M/2-2,Math.ceil(5400/B));for(let k=a-2;k<=z+1;k++)mag[k]=Math.hypot(re[k],im[k]);
    // chão de ruído por faixa: mediana da vizinhança
    pk.fill(0);const W=Math.round(260/B);let top=0;const fl=[];for(let c=a;c<=z;c+=W){const q=Array.from(mag.subarray(c,Math.min(z,c+W))).sort((x,y)=>x-y);fl.push(q[q.length>>1]||1e-12)}
    const ps=[];for(let k=a;k<=z;k++){const m=mag[k];if(m>mag[k-1]&&m>=mag[k+1]&&m>mag[k-2]&&m>=mag[k+2]){const n=fl[Math.min(fl.length-1,Math.floor((k-a)/W))],r=m/n;if(r>4){const A=Math.log(mag[k-1]+1e-12),C=Math.log(mag[k+1]+1e-12),D=Math.log(m+1e-12),d=(A-C)/(2*(A-2*D+C));ps.push({f:(k+d)*B,m,r});top=Math.max(top,m)}}}
    if(!ps.length)return 0;const P=ps.filter(x=>x.m>top*.012);
    const em=(f,h)=>{let b=null;const tol=f*h*(.011+.0006*h);for(const x of P)if(Math.abs(x.f-f*h)<tol&&(!b||x.m>b.m))b=x;return b};
    let bs=0,bf=0,bh=null;const vis=new Set();
    for(const x of P)for(let d=1;d<5;d++){const f=x.f/d;if(f<lo||f>hi)continue;const key=Math.round(120*Math.log2(f));if(vis.has(key))continue;vis.add(key);
      const H=[];let s=0,odd=0,ev=0;for(let h=1;h<=7;h++){const e=f*h<5200?em(f,h):null;H.push(e);if(e){const v=Math.sqrt(e.m/top)*.86**(h-1);s+=v;if(h%2)odd+=v;else ev+=v}}
      if(!H[0]&&!(H[1]&&H[2]))continue;if(!H[0])s*=.72;                       // sem a nota de base só vale se as outras estiverem lá
      if(odd<ev*.42)s*=.6;                                                      // só os pares: é a oitava de cima
      let mid=0;for(let h=1;h<4;h++){const e=em(f,h+.5);if(e)mid+=Math.sqrt(e.m/top)*.86**(h-1)}s-=mid*.55;   // harmônicos no meio: é a oitava de baixo
      if(s>bs){bs=s;bf=f;bh=H}}
    if(!bf||bs<.62)return 0;const n=bh.filter(Boolean).length,g=Math.max(...bh.filter(Boolean).map(e=>e.r));if(n<2&&g<14)return 0;
    // altura fina: média dos primeiros harmônicos, cada um pesando pela força
    let w=0,q=0;for(let h=1;h<=3;h++){const e=bh[h-1];if(!e)continue;const v=Math.min(e.r,60)*(h===1?2:1)*Math.sqrt(e.m/top);w+=v;q+=v*Math.log2(e.f/h)}return w?2**(q/w):bf}
  // segue uma corda por vez. Só troca quando há palhetada nova, para a corda vizinha vibrando não roubar a leitura. alvo = corda escolhida à mão
  function segue(OP){
    let i=-1,alvo=-1,H=[],V=[],low=1,tOn=-9e9,last=-9e9,val=null,fe=0;
    const perto=m=>{let b=0;OP.forEach((o,k)=>{if(Math.abs(o-m)<Math.abs(OP[b]-m))b=k});return b},hz=m=>440*2**((m-69)/12),zera=()=>{H=[];V=[];val=null};
    return{alvo(k){alvo=k;i=k;zera();last=-9e9},
      passo(t,sr,n){
        let e=0;for(let k=N-1536;k<N;k++)e+=t[k]*t[k];e=Math.sqrt(e/1536);fe=fe?fe*.5+e*.5:e;
        if(fe>low*1.45&&n-tOn>260){tOn=n;V=[];low=fe}low=Math.min(Math.max(fe,1e-6),low*1.025);
        const novo=n-tOn;if(novo<100)return{i,c:val,on:n-last<1500,velho:n-last};
        const faixa=k=>corda(t,sr,hz(OP[k]-4.5),hz(OP[k]+4.5));let f=alvo>=0?faixa(alvo):corda(t,sr),m=f?69+12*Math.log2(f/440):0;
        if(alvo<0&&i>=0&&(!m||perto(m)!==i)){const g=faixa(i),x=g?69+12*Math.log2(g/440):0;
          if(m){const ult=V[V.length-1];if(ult!=null&&Math.abs(ult-m)>.3)V=[];V.push(m);if(V.length>=(novo<1000?3:n-last>1200?5:16)){i=perto(m);H=V.slice(-3);V=[];val=null;last=n;m=H[H.length-1]}else m=novo>1000&&x&&val!=null&&Math.abs(x-OP[i]-val/100)<.5?x:0}
          else m=x&&val!=null&&Math.abs(x-OP[i]-val/100)<.5?x:0}
        else if(alvo<0&&i<0&&m){const ult=V[V.length-1];if(ult!=null&&Math.abs(ult-m)>.25)V=[];V.push(m);if(V.length>=3){i=perto(m);H=V.slice();V=[];val=null}else m=0}
        else if(m)V=[];
        if(m){const ref=H.length?H[H.length-1]:m;if(Math.abs(m-ref)>.8)H=[];H.push(m);if(H.length>5)H.shift();if(H.length>=2){const z=H.slice().sort((x,y)=>x-y),md=z.length%2?z[z.length>>1]:(z[z.length/2-1]+z[z.length/2])/2,c=(md-OP[i])*100;val=val==null||Math.abs(c-val)>45?c:val+(c-val)*.4;last=n}}
        return{i,c:val,on:n-last<1500,velho:n-last}}}}
  let tn=null,nt=null,sg=null;
  function tick(){
    if(!m)return;const{an,t,s,sr}=m;an.getFloatTimeDomainData(t);if(sg){if(performance.now()>mute)sg.f(sg.S.passo(t,sr,performance.now()));return}let e=0;for(let i=t.length-2048;i<t.length;i++)e+=t[i]*t[i];e=Math.sqrt(e/2048);
    floor=e<floor?floor*.8+e*.2:floor*1.002;low=Math.min(low*1.04,e);if(e>Math.max(.0009,low*1.5))armed=armed||performance.now()>m.free;
    if(tn){if(performance.now()<mute){tn(-1);return}tn(e>.0003?corda(t,sr,185,1400):0,e);return}
    if(nt!=null){if(performance.now()<mute||!armed||e<Math.max(.0006,floor*1.25)){run=0;return}const f=corda(t,sr,185,1400),d=f?69+12*Math.log2(f/440)-nt:9;run=Math.abs(d)<.45?run+1:Math.max(0,run-1);if(run>=3){run=0;armed=false;low=e;m.free=performance.now()+300;cb&&cb()}return}
    if(!want||performance.now()<mute||!armed||e<Math.max(.002,floor*2)){run=0;return}
    an.getFloatFrequencyData(s);const j=judge(chroma(s,sr,1),want);run=j.ok?run+1:Math.max(0,run-1);
    if(run>=4){run=0;armed=false;low=e;m.free=performance.now()+350;cb&&cb()}
  }
  return{judge,chroma,on:()=>!!m,
    async start(){if(m)return;const st=await navigator.mediaDevices.getUserMedia({audio:{echoCancellation:false,noiseSuppression:false,autoGainControl:false}}),c=new(window.AudioContext||window.webkitAudioContext)();await c.resume();
      const an=c.createAnalyser();an.fftSize=N;an.smoothingTimeConstant=0;c.createMediaStreamSource(st).connect(an);m={st,c,an,t:new Float32Array(N),s:new Float32Array(N/2),sr:c.sampleRate,free:0};m.tm=setInterval(tick,50)},
    stop(){sg=null;if(!m)return;const x=m;m=null;want=null;tn=null;nt=null;clearInterval(x.tm);x.st.getTracks().forEach(t=>t.stop());x.c.close().catch(()=>{})},
    wait(pcs,f){sg=null;want=pcs;nt=null;tn=null;cb=f;run=0},note(n,f){sg=null;nt=n;want=null;tn=null;cb=f;run=0},tune(f){sg=null;tn=f;nt=null;want=null},pitch,fine,corda,segue,seguir(S,f){want=null;nt=null;tn=null;sg=f?{S,f}:null},quiet(ms){mute=performance.now()+ms}};
})();
