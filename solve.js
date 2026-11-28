// Optional exact fallback for long high-edit texts where sparse Hunt/Szymanski
// has too many scalar pairs but one or more dense equal-line rectangles are
// disjoint from all other matches in each coordinate. No code is cached.
function runSparse(a,b,n,m,ax=0,bx=0,limit=180000){
  const registry=new Map(),prev=new Int32Array(m);
  // A record tracks whether that label occupies exactly one contiguous run.
  for(let j=0;j<m;j++){
    const k=b[bx+j];let r=registry.get(k);
    if(!r){r={b0:j,be:j,bc:1,a0:-1,ae:-1,ac:0,w:0};registry.set(k,r);}
    else{prev[j]=r.be+1;r.be=j;r.bc++;}
  }
  for(let i=0;i<n;i++){
    const r=registry.get(a[ax+i]);if(!r)continue;
    if(!r.ac)r.a0=i;r.ae=i;r.ac++;
  }
  let R=0,compacted=0;
  for(const r of registry.values()){
    const {a0,ae,ac,b0,be,bc}=r;if(!ac)continue;
    if(ac+bc>2 && ae-a0+1===ac && be-b0+1===bc){r.w=Math.min(ac,bc);R++;compacted++;}
    else R+=ac*bc;
    if(R>limit)return null;
  }
  if(!compacted)return null;
  const dx=new Int32Array(R),dy=new Int32Array(R),link=new Int32Array(R);
  const bucket=new Int32Array(Math.min(n,m)+1),fen=new Int32Array(m+1);
  let node=0,L=0;
  function add(i,j,w){
    // External matches lie entirely outside a collapsed rectangle in both axes.
    // For rank p before it, its missing-old and missing-new budgets are i-p,j-p.
    // At those minimum budgets ALL w matches are possible. Its terminal rank p+w
    // dominates every scalar pair in the rectangle for every frontier query.
    let p=0;
    for(let y=j;y;y-=y&-y)if(fen[y]>p)p=fen[y];
    const rank=p+w;dx[node]=i-p;dy[node]=j-p;link[node]=bucket[rank];bucket[rank]=++node;
    if(rank>L)L=rank;
    for(let y=j+1;y<=m;y+=y&-y){if(fen[y]>=rank)break;fen[y]=rank;}
  }
  for(let i=0;i<n;i++){
    const r=registry.get(a[ax+i]);if(!r)continue;
    if(r.w){add(i,r.b0,r.w);i=r.ae;continue;}
    // Descending new indices preserve strict increase in both indices.
    for(let t=r.be+1;t;t=prev[t-1])add(i,t-1,1);
  }
  let u=n-L,v=m-L,dl=L,il=L,dp=bucket[L],ip=dp;
  const out=new Int32Array(2*(u+v));
  while(u||v){
    if(u)while(dl){if(!dp){dp=bucket[--dl];continue;}const i=dp-1;if(dx[i]<u&&dy[i]<=v)break;dp=link[i];}
    if(v)while(il){if(!ip){ip=bucket[--il];continue;}const i=ip-1;if(dx[i]<=u&&dy[i]<v)break;ip=link[i];}
    const k=(u+v-1)*2;
    if(u&&(!v||dl>=il)){u--;out[k]=~(u+dl);out[k+1]=v+dl;}
    else{v--;out[k]=u+il;out[k+1]=v+il;}
  }
  return out;
}
// Exact canonical recovery in a dense, high-edit scoring rectangle. Per-input,
// bounded allocations; returns null if the caller's byte limit is exceeded.
function bitPath(A,B,n,m,ax=0,bx=0,maxBytes=240*1024*1024) {
  const W=Math.ceil(m/32),G=(W>>>3)+1;
  const bytes=(n+1)*(4*W+4*G)+m*12+W*4*40;
  if(bytes>maxBytes || !n || !m)return null;
  const by=new Map();
  for(let j=0;j<m;j++){
    const k=B[bx+j];let o=by.get(k);if(!o)by.set(k,o={p:[],mask:null});
    o.p.push(j);
  }
  // Frequent symbols get dense masks. Each sparse symbol can be installed
  // into scratch in <= W writes per row. Total dense masks is about 32.
  for(const v of by.values())if(v.p.length>W){
    const d=v.mask=new Uint32Array(W);
    for(const j of v.p)d[j>>>5]|=1<<(j&31);
  }
  const bit=new Uint32Array((n+1)*W),offset=new Uint32Array((n+1)*G),scratch=new Uint32Array(W),empty=new Uint32Array(W);
  function pop(x){x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);x=(x+(x>>>4))&0x0f0f0f0f;return Math.imul(x,0x01010101)>>>24;}
  let L=0;
  for(let i=0;i<n;i++){
    const o=by.get(A[ax+i]),mask=o?(o.mask||scratch):empty;
    if(o && !o.mask)for(const j of o.p)mask[j>>>5]|=1<<(j&31);
    const prev=i*W,cur=prev+W,base=(i+1)*G;let carry=1,borrow=0,cnt=0;
    for(let w=0;w<W;w++){
      if(!(w&7))offset[base+(w>>>3)]=cnt;
      const v=bit[prev+w],x=(v|mask[w])>>>0,y=((v<<1)|carry)>>>0;
      carry=v>>>31;const d=x-y-borrow;borrow=+(d<0);
      const a=x&~d;bit[cur+w]=a;cnt+=pop(a);
    }
    if(!(W&7))offset[base+(W>>>3)]=cnt;
    if(o && !o.mask)for(const j of o.p)mask[j>>>5]=0;
    L=cnt;
  }
  function rank(i,j){
    const base=i*W,full=j>>>5,g=full>>>3,rem=j&31;let cnt=offset[i*G+g];
    for(let w=g<<3;w<full;w++)cnt+=pop(bit[base+w]);
    if(rem){const m=(1<<rem)-1;cnt+=pop(bit[base+full]&m);}
    return cnt;
  }
  let u=n-L,v=m-L,dl=L,il=L;
  const edits=new Int32Array(2*(u+v));
  while(u||v){
    if(u)while(dl){const h=rank(u-1+dl,v+dl);if(h>=dl)break;dl=h;}
    if(v)while(il){const h=rank(u+il,v-1+il);if(h>=il)break;il=h;}
    const at=2*(u+v-1);
    if(u&&(!v||dl>=il)){u--;edits[at]=~(u+dl);edits[at+1]=v+dl;}
    else{v--;edits[at]=u+il;edits[at+1]=v+il;}
  }
  return edits;
}
// Exact sparse Myers recovery. Use comparable numeric IDs or actual lines.
// ax,bx are starts; n,m are lengths. null means the match budget asks for
// the dense-wavefront solver. The two monotone scans are always per call.
function sparsePath(a,b,n,m,ax,bx,cap=180000) {
  const by=new Map(),back=new Int32Array(m);
  for(let j=0;j<m;j++){
    const id=b[bx+j],s=by.get(id);
    if(s){back[j]=s.end;s.end=j+1;s.count++;}
    else by.set(id,{end:j+1,count:1});
  }
  let R=0;
  for(let i=0;i<n;i++){
    const s=by.get(a[ax+i]);if(s){R+=s.count;if(R>cap)return null;}
  }
  const dx=new Int32Array(R),dy=new Int32Array(R),link=new Int32Array(R);
  const tail=new Int32Array(Math.min(n,m)),bucket=new Int32Array(tail.length+1);
  let L=0,r=0;
  for(let i=0;i<n;i++){
    const s=by.get(a[ax+i]);if(!s)continue;
    // Descending new coordinates ensure one LIS cannot consume an old line twice.
    for(let node=s.end;node;node=back[node-1]){
      const j=node-1;
      let h=L;
      if(L && j<=tail[L-1]){
        let lo=0,hi=L-1;while(lo<hi){const mid=(lo+hi)>>>1;if(tail[mid]<j)lo=mid+1;else hi=mid;}h=lo;
      }
      tail[h]=j;if(h===L)L++;
      dx[r]=i-h;dy[r]=j-h;link[r]=bucket[h+1];bucket[h+1]=++r;
    }
  }
  let u=n-L,v=m-L,dl=L,il=L,dp=bucket[L],ip=dp;
  const e=new Int32Array(2*(u+v));
  while(u||v) {
    if(u){while(dl){
      if(!dp){dp=bucket[--dl];continue;}
      const p=dp-1;if(dx[p]<u && dy[p]<=v)break;
      dp=link[p];
    }}
    if(v){while(il){
      if(!ip){ip=bucket[--il];continue;}
      const p=ip-1;if(dx[p]<=u && dy[p]<v)break;
      ip=link[p];
    }}
    const at=(u+v-1)*2;
    if(u && (!v || dl>=il)){
      u--;e[at]=~(u+dl);e[at+1]=v+dl;
    }else{
      v--;e[at]=u+il;e[at+1]=v+il;
    }
  }
  return e;
}
function path(a,b,n,m,ax,bx,budget=n+m) {
  const history = [new Int32Array(1)];
  let d=0,jFound=0;
  scan: for (d=1; d<=budget; d++) {
    const before=history[d-1], row=new Int32Array(d+1);
    history.push(row);
    for (let j=0,k=-d;j<=d;j++,k+=2) {
      const u=j>0 ? before[j-1] : -1, v=j<d ? before[j] : -1;
      let x=u>=0 && u<n ? u+1 : -1;
      if(v>=0 && v-k<=m && v>x) x=v;
      if(x>=0) {
        let y=x-k;
        while(x<n && y<m && a[x+ax]===b[y+bx]) { x++; y++; }
        if (x===n && y===m) {jFound=j; break scan;}
      }
      row[j]=x;
    }
  }
  if(d>budget)return null;
  const edits = new Int32Array(d*2);
  let j=jFound;
  for (;d>0;d--) {
    const r=history[d-1], k=2*j-d;
    const u=j>0 ? r[j-1] : -1, v=j<d ? r[j] : -1;
    if(u>=0 && u<n && (v<0 || v-k>m || u+1>=v)) {
      edits[2*d-2]=~u; edits[2*d-1]=u-k+1; j--;
    } else {
      edits[2*d-2]=v; edits[2*d-1]=v-k-1;
    }
  }
  return edits;
}

function longPath(a,b,n,m,ax,bx) {
  const step=Math.max(8,Math.ceil(Math.sqrt(n+m)));
  const checkpoints=[];
  let row=new Int32Array(1), d=0, jFound=-1;
  function next(before,d) {
    const lo=Math.max(0,d-m),hi=Math.min(d,n),lo0=Math.max(0,d-1-m);
    const out=new Int32Array(hi-lo+1);
    for(let j=lo,k=2*lo-d;j<=hi;j++,k+=2){
      const h=j-lo0;
      const u=h>0 && h<=before.length?before[h-1]:-1;
      const v=h>=0 && h<before.length?before[h]:-1;
      let x=u>=0 && u<n?u+1:-1;
      if(v>=0 && v-k<=m && v>x) x=v;
      if(x>=0){
        let y=x-k;
        while(x<n && y<m && a[x+ax]===b[y+bx]){x++;y++;}
        if(x===n && y===m)jFound=j;
      }
      out[j-lo]=x;
    }
    return out;
  }
  checkpoints[0]=row;
  while(jFound<0){d++;row=next(row,d); if(d%step===0)checkpoints[d/step]=row;}
  const edits=new Int32Array(2*d);
  let j=jFound;
  while(d>0){
    const base=Math.floor((d-1)/step)*step,rows=[checkpoints[base/step]];
    for(let i=base+1;i<d;i++)rows.push(next(rows[rows.length-1],i));
    while(d>base){
      const before=rows[d-base-1],k=2*j-d,h=j-Math.max(0,d-1-m);
      const u=h>0 && h<=before.length?before[h-1]:-1;
      const v=h>=0 && h<before.length?before[h]:-1;
      if(u>=0 && u<n && (v<0 || v-k>m || u+1>=v)){
        edits[2*d-2]=~u;edits[2*d-1]=u-k+1;j--;
      } else {edits[2*d-2]=v;edits[2*d-1]=v-k-1;}
      d--;
    }
  }
  return edits;
}


// The rolling dictionaries retain complete line strings and use exact equality on
// collisions. Hashes select candidate slots only.

function fallback(a,b,n,m){
  const t=new Map(),A=new Uint32Array(n),B=new Uint32Array(m),O=new Uint8Array(n+1),V=new Int32Array(n+1);
  for(let i=0;i<n;i++){
    let id=t.get(a[i]);if(id===undefined){id=i+1;t.set(a[i],id);O[id]=1;}else O[id]=0;
    A[i]=id;
  }
  for(let i=0;i<m;i++){const id=t.get(b[i]);if(id!==undefined){B[i]=id;V[id]=V[id]===0?i+1:-1;}}
  return [A,B,O,V];
}
// A prior matching position predicts a run. Whole raw UTF-16 ranges with aligned
// newline endpoints certify exact equality. On a miss, an exact case-local
// dictionary normalizes just the first line before attempting the next run.
function indexRaw(s,hint){
  let o=new Int32Array(Math.min(s.length+1,Math.max(16,hint))),n=0,p=0;
  while(p<s.length){
    let q=s.indexOf('\n',p)+1;if(!q)q=s.length;
    if(n+1===o.length){let v=new Int32Array(Math.min(s.length+1,o.length*2));v.set(o);o=v;}
    o[++n]=p=q;
  }
  return o.subarray(0,n+1);
}
function rawHash(s,p,q){
  const l=q-p;let h=Math.imul(l+((s.charCodeAt(p+(l>>1))<<7)^(s.charCodeAt(p+(l*3>>2))<<14)^(s.charCodeAt(p+(l>>2))<<21)),0x9e3779b1);return h^(h>>>16);
}
function normRaw(as,bs,a,b,n,m) {
  let c=32;while(c<n*2 && c<536870912)c*=2;
  const mask=c-1,slot=new Uint32Array(c),hashes=new Int32Array(n),A=new Uint32Array(n),B=new Uint32Array(m),O=new Uint8Array(n+1),V=new Int32Array(n+1);
  function fallbackRaw(){
    const xs=Array.from({length:n},(_,i)=>as.slice(a[i],a[i+1]));
    const ys=Array.from({length:m},(_,i)=>bs.slice(b[i],b[i+1]));
    return fallback(xs,ys,n,m);
  }
  for(let i=0;i<n;i++){
    const s=a[i],e=a[i+1],l=e-s,h=rawHash(as,s,e);hashes[i]=h;
    let at=h&mask,id=slot[at],probes=0;
    while(id){
      const q=id-1,p=a[q];if(hashes[q]===h && a[q+1]-p===l && as.startsWith(as.slice(p,p+l),s)){
        // A one-code-unit line's sampled hash includes that code unit.
        break;
      }
      if(++probes>40)return fallbackRaw();id=slot[at=(at+1)&mask];
    }
    if(id)O[id]=0;else {slot[at]=id=i+1;O[id]=1;}
    A[i]=id;
  }
  let i=0,next=0;
  while(i<m){
    let time=0;
    if(next<n){
      const oldPos=a[next],newPos=b[i],max=Math.min(n-next,m-i);
      if(max>=4&&a[next+4]-oldPos===b[i+4]-newPos&&as.startsWith(bs.slice(newPos,b[i+4]),oldPos))time=4;
      else if(max>=2&&a[next+2]-oldPos===b[i+2]-newPos&&as.startsWith(bs.slice(newPos,b[i+2]),oldPos))time=2;
      else if(a[next+1]-oldPos===b[i+1]-newPos&&as.startsWith(bs.slice(newPos,b[i+1]),oldPos))time=1;
      if(time){
        for(let j=0;j<time;j++){
          const id=A[next++];B[i]=id;V[id]=V[id]?-1:i+1;i++;
        }
        continue;
      }
    }
    const s=b[i],e=b[i+1],l=e-s,h=rawHash(bs,s,e);let at=h&mask,id=slot[at],probes=0;
    while(id){
      const q=id-1,p=a[q];if(hashes[q]===h && a[q+1]-p===l &&
                              as.startsWith(bs.slice(s,e),p))break;
      if(++probes>40)return fallbackRaw();id=slot[at=(at+1)&mask];
    }
    if(id){B[i]=id;V[id]=V[id]?-1:i+1;next=id;}i++;
  }
  return [A,B,O,V];
}
function changes(A,B,O,V,p,ae,be) {
  const result=[];
  let last;
  function add(o,b,del,ins) {
    if(last && last[0]+last[2]===o && last[1]+last[3]===b){last[2]+=del;last[3]+=ins;}
    else{last=[o,b,del,ins];result.push(last);}
  }
  function section(x,y,xe,ye) {
    while(x<xe && y<ye && A[x]===B[y]){x++;y++;}
    const n=xe-x,m=ye-y;if(!n||!m){if(n||m)add(x,y,n,m);return;}
    if(n===1){let i=y;while(i<ye && A[x]!==B[i])i++;if(i===ye){add(x,y,1,m);return;}if(i>y)add(x,y,0,i-y);if(i+1<ye)add(x+1,i+1,0,ye-i-1);return;}
    if(m===1){let i=x;while(i<xe && A[i]!==B[y])i++;if(i===xe){add(x,y,n,1);return;}if(i>x)add(x,y,i-x,0);if(i+1<xe)add(i+1,y+1,xe-i-1,0);return;}
    if(n+m>800){const present=new Set(A.subarray(x,xe));let i=y;while(i<ye && !present.has(B[i]))i++;if(i===ye){add(x,y,n,m);return;}}
    let es;
    if(n+m>512){
      if(Math.abs(n-m)<=32)es=path(A,B,n,m,x,y,32);
      if(!es && n+m>=768)es=sparsePath(A,B,n,m,x,y,Math.min(150000,Math.max(4096,12*(n+m))));
      if(!es && n+m>=2048)es=runSparse(A,B,n,m,x,y,Math.min(150000,Math.max(4096,12*(n+m))));
      if(!es && n+m>=2048 && (n+1)*Math.ceil(m/32)<48000000){
        const probe=Math.min(512,Math.max(32,Math.ceil(Math.sqrt(n*Math.ceil(m/32)))));
        if(probe>32 && Math.abs(n-m)<=probe)es=path(A,B,n,m,x,y,probe);
        if(!es)es=bitPath(A,B,n,m,x,y);
      }
      if(!es)es=longPath(A,B,n,m,x,y);
    }else es=path(A,B,n,m,x,y);
    for(let i=0;i<es.length;i+=2){const t=es[i];if(t<0)add(x+(~t),y+es[i+1],1,0);else add(x+t,y+es[i+1],0,1);}
  }
  const n=ae-p,m=be-p;
  if(Math.min(n,m)<5){section(p,p,ae,be);return result;}
  const ex=new Int32Array(n),ey=new Int32Array(n),pred=new Int32Array(n);
  let L=0;
  for(let x=p;x<ae;x++){
    const id=A[x];if(O[id]<=0 || V[id]<=0)continue;
    const y=V[id]-1;if(y<p||y>=be)continue;
    let j=L;
    if(L&&y<=ey[L-1]){let lo=0,hi=L-1;while(lo<hi){const mid=(lo+hi)>>>1;if(ey[mid]<y)lo=mid+1;else hi=mid;}j=lo;}
    pred[x-p]=j?ex[j-1]:-1;
    ex[j]=x;ey[j]=y;if(j===L)L++;
  }
  if(!L){section(p,p,ae,be);return result;}
  // Recycle ex to store the actual increasing sequence, then pred for guard ends.
  let x=ex[L-1];for(let j=L-1;j>=0;j--){ex[j]=x;x=pred[x-p];}
  const gx=ex,gy=ey,gz=pred,gaps=new Int32Array(L+1),left=new Int32Array(L);
  const strength=new Int32Array(L);
  let nr=0;for(let i=0;i<L;){
    const x=ex[i],y=V[A[x]]-1,diag=x-y;let j=i+1,z=x;
    for(;j<L;j++){
      const nx=ex[j],ny=V[A[nx]]-1;if(nx-ny!==diag)break;
      let k=z+1;while(k<nx&&A[k]===B[k-diag])k++;if(k<nx)break;
      z=nx;
    }
    gx[nr]=x;gy[nr]=y;gz[nr]=z-x+1;strength[nr]=2*(j-i);nr++;i=j;
  }
  let dx=p,dy=p;
  for(let i=0;i<=nr;i++){
    let tx=i<nr?gx[i]:ae,ty=i<nr?gy[i]:be;const x=tx,y=ty;
    while(dx<tx&&dy<ty&&A[dx]===B[dy]){dx++;dy++;}
    while(dx<tx&&dy<ty&&A[tx-1]===B[ty-1]){tx--;ty--;}
    gaps[i]=tx-dx+ty-dy;if(i<nr){dx=x+gz[i];dy=y+gz[i];}
  }
  let debt=0;for(let i=0;i<nr;i++){left[i]=debt;debt=Math.min(0,debt+strength[i]-gaps[i]);}
  debt=0;for(let i=nr-1;i>=0;i--){const w=strength[i];if(w+left[i]+debt-gaps[i]-gaps[i+1]<=0)gz[i]=0;debt=Math.min(0,debt+w-gaps[i+1]);}
  dx=p;dy=p;for(let i=0;i<nr;i++){const l=gz[i];if(l){section(dx,dy,gx[i],gy[i]);dx=gx[i]+l;dy=gy[i]+l;}}
  section(dx,dy,ae,be);return result;
}
function patchRaw(A,B,a,b,ch){const n=a.length-1,m=b.length-1;let body='';let chunks=0,del=0,ins=0;
  const bareA=n>0&&A.charCodeAt(A.length-1)!==10?n-1:-1,bareB=m>0&&B.charCodeAt(B.length-1)!==10?m-1:-1;
  function lines(s,offset,bare,p,len,op){for(let oi=p,end=p+len;oi<end;oi++)body+=op+s.slice(offset[oi],offset[oi+1])+(oi===bare?'\n%\n':'');}
  for(let i=0;i<ch.length;){
    const from=i,first=ch[i];let last=first;
    del+=last[2];ins+=last[3];i++;
    while(i<ch.length&&ch[i][0]-last[0]-last[2]<=6){last=ch[i++];del+=last[2];ins+=last[3];}
    const before=Math.min(3,first[0]),after=Math.min(3,n-last[0]-last[2]);
    const os=first[0]-before,ns=first[1]-before,oe=last[0]+last[2]+after,ne=last[1]+last[3]+after;
    chunks++;body+=`@ ${os+1} ${oe-os} ${ns+1} ${ne-ns}\n`;
    let at=os;
    for(let j=from;j<i;j++){
      const t=ch[j],o=t[0],p=t[1],d=t[2],e=t[3];
      lines(A,a,bareA,at,o-at,'=');lines(A,a,bareA,o,d,'-');lines(B,b,bareB,p,e,'+');at=o+d;
    }
    lines(A,a,bareA,at,oe-at,'=');
  }
  return `makefun-diff/1 old=${n} new=${m} hunks=${chunks} deleted=${del} inserted=${ins}\n`+body;
}

export function run(input){
  const as=input.old,bs=input.new;
  const ao=indexRaw(as,(as.length>>>4)+1), n=ao.length-1,bo=indexRaw(bs,n+1024), m=bo.length-1;
  if(!n||!m)return patchRaw(as,bs,ao,bo,n||m?[[0,0,n,m]]:[]);
  const [A,B,O,V]=normRaw(as,bs,ao,bo,n,m);
  let p=0,ae=n,be=m;while(p<ae&&p<be&&A[p]===B[p])p++;
  while(ae>p&&be>p&&A[ae-1]===B[be-1]){ae--;be--;}
  if(ae===p||be===p)return patchRaw(as,bs,ao,bo,ae===p&&be===p?[]:[[p,p,ae-p,be-p]]);
  return patchRaw(as,bs,ao,bo,changes(A,B,O,V,p,ae,be));
}
