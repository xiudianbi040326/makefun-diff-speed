// Independent implementation of the public makefun-diff/1 patch contract.
function lines(s) {
  const result = [];
  let i = 0, j;
  while ((j = s.indexOf("\n", i)) >= 0) {
    result.push(s.slice(i, j + 1));
    i = j + 1;
  }
  if (i < s.length) result.push(s.slice(i));
  return result;
}

// The row index j denotes deletions performed, so k=2*j-d. Each cell
// contains old-coordinate x after the maximal identical run or -1 (unreachable).
// Reading the preceding row on recovery also resolves every tie identically.
function path(a,b,n,m) {
  const history = [new Int32Array(1)];
  let d=0,jFound=0;
  scan: for (d=1; d<=n+m; d++) {
    const before=history[d-1], row=new Int32Array(d+1);
    history.push(row);
    for (let j=0,k=-d;j<=d;j++,k+=2) {
      const u=j>0 ? before[j-1] : -1, v=j<d ? before[j] : -1;
      let x=u>=0 && u<n ? u+1 : -1;
      if(v>=0 && v-k<=m && v>x) x=v;
      if(x>=0) {
        let y=x-k;
        while(x<n && y<m && a[x]===b[y]) { x++; y++; }
        if (x===n && y===m) {jFound=j; break scan;}
      }
      row[j]=x;
    }
  }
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

// Wider gaps can be adversarial (the path may contain thousands of edits).
// Keep one wavefront per slab, then replay each slab once in recovery.
// This bounds peak trace storage to O((D/B+B)*min(D,n,m)) old coordinates.
function longPath(a,b,n,m) {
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
        while(x<n && y<m && a[x]===b[y]){x++;y++;}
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

// A guard is a contiguous run of equal lines, each occurring exactly once
// on each side, at positions increasing along a single feasible alignment.
// In any LCS, keeping any one line in such a run extends to the entire run:
// every interior match can only be its unique counterpart. Skipping all w
// lines costs 2*w indels. A feasible alignment through the guards gives
// upper bounds for the gaps. Compare every consecutive interval of skipped
// guards with those gap bounds: strict domination certifies a mandatory
// matched run. Only certified guards become cuts; the rest are hints only.
function certified(a,b) {
  const n=a.length,m=b.length, seen=new Map(),place=new Int32Array(n);
  for(let i=0;i<n;i++){
    const text=a[i];
    const prior=seen.get(text);
    if(prior===undefined)seen.set(text,i);
    else if(prior>=0)seen.set(text,-1);
  }
  for(let i=0;i<m;i++){
    const text=b[i];
    const x=seen.get(text);if(x>=0)place[x]=place[x]===0?i+1:-1;
  }
  const ex=new Int32Array(n), ey=new Int32Array(n), pred=new Int32Array(n);
  let L=0;
  for(let x=0;x<n;x++) {
    const y=place[x]-1; if(y<0) continue;
    let j=L;
    if(L && y<ey[L-1]) {
      let lo=0,hi=L;
      while(lo<hi) {const mid=(lo+hi)>>>1;if(ey[mid]<y)lo=mid+1;else hi=mid;}
      j=lo;
    }
    pred[x]=j>0?ex[j-1]:-1;
    ex[j]=x;ey[j]=y;
    if(j===L)L++;
  }
  if(!L) return [];
  const anchors=new Int32Array(L);
  let position=ex[L-1];
  for(let j=L-1;j>=0;j--) {anchors[j]=position;position=pred[position];}
  const guards=[];
  for(let j=0;j<L;) {
    const x=anchors[j], y=place[x]-1;let len=1;
    while(j+len<L && anchors[j+len]===x+len && place[x+len]===y+len+1)len++;
    guards.push([x,y,len]); j+=len;
  }
  const nr=guards.length, gaps=new Int32Array(nr+1);
  let x=0,y=0;
  for(let i=0;i<=nr;i++) {
    let xe=i<nr?guards[i][0]:n, ye=i<nr?guards[i][1]:m;
    const nx=xe,ny=ye;
    while(x<xe && y<ye && a[x]===b[y]){x++;y++;}
    while(x<xe && y<ye && a[xe-1]===b[ye-1]){xe--;ye--;}
    gaps[i]=(xe-x)+(ye-y);
    if(i<nr){x=nx+guards[i][2];y=ny+guards[i][2];}
  }
  const left=new Int32Array(nr);
  let debt=0;
  for(let i=0;i<nr;i++) {left[i]=debt;debt=Math.min(0,debt+2*guards[i][2]-gaps[i]);}
  debt=0;
  for(let i=nr-1;i>=0;i--){
    const w=2*guards[i][2];
    if(w+left[i]+debt-gaps[i]-gaps[i+1]<=0)guards[i][2]=0;
    debt=Math.min(0,debt+w-gaps[i+1]);
  }
  return guards;
}

function changes(A,B,offset) {
  const result=[];
  let last;
  function add(o,p,del,ins) {
    o+=offset;p+=offset;
    if(last && last[0]+last[2]===o && last[1]+last[3]===p){
      last[2]+=del;last[3]+=ins;
    } else {last=[o,p,del,ins];result.push(last);}
  }
  function section(x,y,xe,ye) {
    while(x<xe && y<ye && A[x]===B[y]){x++;y++;}
    const n=xe-x,m=ye-y;
    if(!n || !m){if(n||m)add(x,y,n,m);return;}
    if(n===1){
      let i=y;while(i<ye && A[x]!==B[i])i++;
      if(i===ye){add(x,y,1,m);return;}
      if(i>y)add(x,y,0,i-y);
      if(i+1<ye)add(x+1,i+1,0,ye-i-1);return;
    }
    if(m===1){
      let i=x;while(i<xe && A[i]!==B[y])i++;
      if(i===xe){add(x,y,n,1);return;}
      if(i>x)add(x,y,i-x,0);
      if(i+1<xe)add(i+1,y+1,xe-i-1,0);return;
    }
    // With disjoint alphabets the entire rectangle is one change run.
    if(n+m>800) {
      const present=new Set(A.slice(x,xe));
      let i=y;while(i<ye && !present.has(B[i]))i++;
      if(i===ye){add(x,y,n,m);return;}
    }
    const solve=n+m>512?longPath:path;
    const es=solve(A.slice(x,xe),B.slice(y,ye),n,m);
    for(let i=0;i<es.length;i+=2) {
      const t=es[i];if(t<0)add(x+(~t),y+es[i+1],1,0);else add(x+t,y+es[i+1],0,1);
    }
  }
  const gs=(A.length>=5 && B.length>=5)?certified(A,B):[];
  let x=0,y=0;
  for(const g of gs)if(g[2]) {
    section(x,y,g[0],g[1]);
    x=g[0]+g[2];y=g[1]+g[2];
  }
  section(x,y,A.length,B.length);
  return result;
}

function mark(op,line) {
  return line.charCodeAt(line.length-1)===10 ? op+line : op+line+"\n%\n";
}

function patch(a,b,change) {
  const n=a.length,m=b.length,body=[];let chunks=0;
  let del=0, ins=0;
  for (let i=0; i<change.length;) {
    const from=i, first=change[i];
    let last=first;
    del+=last[2];ins+=last[3];i++;
    while (i<change.length && change[i][0]-last[0]-last[2]<=6) {
      last=change[i++];del+=last[2];ins+=last[3];
    }
    const left=Math.min(3,first[0]), right=Math.min(3,n-last[0]-last[2]);
    const os=first[0]-left,ns=first[1]-left,oe=last[0]+last[2]+right,ne=last[1]+last[3]+right;
    chunks++; body.push(`@ ${os+1} ${oe-os} ${ns+1} ${ne-ns}\n`);
    let at=os;
    for(let j=from;j<i;j++){
      const [o,p,d,e]=change[j];
      for(;at<o;at++) body.push(mark('=',a[at]));
      for(let q=0;q<d;q++) body.push(mark('-',a[o+q]));
      for(let q=0;q<e;q++) body.push(mark('+',b[p+q]));
      at=o+d;
    }
    for(;at<oe;at++) body.push(mark('=',a[at]));
  }
  return `makefun-diff/1 old=${n} new=${m} hunks=${chunks} deleted=${del} inserted=${ins}\n` + body.join('');
}

export function run(input) {
  if (!input || typeof input.old!=="string" || typeof input.new!=="string")
    throw new TypeError("makefun-diff: the input is { old, new }, two strings");
  const a=lines(input.old), b=lines(input.new);
  let p=0,ae=a.length,be=b.length;
  while(p<ae && p<be && a[p]===b[p]) p++;
  while(ae>p && be>p && a[ae-1]===b[be-1]) {ae--; be--;}
  const n=ae-p,m=be-p;
  if(!n || !m) return patch(a,b,n||m ? [[p,p,n,m]] : []);
  return patch(a,b,changes(a.slice(p,ae),b.slice(p,be),p));
}
