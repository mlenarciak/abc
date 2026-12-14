// Compare the calculator with exhaustive binomial tests, using Node.js.
import { readFileSync } from "node:fs";
import { runInNewContext } from "node:vm";
import assert from "node:assert/strict";

const html = readFileSync(new URL("witt-degrees.html", import.meta.url), "utf8");
const body = html.slice(html.indexOf("const max ="), html.indexOf("function parameters()"));
const { setting, solve } = runInNewContext(body + "\n({setting,solve})");
let steps = 0;
// Compute J independently. Enumerate j and use the exact binomial coefficient.
// None of the digit selection or binary search code enters the reference calculation.
function reference(p,h,N) {
  let J=0n, binomial=1n;
  for (let j=0n; j<=N; j++) {
    let count=0n;
    for (let a=0n; a<h; a++) count+=p*j - (p*j)%(p**a);
    if (count>=p**h) break;
    if (binomial%p!==0n) J=j;
    binomial=binomial*(N-j)/(j+1n);
  }
  return J;
}
for (const p of [2n,3n,5n,7n,11n,13n]) {
  for (let h=1n; h<=10n && p**h<=5000n; h++) {
    const env=setting(p,h), H=p**(h-1n);
    for(const k of [1n,2n,5n]) {
      for(const r of new Set([0n,p-1n])) {
        const first=r+p*H*k;
        assert.equal(solve(env,k,r,first-1n).exact,undefined);
        for(let offset=0n;offset<72n;offset++) {
          const n=first+p*offset+offset%p;
          const N=(n-r)/p;
          const J=reference(p,h,N);
          const out=solve(env,k,r,n);
          assert.equal(out.J,J);
          const bound=(h+2n)*H*k+J;
          assert.equal(out.exact,r+p*(bound-N>=H*k?bound-N:H*k));
          assert(out.exact>=out.simple);
          assert(solve(env,k,r,out.exact).exact<=n);
          if(out.exact>first) assert(solve(env,k,r,out.exact-1n).exact>n);
          steps++;
        }
      }
    }
  }
}
for(const [p,h,n,m] of [[2n,9n,592n,5104n],[3n,8n,7614n,58806n],[13n,4n,36335n,142298n]]) {
  const out=solve(setting(p,h),1n,0n,n);
  assert.equal(out.J,reference(p,h,n/p));
  assert.equal(out.exact,m);
}
console.log("PASS",steps,"binomial and reverse-minimum checks and three published examples");
