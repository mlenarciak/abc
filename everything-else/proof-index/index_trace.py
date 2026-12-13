#!/usr/bin/env python3
"""Condense the checked-environment dependency trace to auditable indices.

Usage: python3 -B index_trace.py <src> [roots.tsv] [integer]
"""
import gzip
import hashlib
import json
from pathlib import Path
import sys
from collections import defaultdict, Counter

if len(sys.argv)<2:
    raise SystemExit(__doc__)
SRC=Path(sys.argv[1])
TRACE=Path(sys.argv[2]) if len(sys.argv)>2 else Path("roots.tsv")
PREFIX=sys.argv[3] if len(sys.argv)>3 else "integer"
MANIFEST=(SRC/"sources.json").read_bytes()
if hashlib.sha256(MANIFEST).hexdigest() != "8022106061501aa6b451c8dfbee963427c49f75f52bd1186d4878c624b9656fd":
    raise ValueError("This index targets the 602-module graph")
MAN=json.loads(MANIFEST)
assert len(MAN)==602
if not __debug__:
    raise SystemExit("Run without -O so validation is enabled")
DATA={}
for k,v in MAN.items():
    raw=((SRC if k == 'IntegerABC' else SRC/'Proof')/(k.replace(".","/")+".lean")).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==v, k
    DATA[k]=raw.decode().splitlines()

D={}
edges=defaultdict(set)
for ln in TRACE.read_text().splitlines():
    l=ln.split("\t")
    if l[0]=="edge": edges[l[1]].add(l[2])
    else:
        module,key,kind,lines=l
        assert key not in D, key
        D[key]=(module,kind,lines)
        if module in MAN and lines!="-":
            start,end=map(int,lines.split("-"))
            assert 0<start<=end<=1+len(DATA[module]), (key,start,end)
unknown=set(edges)-set(D)
unknown.update({x for t in edges.values() for x in t if x not in D})
assert not unknown,unknown
project={n for n,(m,k,_) in D.items() if m in MAN}
ext=D.keys()-project
assert not (set(edges)-project)
assert not {n for n in project if D[n][1]=='axiom'}
assert not {n for n in ext if D[n][0].split('.')[0] not in {"Lean","Init","Mathlib","Std","Qq","Batteries","Aesop","Plausible","ImportGraph","ProofWidgets","LeanSearchClient"}}

roots = ["IntegerABC.integer_abc","IntegerABC.classicalABCInt","IntegerABC.integer_abc_power","ABCHeight.Direct.positive"]

def reach(n):
    assert n in D,n
    stack=[n]
    seen={n}
    while stack:
        for i in edges[stack.pop()]:
            if i not in seen:
                seen.add(i)
                stack.append(i)
    return seen

targets=[reach(r) for r in roots]
allseen=set().union(*targets)
assert allseen == D.keys()
def stats(seen):
    rows=project & seen
    frontier=seen-rows
    return (len({D[n][0] for n in rows}),len(rows),sum(D[n][1]=="theorem" for n in rows),
            sum(D[n][1]=="theorem" and D[n][2]!="-" for n in rows),len(frontier),
            sum(D[n][1]=="theorem" for n in frontier))
with open(PREFIX+"-totals.tsv","w") as f:
    print("statement","modules","declarations","theorem_infos","located_theorem_infos",
          "library_declarations","library_theorem_infos",sep="\t",file=f)
    for r,t in zip(roots+["UNION"],targets+[allseen]):
        print(r,*stats(t),sep="\t",file=f)
print(Path(PREFIX+"-totals.tsv").read_text())
print("External roots", Counter(D[n][0].split('.')[0] for n in ext))
def sortkey(n):
    module,kind,lines=D[n]
    loc=int(lines.split("-")[0]) if lines!="-" else 0
    return (module,loc,n)
names=sorted(project,key=sortkey)+sorted(ext,key=sortkey)
ids={n:j for j,n in enumerate(names)}
def tag(n):
    return "".join(str(j+1) for j,t in enumerate(targets) if n in t)
with open(PREFIX+"-theorems.tsv","w") as f:
    print("in_project","module","lines","declaration","roots","index",sep="\t",file=f)
    for n in names:
        module,kind,lines=D[n]
        if kind=="theorem":
            print(int(n in project),module,lines,n,tag(n),ids[n],sep="\t",file=f)
with open(PREFIX+"-modules.tsv","w") as f:
    print("module","declarations","theorem_infos","roots",sep="\t",file=f)
    grouped=defaultdict(set)
    for n in project:
        grouped[D[n][0]].add(n)
    for m in sorted(set(MAN)|set(grouped)):
        decls=grouped[m]
        used="".join(str(j+1) for j,t in enumerate(targets) if t & decls)
        print(m,len(decls),sum(D[n][1]=='theorem' for n in decls),used,sep="\t",file=f)
data=dict(roots=roots,columns=["name","module","kind","lines","in_project","root_memberships","dependencies"],
  declarations=[[n,*D[n],n in project,tag(n),sorted(ids[j] for j in edges[n])] for n in names])
Path(PREFIX+"-declarations.json.gz").write_bytes(
    gzip.compress(json.dumps(data,ensure_ascii=False,separators=(",",":")).encode(),mtime=0))
