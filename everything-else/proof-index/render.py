#!/usr/bin/env python3
"""Build a static proof-term index for the 602-module integer abc project."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
DIGEST = "8022106061501aa6b451c8dfbee963427c49f75f52bd1186d4878c624b9656fd"
GRAPH = "613d14ff68e918edb13d9e6cb3182318c10839cbffa127c4c0584e2555b7def1"
PROJECT = "https://github.com/mlenarciak/abc/blob/a7dac10c433cac0fc93f686d18d68382ac0fea0b/lean/"
OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"

def json_script(obj):
    s=json.dumps(obj,ensure_ascii=False,separators=(",",":"))
    for c in "<>&\u2028\u2029":
        s=s.replace(c, f"\\u{ord(c):04x}")
    return s

def render(root, trace, output):
    root,trace,output=map(Path,(root,trace,output))
    manifest=(root/"sources.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest()!=DIGEST:
        raise ValueError("Unexpected project manifest")
    manifest=json.loads(manifest)
    if len(manifest)!=602:
        raise ValueError("Unexpected file count")
    source={}
    for m,d in sorted(manifest.items()):
        data=((root if m=="IntegerABC" else root/"Proof")/(m.replace(".","/")+".lean")).read_bytes()
        if hashlib.sha256(data).hexdigest()!=d:
            raise ValueError("Source digest failure for "+m)
        source[m]=data.decode("utf-8")
    raw_graph=gzip.decompress(trace.read_bytes())
    if hashlib.sha256(raw_graph).hexdigest()!=GRAPH:
        raise ValueError("Unexpected declaration graph")
    graph=json.loads(raw_graph.decode("utf-8"))
    if graph.get("columns")!=["name","module","kind","lines","in_project","root_memberships","dependencies"]:
        raise ValueError("Unexpected graph schema")
    roots=graph["roots"]
    raw=graph["declarations"]
    modules=sorted(set(manifest)|{v[1] for v in raw})
    byname={v[0]:i for i,v in enumerate(raw)}
    modidx={m:i for i,m in enumerate(modules)}
    rows=[]
    for name,module,kind,lines,project,tags,edges in raw:
        if project!=(module in manifest):
            raise ValueError("Unexpected module "+module)
        if kind=="axiom" and project:
            raise ValueError("Unexpanded source proof "+name)
        if not project and edges:
            raise ValueError("External frontier was expanded")
        if any(not 0<=e<len(raw) for e in edges):
            raise ValueError("Malformed references "+name)
        rows.append([name,modidx[module],kind,lines,tags,edges])
    if len(roots)!=4 or len(rows)!=21885 or len(byname)!=len(rows):
        raise ValueError("Unexpected endpoints or declaration count")
    for n,key in enumerate(roots):
        seen={byname[key]}
        todo=[byname[key]]
        while todo:
            for d in rows[todo.pop()][5]:
                if d not in seen:
                    seen.add(d)
                    todo.append(d)
        if seen!={i for i,row in enumerate(rows) if str(n+1) in row[4]}:
            raise ValueError("Inconsistent memberships for "+key)
    license_text=(root/"LICENSE-openai").read_text(encoding="utf-8")
    payload=dict(roots=[byname[k] for k in roots],modules=modules,
        project=[modidx[m] for m in sorted(manifest)],decls=rows,
        source=[source.get(m) for m in modules],
        revision=OAI,manifest=DIGEST,license=license_text,
        prefix=PROJECT)
    template=(HERE/"template.html").read_text(encoding="utf-8")
    if template.count("@@DATA@@")!=1:
        raise ValueError("Expected one template substitution")
    html=template.replace("@@DATA@@",json_script(payload))
    if re.search(r"/(?:root|home|tmp)/",html):
        raise ValueError("Local path in output")
    with output.open("x", encoding="utf-8", newline="\n") as out:
        out.write(html)
    print(output.name,len(html.encode("utf-8")),"bytes")
    print("sha256",hashlib.sha256(output.read_bytes()).hexdigest())

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project",type=Path,default=HERE.parents[1]/"lean",
                        help="directory containing IntegerABC.lean and sources.json")
    parser.add_argument("--graph",type=Path,default=HERE/"integer-declarations.json.gz")
    parser.add_argument("--out",type=Path,required=True,help="new local HTML file")
    args=parser.parse_args()
    render(args.project,args.graph,args.out)

if __name__=="__main__":
    main()
