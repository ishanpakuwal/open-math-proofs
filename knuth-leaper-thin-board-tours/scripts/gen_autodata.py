"""Writes lean/KnuthLeaper/AutoData.lean (balanced search trees of the state codes) from lists.json."""
import json
L=json.load(open('lists.json'))
def tree(xs):
    if not xs: return ".leaf"
    m=len(xs)//2
    return f"(.node {tree(xs[:m])} {xs[m]} {tree(xs[m+1:])})"
out=["import KnuthLeaper.AutoDefs","","namespace KL.Auto",""]
for i in range(7):
    out.append(f"def T{i} : Tr := {tree(L[str(i)])}")
    out.append("")
out.append("end KL.Auto")
open('lean/KnuthLeaper/AutoData.lean','w').write("\n".join(out)+"\n")
