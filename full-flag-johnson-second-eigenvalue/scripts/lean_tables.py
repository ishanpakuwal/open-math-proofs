import itertools
P=list(itertools.permutations(range(4)))
vals=[(0,0),(0,0),(-2,0),(2,0),(2,-1),(-2,1),(2,0),(-2,0),(0,-1),(0,1),(0,2),(0,-2),(0,2),(0,-2),(0,-1),(0,1),(2,0),(-2,0),(2,-1),(-2,1),(-2,0),(2,0),(0,0),(0,0)]
d={p:v for p,v in zip(P,vals)}
def tab(k):
    return "![" + ", ".join("![" + ", ".join("![" + ", ".join(str(d.get((a,b,c,6-a-b-c),(0,0))[k]) if len({a,b,c})==3 else "0" for c in range(4)) + "]" for b in range(4)) + "]" for a in range(4)) + "]"
print("def Pt : Fin 4 → Fin 4 → Fin 4 → ℤ :=", tab(0))
print("def Qt : Fin 4 → Fin 4 → Fin 4 → ℤ :=", tab(1))
