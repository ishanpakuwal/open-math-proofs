import sys
sys.argv=['x','12','o','p']
src=open('../check_faces.py').read().split("n=int(sys.argv[1])")[0]
exec(src)
ORIENT=True
import networkx as nx
tot=0
for line in open(sys.argv[1] if len(sys.argv)>1 and sys.argv[1].endswith('.g6') else 'g10.g6'):
    G=nx.from_graph6_bytes(line.strip().encode())
    pass
    s=[c for b,c in systems(G) if len(c)==5 and not dead(G,c)]
    tot+=len(s)
    print(line.strip(),len(s),flush=True)
    for c in s: print("   ",c,flush=True)
print("total",tot)
