import sys
import cohm
from x1 import X1
for L in range(4,int(sys.argv[1])+1,2):
    secs=[(L//2-1,L//2-1),(L//2-2,L//2-2)]
    print(L,cohm.run(L,X1,[s for s in secs if s[0]>0]),flush=True)
