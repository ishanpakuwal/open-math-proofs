import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from d0 import D0
from mpmath import mp, mpf
mp.dps=15
n,p=int(sys.argv[1]),int(sys.argv[2])
import numpy as np
for a in np.linspace(2.25,p-0.25,int(sys.argv[3])):
    print(n,p,round(a,3),float(D0(mpf(a),mpf(n),mpf(p))),flush=True)
