# Exact check of the counterexample to the literal reading of the strict property (order 7, cyclic square):
# a zero-sum integer weighting of the 21 points such that every point lies on a line of negative weight.
import json, sys
d=json.load(open(sys.argv[1])); L=d['square']; w=d['weights']; n=len(L)
cols=[(i,n+j,2*n+L[i][j]) for i in range(n) for j in range(n)]
assert sum(w)==0
wt=[sum(w[q] for q in c) for c in cols]
assert all(any(wt[k]<0 for k,c in enumerate(cols) if p in c) for p in range(3*n))
print("OK: zero-sum weighting, every point is on a negative line;",sum(x>=0 for x in wt),"nonnegative lines")
