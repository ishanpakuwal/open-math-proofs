"""Block-periodic family of 3-uniform words for the toroidal grids C_3 x C_n.
W_n = B_0 B_1 ... B_{n-1}, where block B_t is the 9 letters (ROWS[p], (t + OFFS[p]) mod n), p = 0..8."""
import sys
from check_words import check
ROWS=[0,2,2,2,1,1,1,0,0]
OFFS=[4,3,1,0,2,1,0,2,1]
def word(n):
    return [f'{ROWS[p]}{(t+OFFS[p])%n}' for t in range(n) for p in range(9)]
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    for n in range(lo,hi+1):
        print(n, check(word(n),3,n)[0], flush=True)
