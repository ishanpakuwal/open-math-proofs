import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f import run
for n in range(4,8): run(n,n-1)
