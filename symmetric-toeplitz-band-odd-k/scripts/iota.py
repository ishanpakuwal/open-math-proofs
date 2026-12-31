bad=0
for k in range(1,30,2):
  for r in range(k):
    for s in range(k+1):
      T=lambda j: ((j-r)%k+s)%(k+1)
      io=lambda j: (k-1-j+r)%k
      for j in range(k):
        y=T(j)
        if y<k and T(io(y))!=io(j): bad+=1
print(bad)
