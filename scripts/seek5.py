from knots import *
N=n=5
for t in combinations_with_replacement(range(-4,5),5):
 if valid(t,4,5) and any(t):print(t)
for n,D,z,S in [(5,4,False,701),(5,4,True,15),(5,8,False,213)]:
 r=search(5,n,D,limit=7500,seed=S,zero=z)
 if r:
  print('found',len(r['atoms']),flush=True)
  with open('height5_5.json','x') as f:json.dump(r,f)
  break
