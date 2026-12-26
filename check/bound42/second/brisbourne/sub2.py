# writes z<name>.cnf : the numbered clauses (random access through a line index) and the units
import sys,os,numpy as np
b,n,V=sys.argv[1:4];U=sys.argv[4:]
x=b+'.idx.npy'
if not os.path.exists(x):
    d=np.fromfile(b+'.cnf',dtype=np.uint8);p=np.flatnonzero(d==10);np.save(x+'.tmp.npy',np.concatenate([[0],p+1]));os.replace(x+'.tmp.npy',x)
ix=np.load(x,mmap_mode='r');d=np.memmap(b+'.cnf',dtype=np.uint8,mode='r');I=np.loadtxt(f'z{n}.i',dtype=np.int64,ndmin=1)
o=open(f'z{n}.cnf','wb');o.write(b"p cnf %d %d\n"%(int(V),len(I)+len(U)))
for i in I: o.write(d[ix[i]:ix[i+1]].tobytes())
for u in U: o.write(f"{u} 0\n".encode())
