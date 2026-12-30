from bands import *
ERROR = 10**19
OFFSET = 10**18
BITS = 128

def gram(nodes):
    C,E,Z,A,roots=matrix(nodes)
    n=len(nodes)
    L=[]
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    for i in range(n):
        row=[]
        for j in range(i):
            y=A[i][j]-dot(row,L[j])
            row.append(round(F(y,L[j][j])))
        v=A[i][i]-n*ERROR-dot(row,row)
        assert v>0
        row.append(isqrt(v))
        L.append(row+[0]*(n-1-i))
    errs=[]
    for i in range(n):
        for j in range(i+1):
            e=abs(A[i][j]-dot(L[i],L[j])-(n*ERROR if i==j else 0))
            assert e<=ERROR
            errs.append(e)
    print('largest absolute Gram residual:',max(errs),'tolerance:',ERROR,flush=True)
    for row in L:
        assert min(row)>=-OFFSET
    for row in C:
        assert max(row)<2**BITS
    links=[sum(v<<(BITS*j) for j,v in enumerate(row)) for row in C]
    return Z,links,[sum(v<<(32*j) for j,v in enumerate(row)) for row in roots],[[u+OFFSET for u in row] for row in L]

if __name__=='__main__':
    from sys import argv
    for seed in argv[1:]:
        nodes,bands=load(seed)
        z,c,r,l=gram(nodes)
        print('row bounds',min(z)/J,max(z)/J,'largest coefficient word',max(c).bit_length(),'bits')

