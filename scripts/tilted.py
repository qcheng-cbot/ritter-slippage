"""Reproduce the tilted integer matrix certificates from rational input."""
import json,sys
from math import isqrt
from pathlib import Path
from bands import load,matrix,U,J,F
from gram import ERROR as E
OFFSET=3*10**18
ROOT=Path(__file__).resolve().parent.parent
Q=10**7;D=2529565
def bends(info):
    assert info['denom']==Q
    vals=[]
    mask=2**32-1
    n=len(info['sites'])
    for i,t in enumerate(info['bend']):
        v=int(t,16)
        row=[v>>(32*j)&mask for j in range(max(0,i-1))]
        assert v>>(32*len(row))==0 and min(row,default=1)>0
        vals.append(row+[1]*(n-len(row)))
    assert len(vals)==n
    return vals
def build(nodes,C,fields,P):
    n=len(nodes)
    R=[u[6]+u[7] for u in nodes]
    diag=[]
    for i,(node,field) in enumerate(zip(nodes,fields,strict=True)):
        assert node[1]==field[0]
        m=U*D*(node[3]-field[10]*10**12)
        for j,r in enumerate(R):
            a,b=P[i][j],P[j][i]
            m+=(4375000*C[i][j]+2625000*C[j][i])*r
            m-=C[i][j]*(1845435*Q**3*(r+2)//a**3+1)
            m-=C[j][i]*(95435*b**5*(r+2)//Q**5+1)
        assert m>=0
        diag.append(m//(D*(R[i]+2)))
    def value(i,j):
        pp,qq=fields[i],fields[j]
        return Q*((diag[i]-n*E if i==j else 0)+pp[11]*qq[11]+pp[12]*qq[12])-(P[i][j]*C[i][j]+P[j][i]*C[j][i])
    L=[]
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    peak=0
    for i in range(n):
        row=[]
        for j in range(i):
            b=value(i,j)-Q*dot(row,L[j])
            y=round(F(b,Q*L[j][j]))
            peak=max(peak,abs(b-Q*y*L[j][j]))
            row.append(y)
        v=value(i,i)//Q-dot(row,row)
        assert v>0,(i,v)
        y=isqrt(v)
        peak=max(peak,(v-y*y)*Q)
        assert peak<=E*Q,(i,peak)
        L.append(row+[y])
    print(f'Gram residual {peak}/{Q} below {E}.',flush=True)
    rows=[[x+OFFSET for x in row]+[OFFSET]*(n-len(row)) for row in L]
    for row in rows:
        assert min(row)>=0 and sum(row)<=2**71,(min(row),sum(row))
    return diag,rows
def start(c,*mods):
    return [*('import Impact.'+t for t in mods),'namespace Impact.Sheets.C'+c,
        'open Rank Gap.Panels','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
        'set_option Elab.async false','']
def emit(c,name,s):
    path=ROOT/'Impact'/'Sheets'/('C'+c)
    path.mkdir(exist_ok=True,parents=True)
    (path/(name+'.lean')).write_text('\n'.join(s+['','end Impact.Sheets.C'+c,'']))
def ints(L):return ','.join(map(str,L))
def grow(c,nodes,C,info):
    P=bends(info)
    diag,A=build(nodes,C,info['sites'],P)
    n=len(A)
    name='Sheets.C'+c
    s=start(c,'Rank.Matrix',name+'.Sites','Gap.WitnessData')
    for i,row in enumerate(A):
        dig='chunks% "'+ints([q-1 for q in P[i][:max(1,i-1)]])+'"'
        s.append(f'def u{i} : Entry := ⟨n{i},pt{i},{diag[i]},{dig},rowDigits% "{ints(row)}"⟩')
    s.append('def rows : List Entry := ['+ints('u'+str(i) for i in range(n))+']')
    s.append('theorem src : rows.map Entry.node = nodes := by rfl')
    s.append('theorem dst : rows.map Entry.site = sites := by rfl')
    emit(c,'Factors',s)
    cuts=[0,86,150,205,256,300,341,380,416,448,478,506,533,561]
    assert n==cuts[-1]
    for j,(l,r) in enumerate(zip(cuts,cuts[1:])):
        s=start(c,name+'.Factors')
        for i in range(l,r):
            s.append(f'theorem pass{i} : Entry.pass nodes rows u{i} = true := by decide +kernel')
        emit(c,'Test'+str(j),s)
    s=start(c,*(name+'.Test'+str(k) for k in range(len(cuts)-1)))
    s.append('theorem passes : ∀ u ∈ rows, Entry.pass nodes rows u = true :=')
    s.extend('  add_pass u%d _ pass%d ('%(i,i) for i in range(n))
    s.append('    show ∀ u ∈ ([] : List Entry), Entry.pass nodes rows u = true from by simp'+')'*n)
    s.append('theorem pos : MatrixData nodes sites rows := ⟨src,dst,passes⟩')
    emit(c,'Matrix',s)
def main(keys):
    nodes,_=load(ROOT/'scripts/mesh560')
    C,*_=matrix(nodes)
    for c in keys:
        info=json.loads((ROOT/'scripts'/('sheet'+c)).read_text())
        print('Sheet',c,flush=True)
        grow(c,nodes,C,info)
if __name__=='__main__':main(sys.argv[1]if len(sys.argv)>1 else '0abcdefhijklmno')
