"""Recreate the finite projections and the direction certificates."""
from tilted import start as sheet_start, emit as sheet_emit, ROOT
from math import isqrt
import json

labels='0abcdefhijklmno'
batch=32
def start(*mods):
    return [w.replace('open Rank Gap.Panels','open Rank') for w in sheet_start(c,*(s.removeprefix('Impact.').replace('Atlas','Sheets.C'+c)for s in mods))]
def emit(name,s):
    sheet_emit(c,name,s)

def vec(seq):return '['+','.join(map(str,seq))+']'
def tup(*seq):return '⟨'+','.join(map(str,seq))+'⟩'
def cat(parts,op=' ++ '):
    seq=list(parts)
    return op.join('('+x for x in seq[:-1])+op+seq[-1]+')'*(len(seq)-1) if len(seq)>1 else seq[0]
def sites():
    s=start('Impact.Rank.Ticket','Impact.Rank.Plates') if c=='0' else start('Sheets.C0.Sites','Rank.Reuse')
    for i,(z,cl,cu,wl,wu,level,pl,pu,ql,qu,fee,a,b,order,entry) in enumerate(fields):
        if c!='0':
            u=zero['sites'][i]
            assert [z,cl,cu,wl,wu,order,entry]==u[:5]+u[-2:]
            s.append(f'def focus{i} : Focus := '+tup(level,tup(pl,pu),tup(ql,qu),fee,a,b))
            s.append(f'def pt{i} := C0.pt{i}.refocus focus{i}')
            continue
        knots=vec(tup(tup(f,g),tup(x,y)) for f,g,x,y in order)
        orig=vec(tup(tup(f,g),tup(x,y)) for f,g,x,y in entry)
        s.append(f'def pt{i} : Site := '+tup(z,tup(cl,cu),tup(wl,wu),level,tup(pl,pu),tup(ql,qu),fee,a,b,knots,orig))
    for j in chunks:
        s.append(f'def part{j} : List Site := '+vec(f'pt{i}' for i in range(j,min(n,j+batch))))
    s.append('def sites : List Site := '+cat(f'part{j}' for j in chunks))
    for i,cfg in enumerate(angles):
        s.append(f'def angle{i} : Dir := '+tup(*cfg[:3]))
        s.append(f'def endpt{i} : Endpt := '+tup(*cfg[3:5]))
    emit('Sites',s)

def coupon(i,m):
    val,(cfg,spans)=rays[i]
    assert val==c and m==0 and spans[m][:2]==[1,1] and len(spans)==1
    l,h,w,L,mu,T,pay=spans[m]
    s=start('Impact.Atlas.Sites')
    s.append(f'def center{i} : Dir := '+tup(*cfg))
    s.append(f'def face{i} : Plane := Plane.ofSpan center{i} 1 1')
    t=f't{i}_{m}'
    s.append(f'def {t} : Ticket := '+tup(f'center{i}',l,h,vec(w),L,mu,T))
    for j in chunks:
        s.append(f'def {t}p{j} : List Pay := [')
        s.append(',\n'.join(tup(*q) for q in pay[j:j+batch])+']')
        s.append(f'theorem {t}c{j} : {t}.portion part{j} {t}p{j} = true := by decide +kernel')
    s.append(f'def {t}pay : List Pay := '+cat(f'{t}p{j}' for j in chunks))
    proof=f'{t}c{chunks[-1]}'
    for j in reversed(chunks[:-1]):proof=f'{t}.join {t}c{j} ({proof})'
    s.append(f'theorem {t}_all : {t}.portion sites {t}pay = true :=\n  '+proof)
    emit(f'Ray{i}V{m}',s)


def gate(i):
    Y=10**10
    S=10**28
    x,y=fields[i][0],fields[i+1][0]
    def z(x):return isqrt(isqrt((S-x**4)*Y**4//S))
    return z(y),z(x)+1
def axes():
    s=start('Impact.Atlas.Sites','Impact.Rank.Basis')
    if c!='0':
        assert basis==zero['basis']
        s=start('Impact.Atlas.Sites','Sheets.C0.Axes')
        s.append('def axes := C0.axes')
        emit('Axes',s)
        return
    s.append('def axes : List Basis := [')
    s.append(',\n'.join(tup(m,vec(f),vec(g)) for m,f,g in basis)+']')
    for i in range(n-1):
        s.append(f'def gate{i} : Gate := '+tup(*gate(i)))
    emit('Axes',s)
def views():
    names=[]
    for j,k in enumerate(range(0,n-1,56)):
        s=start('Impact.Atlas.Axes','Impact.Rank.Book')
        if c!='0':
            s=start('Impact.Atlas.Axes','Sheets.C0.Panel'+str(j))
        for i in range(k,min(k+56,n-1)):
            if c!='0':
                s.append(f'theorem cell{i} : Checked axes pt{i} pt{i+1} :=\n  C0.cell{i}.reuse focus{i} focus{i+1} (by decide +kernel)')
                continue
            s.append(f'theorem cell{i} : Checked axes pt{i} pt{i+1} :=\n  checked_ok axes pt{i} pt{i+1} gate{i} (by decide +kernel)')
        name=f'Panel{j}'
        names.append('Impact.Atlas.'+name)
        emit(name,s)
    s=start(*names)
    s.append('theorem windows : List.IsChain (Checked axes) sites :=')
    s.extend(f'  List.IsChain.cons_cons cell{i} (' for i in range(n-1))
    s.append(f'    List.isChain_singleton pt{n-1}'+')'*(n-1))
    emit('Views',s)

def outside():
    s=start('Impact.Atlas.Sites','Impact.Rank.Book','Impact.Rank.Margin')
    s.append("def anchor : ℕ := "+str(src['mult']))
    s.append("theorem funded : 1 ≤ anchor := by decide")
    s.extend("""theorem assured_append {k : ℕ} {a b : List Site} {p q : List Guard}
    (h : assured k a p = true) (u : assured k b q = true) :
    assured k (a++b) (p++q) = true := by
  induction a generalizing p with
  | nil => cases p <;> simp_all [assured]
  | cons v vs ih =>
    cases p with
    | nil => simp [assured] at h
    | cons z zs =>
      simp only [assured,Bool.and_eq_true,List.cons_append] at h ⊢
      exact ⟨h.1,ih h.2⟩

theorem caps_append {w : Slope} {a b : List Site} {p q : List Guard} {r s : List Cap}
    (h : w.caps a p r = true) (u : w.caps b q s = true) :
    w.caps (a++b) (p++q) (r++s) = true := by
  induction a generalizing p r with
  | nil => cases p <;> cases r <;> simp_all [Slope.caps]
  | cons v vs ih =>
    cases p with
    | nil => simp [Slope.caps] at h
    | cons z zs =>
      cases r with
      | nil => simp [Slope.caps] at h
      | cons l ls =>
        simp only [Slope.caps,Bool.and_eq_true,List.cons_append] at h ⊢
        exact ⟨h.1,ih h.2⟩
""".splitlines())
    for j in chunks:
        s.append(f'def margin{j} : List Guard := ['+',\n'.join(tup(*r) for r in src['guards'][j:j+batch])+']')
        s.append(f'theorem grant{j} : assured anchor part{j} margin{j} = true := by decide +kernel')
    s.append('def margins : List Guard := '+cat(f'margin{j}' for j in chunks))
    proof=f'grant{chunks[-1]}'
    for j in reversed(chunks[:-1]):proof=f'assured_append grant{j} ({proof})'
    s.append('theorem funded_all : assured anchor sites margins = true :=\n  '+proof)
    emit('Pledge',s)
    names=[]
    for i,(mu,pp) in enumerate(src['tails']):
        s=start('Impact.Atlas.Pledge')
        names.append(f'Impact.Atlas.Cap{i}')
        s.append(f'def slope{i} : Slope := '+tup(f'angle{i}',mu))
        for j in chunks:
            s.append(f'def caps{i}p{j} : List Cap := ['+',\n'.join(tup(*r) for r in pp[j:j+batch])+']')
            s.append(f'theorem paid{i}_{j} : slope{i}.caps part{j} margin{j} caps{i}p{j} = true := by decide +kernel')
        s.append(f'def caps{i} : List Cap := '+cat(f'caps{i}p{j}' for j in chunks))
        proof=f'paid{i}_{chunks[-1]}'
        for j in reversed(chunks[:-1]):proof=f'caps_append paid{i}_{j} ({proof})'
        s.append(f'theorem cap{i} : slope{i}.caps sites margins caps{i} = true :=\n  '+proof)
        s.append(f'theorem cover{i} : slope{i}.afford sites caps{i} = true := by decide +kernel')
        q='left' if i+1==len(angles) else f'endpt{i+1}'
        l='right' if i==0 else f'endpt{i}'
        s.append(f'theorem band{i} : angle{i}.band = true := by decide +kernel')
        s.append(f'theorem cone{i} : angle{i}.covers {l} {q} = true := by decide +kernel')
        emit(f'Cap{i}',s)
    s=start(*names)
    emit('Outside',s)
def beta_check():
    s=start('Impact.Atlas.Axes','Impact.Rank.Adjoints')
    s.extend(['theorem valid : ∀ q ∈ axes, ValidBasis q := by',
        '  simp only [axes,List.forall_mem_cons]',
        '  norm_num [ValidBasis,matched,average,beta]'])
    emit('BetaCheck',s)



def init(sheet):
    global c,src,basis,fields,angles,n,chunks,idx,rays
    c=sheet
    src=json.loads((ROOT/'scripts'/('sheet'+c)).read_text())
    basis,fields,angles=src['basis'],src['sites'],src.get('angles',[])
    n=len(fields)
    chunks=list(range(0,n,batch))
    idx=[i for i,(k,_) in enumerate(rays)if k==c]
def build():
    for key in labels:
        init(key)
        sites()
        axes()
        views()
        if key=='0':
            outside()
            beta_check()
        for j in idx:coupon(j,0)
zero=json.loads((ROOT/'scripts'/'sheet0').read_text())
rays=json.loads((ROOT/'scripts'/'rays').read_text())['rays']
if __name__=='__main__':build()
