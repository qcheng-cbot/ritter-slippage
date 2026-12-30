"""Generate the integer subdivision, coordinates and consequence."""
from sheet import json,labels,rays,ROOT,tup,vec
from tilted import start,emit
dir=ROOT/'Impact'/'Sheets'
seed=json.loads((ROOT/'scripts'/'rays').read_text())
sheets={c:json.loads((ROOT/'scripts'/('sheet'+c)).read_text())for c in labels}
angles=sheets['0']['angles']
width=4
blocks=list(range(0,len(rays),width))
def head(*names,region=''):
    return [*('import Impact.'+s for s in names),'namespace Impact.Sheets'+region,'open Rank Cone',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
        'set_option Elab.async false','']
def save(name,s):
    (dir/(name+'.lean')).write_text('\n'.join(s+['','end Impact.Sheets','']))
def plan():
    s=head('Cone.Tiles')
    for c in labels:
        s.append(f'def frame{c} : Frame := '+tup(*(k for row in sheets[c]['matrix']for k in row)))
    for i,(c,(d,sp)) in enumerate(rays):
        s.append(f'def tile{i} : Tile := ⟨frame{c}, Plane.ofSpan '+tup(*d)+' 1 1⟩')
    s.append('def plateau : List Tile := '+vec(f'tile{i}' for i in range(len(rays))))
    def tree(t):
        if not t:return 'Plan.zero'
        if len(t)==2:
            return f'(Plan.box {t[0]} '+('true' if t[1] else 'false')+')'
        assert len(t)==4 and t[0] in ('x','y')
        return f'(Plan.split{t[0].upper()} ({t[1]})\n  '+tree(t[2])+'\n  '+tree(t[3])+')'
    s.append('def chart : Plan := '+tree(seed["tree"]))
    s.append('theorem checked : Cone.whole plateau chart = true := by decide +kernel')
    save('TilePlan',s)
def cert(c):
    p='Sheets.C'+c
    s=head('Sheets.C0.Sites','Sheets.TilePlan','Cone.Linear',p+'.Views','Sheets.C0.BetaCheck',p+'.Matrix',region='.C'+c)
    s.extend(['open Gap.Panels',
        f'theorem applies : frame{c}.agree C0.sites sites = true := by decide +kernel',
        'theorem certificate : Certified nodes sites := ⟨rows,axes,pos,windows,C0.valid⟩',
        'theorem locate {x y : ℝ} (h : AllBad nodes C0.sites x y) :',
        f'    Bad sites (frame{c}.X x y) (frame{c}.Y x y) := h _ _ certificate applies'])
    emit(c,'Proof',s)
def segment(k,i):
    hi=min(i+width,len(rays))
    s=head('Rank.Ledger','Cone.Linear','Sheets.TilePlan',
        *(f'Sheets.C{rays[j][0]}.Ray{j}V0' for j in range(i,hi)))
    for j in range(i,hi):
        t=f't{j}_0'
        c=rays[j][0]
        s.extend([f'namespace C{c}',
          f'theorem {t}_cash : {t}.afford sites {t}pay = true := by decide +kernel',
          f'theorem hit{j} {{x y : ℝ}} (h : Bad sites (frame{c}.X x y) (frame{c}.Y x y)) :',
          f'    tile{j}.missed (scale*x) (scale*y) := by',
          '  obtain ⟨e,hp,he⟩ := h',
          f'  exact missed_of_paid (Plane.fromSpan center{j} (l:=1) (h:=1)',
          f'    (hp.span {t} {t}pay {t}_all {t}_cash)) he',
          f'end C{c}'])
    save(f'Range{k}',s)
def outside():
    s=head('Rank.Ledger','Cone.Linear','Sheets.C0.Outside',region='.C0')
    s.extend(['theorem outside {x y e : ℝ} (h : Ledger sites x y e) (hg : Exterior x y)',
        '    (hc : e < x^2+y^2) : x^2+y^2 ≤ (x^2+y^2+e)/2 := by'])
    for j in range(len(angles)):
        s.extend([f'  have out{j} : angle{j}.gives x y ((x^2+y^2+e)/2) :=',
            f'    Dir.exterior band{j} (h.edges anchor margins slope{j} caps{j} funded funded_all cap{j} cover{j}) hg hc'])
    s.append('  apply Fence.finish')
    for flip in [False,True]:
        for j in range(len(angles)):
            g=f'out{j}'
            if flip:g=f'(Dir.flip _ {g})'
            a='  · ' if j==0 else '    '
            s.append(a+(f'refine Fence.step cone{j} {g} ?_' if j+1<len(angles) else f'exact Fence.last cone{j} {g}'))
    s.extend(['theorem restricted {x y : ℝ} (h : Bad sites x y) : ¬ Exterior x y := by',
        '  obtain ⟨e,hp,he⟩ := h',
        '  intro hg',
        '  linarith only [outside hp hg he,he]'])
    emit('0','Bound',s)
def results():
    s=head('Sheets.C0.Bound',*('Sheets.C'+c+'.Proof'for c in labels),
        *(f'Sheets.Range{k}' for k in range(len(blocks))))
    s.extend(['open Gap.Panels',
      'private theorem join {x y : ℝ} (d : Tile) (L : List Tile)',
      '    (hd : d.missed x y) (hr : ∀ v ∈ L, Tile.missed v x y) :',
      '    ∀ v ∈ d::L, Tile.missed v x y := by',
      '  simpa only [List.forall_mem_cons] using And.intro hd hr',
      'theorem charges {x y : ℝ} (h : AllBad nodes C0.sites x y) :',
      '    ∀ v ∈ plateau, Tile.missed v (scale*x) (scale*y) :='])
    for j,(c,_) in enumerate(rays):
        s.append(f'  join tile{j} _ (C{c}.hit{j} (C{c}.locate h)) (')
    s.append('    show ∀ v ∈ ([] : List Tile), Tile.missed v (scale*x) (scale*y) from by simp'+')'*len(rays))
    s.extend(['theorem impossible (x y : ℝ) (h : AllBad nodes C0.sites x y) : False := by',
        '  have hx : frame0.X x y = x := by norm_num [frame0,Frame.X]',
        '  have hy : frame0.Y x y = y := by norm_num [frame0,Frame.Y]',
        '  have he := C0.locate h',
        '  rw [hx,hy] at he',
        '  exact Cone.complete checked (charges h) (C0.restricted he)'])
    save('Control',s)
def main():
    plan()
    for c in labels:cert(c)
    for k,i in enumerate(blocks):segment(k,i)
    outside()
    results()
if __name__=='__main__':main()
