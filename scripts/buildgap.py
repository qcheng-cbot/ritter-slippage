"""Emit checked natural-number literals. No numerical solver needed."""
from gram import *
from sys import argv

def show(v):
    if isinstance(v,tuple):return '⟨'+','.join(map(show,v))+'⟩'
    if isinstance(v,list):return '['+',\n  '.join(map(show,v))+']'
    return str(v)

def generate(src,subset=None):
    nodes,bands=load(src)
    n=len(nodes)
    zz,c,tan,g=gram(nodes)
    ret="""import Impact.Gap.Data
/-!
Integer witness for the graph bound. Reproduce using the generator
and the seed file. All tests run through kernel reduction.
-/
namespace Impact.Gap.Panels
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

"""
    for i,(l,x,r,h,a,y,L,R) in enumerate(nodes):
        digits='['+','.join(str(u) for u in g[i])+']'
        ret+=f'def n{i} : Node := '+show((i,l,x,r,a,y,z(h),L,R,zz[i],hex(c[i]),hex(tan[i]),digits,sum(g[i])))+'\n'
    ret+='def nodes := '+show([f'n{i}' for i in range(n)])+'\n'
    ret+='theorem chain_ok : chain nodes = true := by decide +kernel\n'
    for i,b in enumerate(bands):
        if subset is not None and i not in subset:continue
        ret+=f'def panels{i} : List Band := '+show(b)+'\n'
        ret+=f'theorem row{i} : arithmetic nodes n{i} = true := by decide +kernel\n'
        ret+=f'theorem corners{i} : edgeRow nodes n{i} = true := by decide +kernel\n'
        ret+=f'theorem faces{i} : fits nodes n{i} panels{i} = true := by decide +kernel\n'
        ret+=f'theorem ok{i} : Ready nodes n{i} := ⟨row{i},corners{i},panels{i},faces{i}⟩\n'
    if subset is None:
        ret+='theorem all_ready : ∀ u ∈ nodes, Ready nodes u :=\n'
        ret+=''.join(f'  Ready.cons n{i} _ ok{i} (\n' for i in range(n))
        ret+='  show ∀ u ∈ ([] : List Node), Ready nodes u from by simp'+')'*n+'\n'
        ret+='#print axioms all_ready\n'
    ret+='end Impact.Gap.Panels\n'
    return ret

def write_chunks(seed, out):
    """Separate independent kernel computations for bounded parallel builds."""
    text = generate(seed)
    limits = [0,19,46,78,115,153,194,235,274,310,343,375,406,435,462,487,511,533,551,561]
    begin = [text.index(f'def panels{i} :') for i in limits[:-1]]
    begin.append(text.index('theorem all_ready'))
    footer = 'end Impact.Gap.Panels\n'
    prefix = text[text.index('namespace Impact.Gap.Panels'):text.index('def n0 :')]
    out.with_name('WitnessData.lean').write_text(text[:begin[0]] + footer)
    imports = []
    for i, (start, stop) in enumerate(zip(begin, begin[1:])):
        mod = 'WitnessPart' + str(i)
        imports.append('import Impact.Gap.' + mod + '\n')
        body = 'import Impact.Gap.WitnessData\n' + prefix + text[start:stop] + footer
        out.with_name(mod+'.lean').write_text(body)
    out.write_text(''.join(imports) + prefix + text[begin[-1]:])

if __name__=='__main__':
    write_chunks(argv[1],Path(argv[2]))
