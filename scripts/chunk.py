from witness import *
def generate(fn,goal,step=4):
    sc,L=read(fn)
    rows,boxes,score=verify(sc,L)
    print(fn,len(L),sc,float(score),goal)
    assert score>goal
    pre=f"""import Impact.Certificate
/-! Integer data for the lower bound. Run the Python generator to reproduce this file. -/
namespace Impact.Witness
open Cert
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sc : Scale := {obj((*sc,*['by decide']*4))}

def unpack : ℕ → List ℕ → List ℕ → List Box
  | 0, _, _ => []
  | n+1, a,b => ⟨a.headD 0,a.tail.headD 0,b.headD 0,b.tail.headD 0⟩ :: unpack n a.tail b.tail

theorem join (xs ys : List Rate) (xx yy : List (List Box)) (L : List Rate)
    (he : xs.length = xx.length)
    (h : rows sc L xs xx = true) (g : rows sc L ys yy = true) :
    rows sc L (xs ++ ys) (xx ++ yy) = true := by
  induction xs generalizing xx with
  | nil => simpa [List.eq_nil_of_length_eq_zero he.symm] using g
  | cons i xs ih =>
    cases xx with
    | nil => simp at he
    | cons q xx =>
      simp only [rows,Bool.and_eq_true] at h
      simp only [List.cons_append,rows,Bool.and_eq_true,h.1,true_and]
      exact ih xx (Nat.succ.inj he) h.2

def nodes0 : List ℕ := []
"""
    n=len(rows)
    for i,q in enumerate(boxes):
        pre+=f'def nodes{i+1} : List ℕ := ['+','.join(str(a[0]) for a in q[:i+1])+']\n'
    chunks=list(range(0,n,step))
    for i in chunks:
        pre+=f'def rates{i} : List Rate := '+mklist(map(obj,rows[i:i+step]))+'\n'
        pre+=f'def data{i} : List (List Box) := '+mklist(f'unpack {n} nodes{j+1} nodes{j}' for j in range(i,min(i+step,n)))+'\n'
    pre+='def rates := '+' ++ '.join(f'rates{i}' for i in chunks)+'\n'
    pre+='def boxes := '+' ++ '.join(f'data{i}' for i in chunks)+'\n'
    for i in chunks:
        pre+=f'theorem checked{i} : rows sc rates rates{i} data{i} = true := by decide +kernel\n'
    pre+='theorem allRows : rows sc rates rates boxes = true :=\n  '
    pre+=''.join(f'join rates{i} _ data{i} _ rates rfl checked{i} (\n  ' for i in chunks[:-1])
    pre+=f'checked{chunks[-1]}'+')'*(len(chunks)-1)+'\n'
    pre+=f"""theorem verified : verify sc rates {goal.numerator} {goal.denominator} boxes = true := by
  unfold verify
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel,allRows⟩

theorem lower : ({goal.numerator}:ℝ) / {goal.denominator} < threshold :=
  verify_sound sc rates {goal.numerator} {goal.denominator} boxes verified

end Impact.Witness
"""
    return pre
if __name__=="__main__":
    Path(argv[2]).write_text(generate(argv[1],F(argv[3]),int(argv[4]) if len(argv)>4 else 4))

