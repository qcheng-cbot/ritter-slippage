import Impact.Rank.Charts
import Impact.Rank.Rays

/-! Integer coefficients of the local inequalities on a supporting line.
The two interpolation coordinates are calendar time and its three-quarter power. -/
namespace Impact.Rank

def fieldScale : ℕ := 1000000000000
def priceScale : ℕ := 1000000000
def cubeScale : ℕ := 1000000000000000000000
def cutNum : ℕ := 24840
def cutDen : ℕ := 1000000

noncomputable def cutInv : ℝ := (cutDen:ℝ)/cutNum
noncomputable def crossLoss : ℝ := 31101 / 100 * cutInv

theorem cutInv_pos : 0 < cutInv := by norm_num [cutInv,cutNum,cutDen]

structure Rail where
  lo : ℤ
  hi : ℤ

namespace Rail
def lower (r : Rail) (s : ℤ) := if s < 0 then s*r.hi else s*r.lo
def mul (s : ℤ) (r : Rail) : Rail :=
  if s < 0 then ⟨s*r.hi,s*r.lo⟩ else ⟨s*r.lo,s*r.hi⟩
def add (r p : Rail) : Rail := ⟨r.lo+p.lo,r.hi+p.hi⟩
def zero : Rail := ⟨0,0⟩
end Rail

abbrev Duo := Rail × Rail

def weighted : List ℤ → List Duo → Duo
  | i::is, (u,v)::rs =>
    let a := weighted is rs
    ((Rail.mul i u).add a.1,(Rail.mul i v).add a.2)
  | _,_ => (Rail.zero,Rail.zero)

structure Site where
  z : ℕ
  power : Rail
  impact : Rail
  level : ℕ
  first : Rail
  second : Rail
  fee : ℕ
  r1 : ℤ
  r2 : ℤ
  basis : List Duo
  entry : List Duo

def Site.along (u : Site) (d : Dir) : Rail :=
  (Rail.mul d.a u.first).add (Rail.mul d.b u.second)

structure Ticket where
  side : Dir
  l : ℕ
  h : ℕ
  w : List ℤ
  bias : ℤ
  weight : ℤ
  mult : ℕ

structure Pay where
  cash : ℕ
  pp : ℕ
  pm : ℕ
  mp : ℕ
  mm : ℕ

namespace Ticket

def build (t : Ticket) (v : Site) (money : ℕ) (i j : ℤ) : Radial :=
  let q := weighted t.w v.basis
  let D := (priceScale:ℤ)
  let H := (fieldScale:ℤ)
  let A := D*t.mult
  let Z := (v.z:ℤ)^3
  ⟨(A*Z)/cubeScale,((A+j*t.bias)*Z)/cubeScale,(i*j*A*Z)/cubeScale,
    q.1.lower (-j) / H,
    (31101*D*cutDen*v.impact.lower (-(i*j))) / (100*cutNum*H),
    money,
    (cutNum*q.2.lower i) / (cutDen*H),
    (((t.l:ℤ)+t.h)*D*(v.along t.side).lower (-i))/(scale*H),
    v.power.lower (i*t.weight) / H,
    (D*v.level) / H⟩

def check (t : Ticket) (v : Site) (p : Pay) :=
  (t.build v p.cash 1 1).full p.pp &&
  (t.build v p.cash 1 (-1)).full p.pm &&
  (t.build v p.cash (-1) 1).full p.mp &&
  (t.build v p.cash (-1) (-1)).full p.mm

def portion (t : Ticket) : List Site → List Pay → Bool
  | [], [] => true
  | v::vs, p::ps => t.check v p && t.portion vs ps
  | _,_ => false

theorem join (t : Ticket) {a b : List Site} {p q : List Pay}
    (h : t.portion a p = true) (k : t.portion b q = true) :
    t.portion (a++b) (p++q) = true := by
  induction a generalizing p with
  | nil => cases p <;> simp_all [portion]
  | cons u vs ih =>
    cases p with
    | nil => simp [portion] at h
    | cons v ps =>
      simp only [portion,Bool.and_eq_true,List.cons_append] at h ⊢
      exact ⟨h.1,ih h.2⟩

end Ticket

end Impact.Rank
