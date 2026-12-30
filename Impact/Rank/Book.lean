import Impact.Rank.Bridge
import Impact.Rank.Tail
/-! Consistency and integer integration tests for each family of
supporting lines. The budget is rounded upwards, once per panel. -/
namespace Impact.Rank
open Gap Gap.Panels

def Checked (Q : List Basis) (l r : Site) : Prop :=
  clear l r = true ∧ bridge l r = true ∧ ∃ d, pass Q l r d = true

theorem checked_ok (Q : List Basis) (l r : Site) (d : Gate)
    (h : (clear l r && bridge l r && pass Q l r d) = true) : Checked Q l r := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,d,h.2⟩

def tot (l r x y : ℕ) :=
  let a := 3*r^2+2*r*l+l^2
  let b := r^2+2*r*l+3*l^2
  ((r-l)*(a*x+b*y)*fieldScale)/(r^2+r*l+l^2)+1

def integralCode {α : Type} (f : α → ℕ) : List Site → List α → ℕ
  | l::r::rs, i::j::js =>
    tot l.z r.z (f i) (f j)+integralCode f (r::rs) (j::js)
  | _,_ => 0

def Ticket.afford (t : Ticket) (L : List Site) (P : List Pay) :=
  decide (1 ≤ t.mult) &&
  decide (integralCode Pay.cash L P*scale^2 ≤ fieldScale*T*priceScale*t.side.c*t.l*t.h)

def Slope.afford (s : Slope) (L : List Site) (P : List Cap) :=
  decide (integralCode Cap.bill L P*scale^2 ≤ fieldScale*T*priceScale*s.dir.c)

theorem align {t : Ticket} {L : List Site} {P : List Pay}
    (h : t.portion L P = true) : List.Forall₂ (PerNode t) L P := by
  induction L generalizing P with
  | nil => cases P <;> simp_all [Ticket.portion]
  | cons u us ih =>
    cases P with
    | nil => simp [Ticket.portion] at h
    | cons p ps =>
      rw [Ticket.portion,Bool.and_eq_true] at h
      exact .cons (Ticket.sound h.1) (ih h.2)

def assured (k : ℕ) : List Site → List Guard → Bool
  | [],[] => true
  | l::ls,p::ps => Guard.check k l p && assured k ls ps
  | _,_ => false

def Slope.caps (s : Slope) : List Site → List Guard → List Cap → Bool
  | [],[],[] => true
  | l::ls,p::ps,b::bs => s.check l p b && s.caps ls ps bs
  | _,_,_ => false

theorem Slope.align {s : Slope} {L : List Site} {G : List Guard} {P : List Cap}
    (h : s.caps L G P = true) :
    L.length = G.length ∧ L.length = P.length ∧
    List.Forall₂ (fun w : Site × Guard => fun b => s.check w.1 w.2 b = true) (L.zip G) P := by
  induction L generalizing G P with
  | nil => cases G <;> cases P <;> simp_all [caps]
  | cons u us ih =>
    cases G with
    | nil => simp [caps] at h
    | cons g gs =>
      cases P with
      | nil => simp [caps] at h
      | cons p ps =>
        rw [caps,Bool.and_eq_true] at h
        obtain ⟨he,hp,hx⟩ := ih h.2
        exact ⟨congrArg Nat.succ he,congrArg Nat.succ hp,.cons h.1 hx⟩

theorem align_g {k : ℕ} {L : List Site} {G : List Guard}
    (h : assured k L G = true) : List.Forall₂ (fun v i => Guard.check k v i = true) L G := by
  induction L generalizing G with
  | nil => cases G <;> simp_all [assured]
  | cons u us ih =>
    cases G with
    | nil => simp [assured] at h
    | cons p ps =>
      rw [assured,Bool.and_eq_true] at h
      exact .cons h.1 (ih h.2)

theorem Slope.at_node {s : Slope} {L : List Site} {G : List Guard} {P : List Cap}
    (h : s.caps L G P = true) {n : ℕ}
    (hl : n < L.length) (hg : n < G.length) (hp : n < P.length) :
    s.check L[n] G[n] P[n] = true := by
  have hi : n < (L.zip G).length := by simp [hl,hg]
  have hh := h
  have hv := (align hh).2.2.get hi hp
  simpa only [List.get_eq_getElem,List.getElem_zip] using hv

theorem Checked.vertex {Q : List Basis} {l r : Site} {t : ℝ}
    (hw : Window l.z r.z t) (hc : Checked Q l r)
    (hd : ∀ q ∈ Q, 0 < q.den) (b : Ticket) :
    Bounds (leftW l.z r.z t) (rightW l.z r.z t) l r b (pow34 t) (amp t)
      (level t (arc l.z r.z t l.fee r.fee))
      (b.side.proj (pull t (arc l.z r.z t l.r1 r.r1)) (pull t (arc l.z r.z t l.r2 r.r2)))
      (lin Basis.F b.w Q t) (lin Basis.G b.w Q t) := by
  obtain ⟨hc,hr,d,he⟩ := hc
  have hs := shield hw hc
  have ha := (bridge_ok hw hr (pass_ok hw hd he)).pair b.w
  exact ⟨hw.left_nn,hw.right_nn,hw.sumW,hw.scaled,hs.amps,hs.resp,hs.price,
    hs.first.proj hs.second b.side,ha.1,ha.2⟩

end Impact.Rank
