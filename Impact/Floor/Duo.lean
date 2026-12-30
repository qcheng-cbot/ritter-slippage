import Impact.Floor.Gain
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h : ℝ} {i j : Fin n} {z : Fin n → ℝ}

def duo (hn : Step n h) : Grid (Fin n × Fin 2) :=
  let p := equal n hn.nat
  p.bind (fun i => Tiles.uniform (p.cell i) 2 (by decide))

theorem len_duo (hn : Step n h) (i : Fin n) (b : Fin 2) :
    ((duo hn).cell (i,b)).len = h/2 := by
  simp only [duo,Tiles.bind,Tiles.uniform_len,len hn,Nat.cast_ofNat]

theorem cell_duo (hn : Step n h) (i : Fin n) (b : Fin 2) :
    (duo hn).cell (i,b) = tile (half_pos hn.pos) 0 (2*i+(b:ℤ)) := by
  simp only [duo,Tiles.bind,Tiles.uniform,Tiles.chain,Cell.len,first_grid hn,tile,node]
  push_cast
  congr 1 <;> ring

def partW (hn : Step n h) (i j : Fin n) (b c : Fin 2) :=
  W ((duo hn).cell (i,b)) ((duo hn).cell (j,c))

theorem part_scale (hn : Step n h) (i j : Fin n) (b c : Fin 2) :
    partW hn i j b c = h*rad h*(weight (2*((i:ℤ)-j)+b-c)/(4*ρ)) := by
  rw [partW,cell_duo,cell_duo,tile_weight,show
    2*(i:ℤ)+b-(2*j+c)=2*((i:ℤ)-j)+b-c by ring]
  have he : rad h = 2*ρ*rad (h/2) := by
    rw [ρ,show 2*(rad 2/2)=rad 2 by ring,←rad_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  have hp : 0 < ρ := by linarith only [rho_bounds.1]
  rw [he]
  field_simp
  ring

theorem part_eq (hn : Step n h) (i j : Fin n) :
    partW hn i j 0 0=partW hn i j 1 1 := by
  rw [part_scale,part_scale]
  simp

theorem part_sub (hn : Step n h) (i j : Fin n) :
    partW hn i j 1 0-partW hn i j 0 1=h*rad h*contrast ((i:ℤ)-j) := by
  rw [part_scale,part_scale,contrast,jump,jump]
  simp only [Fin.val_one,Fin.val_zero,Nat.cast_one,Nat.cast_zero,sub_zero,add_zero,
    show 2*((i:ℤ)-j-1)+1=2*((i:ℤ)-j)-1 by ring]
  ring

theorem part_add (hn : Step n h) (i j : Fin n) :
    partW hn i j 0 0 + partW hn i j 0 1 + partW hn i j 1 0 + partW hn i j 1 1 =
      W ((equal n hn.nat).cell i) ((equal n hn.nat).cell j) := by
  let p := equal n hn.nat
  let q (t) := Tiles.uniform (p.cell t) 2 (by decide)
  have he : (∑ b, ∑ c, W ((q i).cell b) ((q j).cell c))=W (p.cell i) (p.cell j) := by
    simp only [Tiles.sum_W_right,Tiles.sum_W_left]
  simp only [Fin.sum_univ_two,←add_assoc] at he
  exact he

end Impact.Floor
