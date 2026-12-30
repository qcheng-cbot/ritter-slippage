import Impact.Sheets.C0.Bound
import Impact.Sheets.C0.Proof
import Impact.Sheets.Ca.Proof
import Impact.Sheets.Cb.Proof
import Impact.Sheets.Cc.Proof
import Impact.Sheets.Cd.Proof
import Impact.Sheets.Ce.Proof
import Impact.Sheets.Cf.Proof
import Impact.Sheets.Ch.Proof
import Impact.Sheets.Ci.Proof
import Impact.Sheets.Cj.Proof
import Impact.Sheets.Ck.Proof
import Impact.Sheets.Cl.Proof
import Impact.Sheets.Cm.Proof
import Impact.Sheets.Cn.Proof
import Impact.Sheets.Co.Proof
import Impact.Sheets.Range0
import Impact.Sheets.Range1
import Impact.Sheets.Range2
import Impact.Sheets.Range3
import Impact.Sheets.Range4
import Impact.Sheets.Range5
import Impact.Sheets.Range6
import Impact.Sheets.Range7
import Impact.Sheets.Range8
import Impact.Sheets.Range9
import Impact.Sheets.Range10
import Impact.Sheets.Range11
import Impact.Sheets.Range12
import Impact.Sheets.Range13
import Impact.Sheets.Range14
import Impact.Sheets.Range15
import Impact.Sheets.Range16
import Impact.Sheets.Range17
import Impact.Sheets.Range18
import Impact.Sheets.Range19
import Impact.Sheets.Range20
import Impact.Sheets.Range21
import Impact.Sheets.Range22
import Impact.Sheets.Range23
import Impact.Sheets.Range24
import Impact.Sheets.Range25
import Impact.Sheets.Range26
import Impact.Sheets.Range27
import Impact.Sheets.Range28
import Impact.Sheets.Range29
import Impact.Sheets.Range30
import Impact.Sheets.Range31
import Impact.Sheets.Range32
import Impact.Sheets.Range33
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

open Gap.Panels
private theorem join {x y : ℝ} (d : Tile) (L : List Tile)
    (hd : d.missed x y) (hr : ∀ v ∈ L, Tile.missed v x y) :
    ∀ v ∈ d::L, Tile.missed v x y := by
  simpa only [List.forall_mem_cons] using And.intro hd hr
theorem charges {x y : ℝ} (h : AllBad nodes C0.sites x y) :
    ∀ v ∈ plateau, Tile.missed v (scale*x) (scale*y) :=
  join tile0 _ (C0.hit0 (C0.locate h)) (
  join tile1 _ (C0.hit1 (C0.locate h)) (
  join tile2 _ (C0.hit2 (C0.locate h)) (
  join tile3 _ (C0.hit3 (C0.locate h)) (
  join tile4 _ (C0.hit4 (C0.locate h)) (
  join tile5 _ (C0.hit5 (C0.locate h)) (
  join tile6 _ (C0.hit6 (C0.locate h)) (
  join tile7 _ (C0.hit7 (C0.locate h)) (
  join tile8 _ (C0.hit8 (C0.locate h)) (
  join tile9 _ (C0.hit9 (C0.locate h)) (
  join tile10 _ (C0.hit10 (C0.locate h)) (
  join tile11 _ (C0.hit11 (C0.locate h)) (
  join tile12 _ (C0.hit12 (C0.locate h)) (
  join tile13 _ (C0.hit13 (C0.locate h)) (
  join tile14 _ (C0.hit14 (C0.locate h)) (
  join tile15 _ (C0.hit15 (C0.locate h)) (
  join tile16 _ (C0.hit16 (C0.locate h)) (
  join tile17 _ (C0.hit17 (C0.locate h)) (
  join tile18 _ (C0.hit18 (C0.locate h)) (
  join tile19 _ (C0.hit19 (C0.locate h)) (
  join tile20 _ (C0.hit20 (C0.locate h)) (
  join tile21 _ (C0.hit21 (C0.locate h)) (
  join tile22 _ (C0.hit22 (C0.locate h)) (
  join tile23 _ (C0.hit23 (C0.locate h)) (
  join tile24 _ (C0.hit24 (C0.locate h)) (
  join tile25 _ (C0.hit25 (C0.locate h)) (
  join tile26 _ (Ca.hit26 (Ca.locate h)) (
  join tile27 _ (Ca.hit27 (Ca.locate h)) (
  join tile28 _ (Ca.hit28 (Ca.locate h)) (
  join tile29 _ (Ca.hit29 (Ca.locate h)) (
  join tile30 _ (Ca.hit30 (Ca.locate h)) (
  join tile31 _ (Ca.hit31 (Ca.locate h)) (
  join tile32 _ (Ca.hit32 (Ca.locate h)) (
  join tile33 _ (Ca.hit33 (Ca.locate h)) (
  join tile34 _ (Ca.hit34 (Ca.locate h)) (
  join tile35 _ (Ca.hit35 (Ca.locate h)) (
  join tile36 _ (Ca.hit36 (Ca.locate h)) (
  join tile37 _ (Ca.hit37 (Ca.locate h)) (
  join tile38 _ (Ca.hit38 (Ca.locate h)) (
  join tile39 _ (Ca.hit39 (Ca.locate h)) (
  join tile40 _ (Ca.hit40 (Ca.locate h)) (
  join tile41 _ (Ca.hit41 (Ca.locate h)) (
  join tile42 _ (Ca.hit42 (Ca.locate h)) (
  join tile43 _ (Ca.hit43 (Ca.locate h)) (
  join tile44 _ (Ca.hit44 (Ca.locate h)) (
  join tile45 _ (Ca.hit45 (Ca.locate h)) (
  join tile46 _ (Ca.hit46 (Ca.locate h)) (
  join tile47 _ (Ca.hit47 (Ca.locate h)) (
  join tile48 _ (Ca.hit48 (Ca.locate h)) (
  join tile49 _ (Cb.hit49 (Cb.locate h)) (
  join tile50 _ (Cb.hit50 (Cb.locate h)) (
  join tile51 _ (Cb.hit51 (Cb.locate h)) (
  join tile52 _ (Cb.hit52 (Cb.locate h)) (
  join tile53 _ (Cb.hit53 (Cb.locate h)) (
  join tile54 _ (Cb.hit54 (Cb.locate h)) (
  join tile55 _ (Cb.hit55 (Cb.locate h)) (
  join tile56 _ (Cb.hit56 (Cb.locate h)) (
  join tile57 _ (Cb.hit57 (Cb.locate h)) (
  join tile58 _ (Cb.hit58 (Cb.locate h)) (
  join tile59 _ (Cc.hit59 (Cc.locate h)) (
  join tile60 _ (Cc.hit60 (Cc.locate h)) (
  join tile61 _ (Cc.hit61 (Cc.locate h)) (
  join tile62 _ (Cc.hit62 (Cc.locate h)) (
  join tile63 _ (Cc.hit63 (Cc.locate h)) (
  join tile64 _ (Cc.hit64 (Cc.locate h)) (
  join tile65 _ (Cc.hit65 (Cc.locate h)) (
  join tile66 _ (Cc.hit66 (Cc.locate h)) (
  join tile67 _ (Cc.hit67 (Cc.locate h)) (
  join tile68 _ (Cc.hit68 (Cc.locate h)) (
  join tile69 _ (Cc.hit69 (Cc.locate h)) (
  join tile70 _ (Cc.hit70 (Cc.locate h)) (
  join tile71 _ (Cc.hit71 (Cc.locate h)) (
  join tile72 _ (Cd.hit72 (Cd.locate h)) (
  join tile73 _ (Cd.hit73 (Cd.locate h)) (
  join tile74 _ (Cd.hit74 (Cd.locate h)) (
  join tile75 _ (Cd.hit75 (Cd.locate h)) (
  join tile76 _ (Cd.hit76 (Cd.locate h)) (
  join tile77 _ (Cd.hit77 (Cd.locate h)) (
  join tile78 _ (Ce.hit78 (Ce.locate h)) (
  join tile79 _ (Ce.hit79 (Ce.locate h)) (
  join tile80 _ (Ce.hit80 (Ce.locate h)) (
  join tile81 _ (Ce.hit81 (Ce.locate h)) (
  join tile82 _ (Ce.hit82 (Ce.locate h)) (
  join tile83 _ (Ce.hit83 (Ce.locate h)) (
  join tile84 _ (Cf.hit84 (Cf.locate h)) (
  join tile85 _ (Cf.hit85 (Cf.locate h)) (
  join tile86 _ (Cf.hit86 (Cf.locate h)) (
  join tile87 _ (Cf.hit87 (Cf.locate h)) (
  join tile88 _ (Cf.hit88 (Cf.locate h)) (
  join tile89 _ (Ch.hit89 (Ch.locate h)) (
  join tile90 _ (Ch.hit90 (Ch.locate h)) (
  join tile91 _ (Ch.hit91 (Ch.locate h)) (
  join tile92 _ (Ch.hit92 (Ch.locate h)) (
  join tile93 _ (Ch.hit93 (Ch.locate h)) (
  join tile94 _ (Ch.hit94 (Ch.locate h)) (
  join tile95 _ (Ci.hit95 (Ci.locate h)) (
  join tile96 _ (Ci.hit96 (Ci.locate h)) (
  join tile97 _ (Ci.hit97 (Ci.locate h)) (
  join tile98 _ (Cj.hit98 (Cj.locate h)) (
  join tile99 _ (Cj.hit99 (Cj.locate h)) (
  join tile100 _ (Cj.hit100 (Cj.locate h)) (
  join tile101 _ (Cj.hit101 (Cj.locate h)) (
  join tile102 _ (Cj.hit102 (Cj.locate h)) (
  join tile103 _ (Cj.hit103 (Cj.locate h)) (
  join tile104 _ (Ck.hit104 (Ck.locate h)) (
  join tile105 _ (Ck.hit105 (Ck.locate h)) (
  join tile106 _ (Ck.hit106 (Ck.locate h)) (
  join tile107 _ (Ck.hit107 (Ck.locate h)) (
  join tile108 _ (Ck.hit108 (Ck.locate h)) (
  join tile109 _ (Ck.hit109 (Ck.locate h)) (
  join tile110 _ (Cl.hit110 (Cl.locate h)) (
  join tile111 _ (Cl.hit111 (Cl.locate h)) (
  join tile112 _ (Cl.hit112 (Cl.locate h)) (
  join tile113 _ (Cl.hit113 (Cl.locate h)) (
  join tile114 _ (Cl.hit114 (Cl.locate h)) (
  join tile115 _ (Cm.hit115 (Cm.locate h)) (
  join tile116 _ (Cm.hit116 (Cm.locate h)) (
  join tile117 _ (Cm.hit117 (Cm.locate h)) (
  join tile118 _ (Cn.hit118 (Cn.locate h)) (
  join tile119 _ (Cn.hit119 (Cn.locate h)) (
  join tile120 _ (Cn.hit120 (Cn.locate h)) (
  join tile121 _ (Cn.hit121 (Cn.locate h)) (
  join tile122 _ (Cn.hit122 (Cn.locate h)) (
  join tile123 _ (Cn.hit123 (Cn.locate h)) (
  join tile124 _ (Co.hit124 (Co.locate h)) (
  join tile125 _ (Co.hit125 (Co.locate h)) (
  join tile126 _ (Co.hit126 (Co.locate h)) (
  join tile127 _ (Co.hit127 (Co.locate h)) (
  join tile128 _ (Co.hit128 (Co.locate h)) (
  join tile129 _ (Co.hit129 (Co.locate h)) (
  join tile130 _ (Co.hit130 (Co.locate h)) (
  join tile131 _ (Co.hit131 (Co.locate h)) (
  join tile132 _ (Co.hit132 (Co.locate h)) (
    show ∀ v ∈ ([] : List Tile), Tile.missed v (scale*x) (scale*y) from by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem impossible (x y : ℝ) (h : AllBad nodes C0.sites x y) : False := by
  have hx : frame0.X x y = x := by norm_num [frame0,Frame.X]
  have hy : frame0.Y x y = y := by norm_num [frame0,Frame.Y]
  have he := C0.locate h
  rw [hx,hy] at he
  exact Cone.complete checked (charges h) (C0.restricted he)

end Impact.Sheets
