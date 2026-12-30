import Impact.Rank.Coords
/-! Exact homogeneous profile calculations in fourth-root time. -/
noncomputable section
namespace Impact.Rank
open Gap Gap.Panels Packed

def Packed.sc (a : ℤ) (p : Packed) := (coeff a).mul p

theorem Packed.Holds.sc {k d : ℕ} {u v x : ℝ} {p : Packed}
    (h : Holds k u v d p x) (a : ℤ) : Holds k u v d (p.sc a) (a*x) := by
  simpa only [Nat.zero_add] using (Holds.cn k u v a).mul h

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def shape (n q : Packed) :=
  (((((((((((((n.pow 0).mul (q.pow 10)).sc (5022522061)).add
    (((n.pow 1).mul (q.pow 9)).sc (53138905516))).add
    (((n.pow 2).mul (q.pow 8)).sc (-214296648821))).add
    (((n.pow 3).mul (q.pow 7)).sc (4057645127712))).add
    (((n.pow 4).mul (q.pow 6)).sc (-5045672153102))).add
    (((n.pow 5).mul (q.pow 5)).sc (10175813513368))).add
    (((n.pow 6).mul (q.pow 4)).sc (-2560721609050))).add
    (((n.pow 7).mul (q.pow 3)).sc (3127905947968))).add
    (((n.pow 8).mul (q.pow 2)).sc (147578933297))).add
    (((n.pow 9).mul (q.pow 1)).sc (143051730012))).add
    (((n.pow 10).mul (q.pow 0)).sc (7823917791)))

theorem shape_ok {k : ℕ} {u v t s : ℝ} {n q : Packed}
    (hn : Holds k u v 4 n (s^4*t)) (hq : Holds k u v 4 q (s^4*(1-t))) :
    Holds k u v 40 (shape n q) (s^40*10000000000*baseline t) := by
  have h := (((((((((((((hn.pow 0).mul (hq.pow 10)).sc (5022522061)).add
    (((hn.pow 1).mul (hq.pow 9)).sc (53138905516))).add
    (((hn.pow 2).mul (hq.pow 8)).sc (-214296648821))).add
    (((hn.pow 3).mul (hq.pow 7)).sc (4057645127712))).add
    (((hn.pow 4).mul (hq.pow 6)).sc (-5045672153102))).add
    (((hn.pow 5).mul (hq.pow 5)).sc (10175813513368))).add
    (((hn.pow 6).mul (hq.pow 4)).sc (-2560721609050))).add
    (((hn.pow 7).mul (hq.pow 3)).sc (3127905947968))).add
    (((hn.pow 8).mul (hq.pow 2)).sc (147578933297))).add
    (((hn.pow 9).mul (hq.pow 1)).sc (143051730012))).add
    (((hn.pow 10).mul (hq.pow 0)).sc (7823917791)))
  convert h using 1
  unfold baseline
  push_cast
  ring

def elevation (n q : Packed) :=
  ((((((((((((((((((((((((((((((((((((n.pow 0).mul (q.pow 33)).sc (4576508635)).add
    (((n.pow 1).mul (q.pow 32)).sc (418458888285))).add
    (((n.pow 2).mul (q.pow 31)).sc (-9891357115936))).add
    (((n.pow 3).mul (q.pow 30)).sc (789793472287648))).add
    (((n.pow 4).mul (q.pow 29)).sc (-39435220992294408))).add
    (((n.pow 5).mul (q.pow 28)).sc (1339719968685143112))).add
    (((n.pow 6).mul (q.pow 27)).sc (-28514637970890722432))).add
    (((n.pow 7).mul (q.pow 26)).sc (392144667139538587392))).add
    (((n.pow 8).mul (q.pow 25)).sc (-3494935123013720809660))).add
    (((n.pow 9).mul (q.pow 24)).sc (19588596151172760745692))).add
    (((n.pow 10).mul (q.pow 23)).sc (-59327538042744191202528))).add
    (((n.pow 11).mul (q.pow 22)).sc (-549196250569537634720))).add
    (((n.pow 12).mul (q.pow 21)).sc (886721479265480908628264))).add
    (((n.pow 13).mul (q.pow 20)).sc (-4495440074734276864226664))).add
    (((n.pow 14).mul (q.pow 19)).sc (13169952758165086495939392))).add
    (((n.pow 15).mul (q.pow 18)).sc (-26680876131935586501238976))).add
    (((n.pow 16).mul (q.pow 17)).sc (39733200763454761648156274))).add
    (((n.pow 17).mul (q.pow 16)).sc (-44801863904899036550426914))).add
    (((n.pow 18).mul (q.pow 15)).sc (38892063261589995441167392))).add
    (((n.pow 19).mul (q.pow 14)).sc (-26246049558719756314865568))).add
    (((n.pow 20).mul (q.pow 13)).sc (13841226739820861014848648))).add
    (((n.pow 21).mul (q.pow 12)).sc (-5714864217358126543485128))).add
    (((n.pow 22).mul (q.pow 11)).sc (1845729624191774159389952))).add
    (((n.pow 23).mul (q.pow 10)).sc (-464658945835428588947840))).add
    (((n.pow 24).mul (q.pow 9)).sc (90628919914845810004452))).add
    (((n.pow 25).mul (q.pow 8)).sc (-13571908596799883363268))).add
    (((n.pow 26).mul (q.pow 7)).sc (1541735619874416046816))).add
    (((n.pow 27).mul (q.pow 6)).sc (-130608904878810035808))).add
    (((n.pow 28).mul (q.pow 5)).sc (8085294727181336280))).add
    (((n.pow 29).mul (q.pow 4)).sc (-353092279984847000))).add
    (((n.pow 30).mul (q.pow 3)).sc (10724645862725696))).add
    (((n.pow 31).mul (q.pow 2)).sc (-192478709043392))).add
    (((n.pow 32).mul (q.pow 1)).sc (3102906191627))).add
    (((n.pow 33).mul (q.pow 0)).sc (1215744045)))

theorem elevation_ok {k : ℕ} {u v t s : ℝ} {n q : Packed}
    (hn : Holds k u v 4 n (s^4*t)) (hq : Holds k u v 4 q (s^4*(1-t))) :
    Holds k u v 132 (elevation n q) (s^132*10000000000*weightPoly t) := by
  have h := ((((((((((((((((((((((((((((((((((((hn.pow 0).mul (hq.pow 33)).sc (4576508635)).add
    (((hn.pow 1).mul (hq.pow 32)).sc (418458888285))).add
    (((hn.pow 2).mul (hq.pow 31)).sc (-9891357115936))).add
    (((hn.pow 3).mul (hq.pow 30)).sc (789793472287648))).add
    (((hn.pow 4).mul (hq.pow 29)).sc (-39435220992294408))).add
    (((hn.pow 5).mul (hq.pow 28)).sc (1339719968685143112))).add
    (((hn.pow 6).mul (hq.pow 27)).sc (-28514637970890722432))).add
    (((hn.pow 7).mul (hq.pow 26)).sc (392144667139538587392))).add
    (((hn.pow 8).mul (hq.pow 25)).sc (-3494935123013720809660))).add
    (((hn.pow 9).mul (hq.pow 24)).sc (19588596151172760745692))).add
    (((hn.pow 10).mul (hq.pow 23)).sc (-59327538042744191202528))).add
    (((hn.pow 11).mul (hq.pow 22)).sc (-549196250569537634720))).add
    (((hn.pow 12).mul (hq.pow 21)).sc (886721479265480908628264))).add
    (((hn.pow 13).mul (hq.pow 20)).sc (-4495440074734276864226664))).add
    (((hn.pow 14).mul (hq.pow 19)).sc (13169952758165086495939392))).add
    (((hn.pow 15).mul (hq.pow 18)).sc (-26680876131935586501238976))).add
    (((hn.pow 16).mul (hq.pow 17)).sc (39733200763454761648156274))).add
    (((hn.pow 17).mul (hq.pow 16)).sc (-44801863904899036550426914))).add
    (((hn.pow 18).mul (hq.pow 15)).sc (38892063261589995441167392))).add
    (((hn.pow 19).mul (hq.pow 14)).sc (-26246049558719756314865568))).add
    (((hn.pow 20).mul (hq.pow 13)).sc (13841226739820861014848648))).add
    (((hn.pow 21).mul (hq.pow 12)).sc (-5714864217358126543485128))).add
    (((hn.pow 22).mul (hq.pow 11)).sc (1845729624191774159389952))).add
    (((hn.pow 23).mul (hq.pow 10)).sc (-464658945835428588947840))).add
    (((hn.pow 24).mul (hq.pow 9)).sc (90628919914845810004452))).add
    (((hn.pow 25).mul (hq.pow 8)).sc (-13571908596799883363268))).add
    (((hn.pow 26).mul (hq.pow 7)).sc (1541735619874416046816))).add
    (((hn.pow 27).mul (hq.pow 6)).sc (-130608904878810035808))).add
    (((hn.pow 28).mul (hq.pow 5)).sc (8085294727181336280))).add
    (((hn.pow 29).mul (hq.pow 4)).sc (-353092279984847000))).add
    (((hn.pow 30).mul (hq.pow 3)).sc (10724645862725696))).add
    (((hn.pow 31).mul (hq.pow 2)).sc (-192478709043392))).add
    (((hn.pow 32).mul (hq.pow 1)).sc (3102906191627))).add
    (((hn.pow 33).mul (hq.pow 0)).sc (1215744045)))
  convert h using 1
  unfold weightPoly
  push_cast
  ring

end Impact.Rank
