import Impact.Lag.Part00
import Impact.Lag.Part01
import Impact.Lag.Part02
import Impact.Lag.Part03
import Impact.Lag.Part04
import Impact.Lag.Part05
import Impact.Lag.Part06
import Impact.Lag.Part07
import Impact.Lag.Part08
import Impact.Lag.Part09
import Impact.Lag.Part10
import Impact.Lag.Part11
import Impact.Lag.Part12
import Impact.Lag.Part13
import Impact.Lag.Part14
import Impact.Lag.Part15
import Impact.Lag.Part16
import Impact.Lag.Part17
import Impact.Lag.Part18
import Impact.Lag.Part19
import Impact.Lag.Part20
import Impact.Lag.Part21
import Impact.Lag.Part22
import Impact.Lag.Part23
import Impact.Lag.Part24
import Impact.Lag.Part25
import Impact.Lag.Part26
import Impact.Lag.Part27
import Impact.Lag.Part28
import Impact.Lag.Part29
import Impact.Lag.Part30
import Impact.Lag.Part31

namespace Impact.Lag.Instance
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def tape : Data := (Data.link (Data.link (Data.link (Data.link (Data.link part00 part01) (Data.link part02 part03)) (Data.link (Data.link part04 part05) (Data.link part06 part07))) (Data.link (Data.link (Data.link part08 part09) (Data.link part10 part11)) (Data.link (Data.link part12 part13) (Data.link part14 part15)))) (Data.link (Data.link (Data.link (Data.link part16 part17) (Data.link part18 part19)) (Data.link (Data.link part20 part21) (Data.link part22 part23))) (Data.link (Data.link (Data.link part24 part25) (Data.link part26 part27)) (Data.link (Data.link part28 part29) (Data.link part30 part31)))))
noncomputable def numbers : Report := (Report.join 384 (Report.join 384 (Report.join 384 (Report.join 384 (Report.join 384 value00 value01) (Report.join 384 value02 value03)) (Report.join 384 (Report.join 384 value04 value05) (Report.join 384 value06 value07))) (Report.join 384 (Report.join 384 (Report.join 384 value08 value09) (Report.join 384 value10 value11)) (Report.join 384 (Report.join 384 value12 value13) (Report.join 384 value14 value15)))) (Report.join 384 (Report.join 384 (Report.join 384 (Report.join 384 value16 value17) (Report.join 384 value18 value19)) (Report.join 384 (Report.join 384 value20 value21) (Report.join 384 value22 value23))) (Report.join 384 (Report.join 384 (Report.join 384 value24 value25) (Report.join 384 value26 value27)) (Report.join 384 (Report.join 384 value28 value29) (Report.join 384 value30 value31)))))

theorem computed : tape.process 384 scale 0 = numbers :=
  (link_eq (link_eq (link_eq (link_eq (link_eq check00 check01) (link_eq check02 check03)) (link_eq (link_eq check04 check05) (link_eq check06 check07))) (link_eq (link_eq (link_eq check08 check09) (link_eq check10 check11)) (link_eq (link_eq check12 check13) (link_eq check14 check15)))) (link_eq (link_eq (link_eq (link_eq check16 check17) (link_eq check18 check19)) (link_eq (link_eq check20 check21) (link_eq check22 check23))) (link_eq (link_eq (link_eq check24 check25) (link_eq check26 check27)) (link_eq (link_eq check28 check29) (link_eq check30 check31)))))

theorem passed : tape.test 384 scale 2459461718255 100000000000000 = true := by
  rw [Data.test,computed]
  decide +kernel

end Impact.Lag.Instance
