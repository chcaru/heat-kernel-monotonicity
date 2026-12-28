/-
Connect the third and fourth spatial signs to the full normalized jet series.
-/
import ClassicalGroups.GradientInterval

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

open EdgeJets (speed d2 d4 bend)

def cubic (m : ℕ) (T : ℝ) := 6*actual m 3 T + (speed m T^3 + 3*speed m T*d2 m T)*actual m 0 T
def fourth (m : ℕ) (T : ℝ) := 24*actual m 4 T -
  (speed m T^4 + 6*speed m T^2*d2 m T + d4 m T)*actual m 0 T +
    4*speed m T*cubic m T

theorem two : Covers (pt 2) 2 := by simpa using pt_ok 2
theorem three : Covers (pt 3) 3 := by simpa using pt_ok 3
theorem four : Covers (pt 4) 4 := by simpa using pt_ok 4
theorem six : Covers (pt 6) 6 := by simpa using pt_ok 6
theorem twentyfour : Covers (pt 24) 24 := by simpa using pt_ok 24

theorem second_ok (m : ℕ) (ha : Covers a T) :
    Covers (pt 2*a*(pt 1-(pt 1).divide (m+1)) - (pt m*circle).divide 3) (d2 m T) := by
  have h := ((two.mul ha).mul (one.sub (one.divide (Nat.succ_pos m)))).sub
    (((point m).mul circle_ok).divide (show 0 < 3 by decide))
  convert h using 1
  rw [d2,bend,EarlyPeak.s2_exact]
  push_cast
  ring

theorem fourth_ok (m : ℕ) (ha : Covers a (d2 m T)) :
    Covers (pt 3*a*a - (pt 2*pt m*circle*circle).divide 15) (d4 m T) := by
  have h := ((three.mul ha).mul ha).sub
    ((((two.mul (point m)).mul circle_ok).mul circle_ok).divide (show 0 < 15 by decide))
  convert h using 1
  rw [d4,EarlyPeak.s2_exact,EarlyPeak.s4_exact]
  push_cast
  ring

variable {p : Plan} {cs ds es : Rows}

theorem spatial_ok (hp : p.represents 0 cs) (hd : p.represents 3 ds)
    (he : p.represents 4 es) (hu : reserves p.m p.R = true)
    (ht : (p.dimension:ℝ) ≤ T) (ha : Covers a T) (hi : T ≤ 128) :
    Covers (spatial (pack p.m cs ds es) a).1 (cubic p.m T) ∧
    Covers (spatial (pack p.m cs ds es) a).2 (fourth p.m T) := by
  have hv := ha.exp ((span_of hu ht).pos.le) hi
  have h0 := enclose_ok hp hu ht ha hv
  have h3 := enclose_ok hd hu ht ha hv
  have h4 := enclose_ok he hu ht ha hv
  have hq := (two.mul ha).divide (Nat.succ_pos p.m)
  have hh := second_ok p.m ha
  have hf := fourth_ok p.m hh
  have hj := (six.mul h3).add (((hq.pow 3).add ((three.mul hq).mul hh)).mul h0)
  exact ⟨hj,((twentyfour.mul h4).sub ((((hq.pow 4).add
    ((six.mul (hq.pow 2)).mul hh)).add hf).mul h0)).add ((four.mul hq).mul hj)⟩
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
