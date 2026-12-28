/-
Connect the numerical first-derivative expression to the scaled time derivative.
-/
import ClassicalGroups.IntervalAmplitude

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

variable {p : Plan} {cs ds es : Rows}

def pack (m : ℕ) (cs ds es : Rows) : Input :=
  ⟨m,weight m 0,weight m 3,weight m 4,cs,ds,es⟩

theorem drift_ok (n : ℕ) (hn : 0 < n) (ha : Covers a T) :
    let z := pt (n:ℤ)
    let s := z*z-pt 1
    Covers ((s*a).divide 2 - (z*s*circle).divide 12 - (pt 1-(pt 1).divide n)*(a*a))
      (drift n (π^2) T) := by
  have hz := point n
  have hs := (hz.mul hz).sub one
  have he := (((hs.mul ha).divide (show 0 < 2 by decide)).sub
    (((hz.mul hs).mul circle_ok).divide (show 0 < 12 by decide))).sub
      ((one.sub (one.divide hn)).mul (ha.mul ha))
  dsimp only
  convert he using 1
  unfold drift
  push_cast
  ring

theorem gradient_ok (hp : p.represents 0 cs) (hu : reserves p.m p.R = true)
    (ht : (p.dimension:ℝ) ≤ T) (ha : Covers a T) (hi : T ≤ 128) :
    Covers (gradient (pack p.m cs ds es) a) (score p.dimension (π^2) (actual p.m 0) T) := by
  have hv := ha.exp ((span_of hu ht).pos.le) hi
  have hs := drift_ok (p.m+1) (by omega) ha
  rw [score,sq T]
  exact (hs.mul (enclose_ok hp hu ht ha hv)).add ((ha.mul ha).mul (derivative_ok hp hu ht ha hv))

def pointAt (k : ℕ) : ℝ := k / 10^8

theorem segment_ok (hl : pointAt i ≤ T) (hr : T ≤ pointAt j) : Covers (segment i j) T := by
  unfold pointAt at hl hr
  have h0 : (0:ℝ) < 10^8 := by positivity
  have he := (range i j (x:=T*10^8)
    (by push_cast;exact ⟨(div_le_iff₀ h0).mp hl,(le_div_iff₀ h0).mp hr⟩)).divide
      (show 0 < 10^8 by decide)
  norm_num [segment] at he ⊢
  exact he
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
