/-
Enclose the three actual jet amplitudes and the first time derivative of the leading amplitude.
-/
import ClassicalGroups.IntervalExponential

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

variable {p : Plan} {h : ℕ} {cs : Rows}

theorem small_rem (ht : (n:ℝ) ≤ T) : remSize n T ≤ 1/100000000000 := by
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))

theorem approx_ok (m : ℕ) (hw : 0 < weight m h) (ha : Covers a x)
    (hb : Covers b (exp (-2*x))) (cs : Rows) :
    Covers (approx m (weight m h) a b cs) (estimate m h cs x) := by
  have he := ((pt_ok ((-1:ℤ)^m)).mul (ha.eval hb cs)).divide hw
  simpa [approx,estimate] using he

theorem approx_deriv (m : ℕ) (hw : 0 < weight m h) (ha : Covers a x)
    (hb : Covers b (exp (-2*x))) (cs : Rows) :
    Covers (approx m (weight m h) a b (liftRows (-2) 0 cs)) (deriv (estimate m h cs) x) := by
  have he : estimate m h cs = fun t => (-1:ℝ)^m*series cs t / weight m h := rfl
  rw [he,deriv_div_const,deriv_const_mul_field,(series_diff cs x).deriv]
  exact approx_ok m hw ha hb _

theorem enclose_ok (hp : p.represents h cs) (hu : reserves p.m p.R = true)
    (ht : (p.dimension:ℝ) ≤ T) (ha : Covers a T) (hb : Covers b (exp (-2*T))) :
    Covers (enclose p.m (weight p.m h) a b cs) (actual p.m h T) := by
  have h1 := (controls hp hu ht).val.trans (small_rem ht)
  rw [split_series hp,Pi.add_apply]
  refine (approx_ok _ (weight_pos (Plan.budget_ok hp.2.1).2.1) ha hb _).add
    (symmetric_ok (by decide) ?_)
  norm_num;exact h1

theorem derivative_ok (hp : p.represents h cs) (hu : reserves p.m p.R = true)
    (ht : (p.dimension:ℝ) ≤ T) (ha : Covers a T) (hb : Covers b (exp (-2*T))) :
    Covers (approx p.m (weight p.m h) a b (liftRows (-2) 0 cs) + pt 64*symmetric 100000000000)
      (deriv (actual p.m h) T) := by
  have e := controls hp hu ht
  have h1 := e.first.trans (mul_le_mul_of_nonneg_left (small_rem ht) (by norm_num))
  rw [split_series hp,deriv_add ((estimated_diff _ _ _).1 T) e.smooth]
  refine (approx_deriv _ (weight_pos (Plan.budget_ok hp.2.1).2.1) ha hb _).add ?_
  have h2 := (pt_ok 64).mul (symmetric_ok (x:=deriv (err p.m h cs) T / 64)
    (show 0 < 100000000000 by decide) (by rw [abs_div];norm_num;linarith))
  norm_num at h2
  convert h2 using 1
  ring
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
