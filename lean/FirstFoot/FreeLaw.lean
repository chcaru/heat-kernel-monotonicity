/-
An unconditional integer law of full support from the adjacent minor at one time.
-/
import FirstFoot.FreeTails

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pinning.Window

open IntegerLaw Laurent RayCount Contour Sampling

variable {m n r : ℕ} {T a b : ℝ} (w : Window m n r T)

theorem vacant_strict : StrictMono w.vacant := by
  let q := w.triple
  have hr : Full (q.V.plus q.R) := (poles_full w.hx w.ht w.hi).left _
  have hp : 0 < q.H.hit (q.V.plus q.R) := by rw [q.hitH]; exact q.pos
  intro i j hij
  have h := ordered_extract w.hy w.ht w.c hr hij
  dsimp only at h
  rw [vacancy_extract,vacancy_extract] at h
  exact div_lt_div_of_pos_right h hp

theorem strict (A : Deformation w.P) (hb : 0 < b) (hw : w.minor A.B b) :
    StrictMono (w.pin A.B) := by
  intro i j hij
  have he := mul_lt_mul_of_pos_left (w.vacant_strict hij) (w.mixture_fraction A hb hw).1
  have hv := hasSum_le (fun k => mul_le_mul_of_nonneg_left
    (show vacancy w.Y (w.X k) i ≤ vacancy w.Y (w.X k) j from
      one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (exp_le_exp.mpr
          (sub_le_sub_left (w.hy.strict.monotone hij.le) _)) _)) (w.strict_weight A hb hw k).le)
    (w.cdf A hw i) (w.cdf A hw j)
  linarith only [he,hv]

theorem at_zero (A : Deformation w.P) (hw : w.minor A.B b) (j : ℤ) :
    Evaluates (w.Y j-w.c) (wronskian w.P A.B) 0 := by
  obtain ⟨v,hv⟩ := eval_bits w.hz w.ht w.c (w.Y j)
  have he := (((eval_zero w.hy w.ht w.c j).mul hv).scale b)
  rw [zero_mul,mul_zero] at he
  unfold minor at hw
  rw [hw]
  exact he

theorem derivative (A : Deformation w.P) (hw : w.minor A.B b) (j : ℤ) :
    HasDerivAt (A.tau (w.Y j-w.c)) (-w.pin A.B j) 0 := by
  obtain ⟨u,hu,hp,hd⟩ := eval_base w.hx w.ht w.c (w.Y j)
  have h := A.derivative hu hp hd (w.at_zero A hw j)
  rw [neg_sub] at h
  exact h

theorem law (A : Deformation w.P) (hb : 0 < b) (hw : w.minor A.B b) :
    ∃ q : IntegerLaw, q.Full ∧ q.cdf = w.pin A.B ∧
      ∀ j, HasDerivAt (A.tau (w.Y j-w.c)) (-q.cdf j) 0 := by
  have hm := w.strict A hb hw
  let q := CDF.law hm.monotone (w.integrable A hw)
  have he : q.cdf = w.pin A.B := CDF.recover _ _
  exact ⟨q,fun k => sub_pos.mpr (hm (show k-1 < k by omega)),he,
    fun j => by rw [he]; exact w.derivative A hw j⟩

end Pinning.Window

end
end HeatKernel.FirstFoot
