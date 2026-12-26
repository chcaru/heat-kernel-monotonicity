/-
At the zero endpoint the cycle is uniform, with a bound independent of the chosen residue and turn.
-/
import FirstFoot.SignedCycle
import FirstFoot.CoolSmall

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open SlopeLimit

variable {m j k : ℕ} {D T : ℝ}

theorem uniform_bound (hm : 0 < m) (ht : 0 < T) (hD : D ∈ Ioo (0:ℝ) 1) (i : ℤ) :
    |mass m D T i - 1/(m+1)| ≤ m/(m+1:ℝ) * SlopeLimit.factor (m+1) T := by
  have h1 := oscillation hm ht hD.1 hD.2 i (i+1)
  have h2 := oscillation hm ht hD.1 hD.2 (i+1) i
  have he : mass m D T i - 1/(m+1) =
      (adjusted m T D i - adjusted m T D (i+1))/(2*T) := by
    unfold mass accumulated adjusted step
    push_cast
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*T),div_le_iff₀ (by positivity)]
  rw [show m/(m+1:ℝ) * SlopeLimit.factor (m+1) T * (2*T) =
    (m:ℝ)*step (m+1) T*SlopeLimit.factor (m+1) T by rw [step,Nat.cast_succ]; ring]
  exact abs_sub_le_iff.mpr ⟨h2,h1⟩

theorem factor_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (SlopeLimit.factor n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t^4*exp (2*Cooling.q n)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0)
      (a := (0:ℝ)))).pow 4).mul_const (exp (2*Cooling.q n)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => (exp_pos _).le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hu := mul_le_mul_of_nonneg_right (Cooling.factor_small hn ht) (exp_pos (2*Cooling.q n)).le
  rw [Cooling.factor,← exp_add] at hu
  rw [SlopeLimit.factor]
  convert hu using 2
  ring

theorem uniform (hm : 0 < m) {y : ℝ → ℝ} (hy : ∀ t, 0 < t → y t ∈ Ioo (0:ℝ) 1)
    (i : ℝ → ℤ) :
    Tendsto (fun t => mass m (y t) t (i t)) (𝓝[>] (0:ℝ)) (𝓝 (1/(m+1:ℝ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (factor_zero (m+1) (by omega)).const_mul ((m:ℝ)/(m+1))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs]
  exact uniform_bound hm ht (hy t ht) _

end SignedChange

end
end HeatKernel.FirstFoot
