/-
The fixed-degree short-time expansion, with uniform error after a u derivative.
-/
import ClassicalGroups.FootConstant

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def shift (m : ℕ) (u : ℝ) := ↑(m+1:ℕ)*u-1
def spatial (p : ℕ) (T u : ℝ) := remainderR p T (shift (p+1) u)

theorem energy_eq (m : ℕ) (u : ℝ) :
    energy m (shift m u) = (m-1:ℝ)*u^2+(u-1)^2+(1-m*u)^2 := by
  unfold energy shift
  push_cast
  field_simp
  ring

theorem shift_foot (hm : 0 < m) : shift m (foot m) = foot m := by
  unfold shift foot
  push_cast
  field_simp
  ring

theorem shift_deriv (m : ℕ) (u : ℝ) : HasDerivAt (shift m) ↑(m+1:ℕ) u := by
  simpa only [mul_one] using! (((hasDerivAt_id' u).const_mul (↑(m+1:ℕ):ℝ)).sub_const 1)

theorem spatial_bound (w : Bounds p T R A) (h : shift (p+1) x ∈ Metric.ball (foot (p+1)) R) :
    AnalyticAt ℝ (spatial p T) x ∧ |spatial p T x| ≤ A/T ∧
      |deriv (spatial p T) x| ≤ A*↑(p+1+1:ℕ)/T := by
  have hs := w.size _ h
  have ha := w.regular _ h
  refine ⟨ha.comp (show AnalyticAt ℝ (shift (p+1)) x by unfold shift;fun_prop),hs.1,?_⟩
  have hd := ha.differentiableAt.hasDerivAt.comp x (shift_deriv _ x)
  change |deriv (remainderR p T ∘ shift (p+1)) x| ≤ _
  rw [hd.deriv,abs_mul,Nat.abs_cast,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hs.2 (by positivity)

theorem fixed_degree (hp : 3 ≤ p+1) :
    ∃ U ∈ 𝓝 (foot (p+1)), ∃ C > (0:ℝ), ∀ᶠ T in atTop,
    0 < constant p T ∧ deriv (Layer.edgeF (p+1) T) (foot (p+1)) < 0 ∧
    ∀ u ∈ U, Layer.edgeF (p+1) T u =
      constant p T * exp (-T*((p:ℝ)*u^2+(u-1)^2+(1-(p+1:ℕ)*u)^2)) * T^p *
        (basis p (shift (p+1) u) + spatial p T u) ∧
      AnalyticAt ℝ (spatial p T) u ∧
      |spatial p T u| ≤ C/T ∧ |deriv (spatial p T) u| ≤ C/T := by
  obtain ⟨R,hR,A,hA,h⟩ := cold_bounds hp
  have hu : ContinuousAt (shift (p+1)) (foot (p+1)) := (shift_deriv _ _).continuousAt
  have he : Metric.ball (foot (p+1)) R ∈ 𝓝 (shift (p+1) (foot (p+1))) := by
    rw [shift_foot (by omega)]
    exact Metric.ball_mem_nhds _ hR
  refine ⟨_,hu.preimage_mem_nhds he,A*↑(p+1+1:ℕ),by positivity,?_⟩
  filter_upwards [h] with T w
  have ht := w.positive
  refine ⟨constant_pos _ ht,?_,?_⟩
  · rw [foot,Layer.F_deriv (by omega) ht]
    exact mul_neg_of_pos_of_neg (by positivity) (Layer.derivative_negative hp ht)
  intro u hu
  obtain ⟨hd,hl,hr⟩ := spatial_bound w hu
  refine ⟨?_,hd,hl.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hA.le (by exact_mod_cast Nat.succ_pos (p+1))) ht.le),hr⟩
  change K (p+1) T (shift (p+1) u) = _
  rw [factor _ ht (w.nozero _ hu),energy_eq,spatial]
  simp
end
end HeatKernel.FirstFoot.Cold
