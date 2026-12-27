/-
After subtracting any retained lifts, a strict gap in the squared
norm beats every fixed polynomial in inverse time. This also gives
an upper bound at the cut locus, where several shortest lifts tie.
-/
import CommonRay.Bounds

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open Radial (normSq minimal)
variable {u : Vec n} {b c T : ℝ} {F : ℝ → ℝ}

def errorScale (u : Vec n) (b T : ℝ) :=
  T^(∑ i, orders u i) * exp ((1-T)*b) * (∑' v : Fiber n 0, table u (orders u) v.val)

theorem error_bound (ht : 1 ≤ T) {p : Fiber n 0 → ℝ} {P : ℝ} (hp : HasSum p P)
    (hb : ∀ v : Fiber n 0, p v = lifted (orders u) T u v.val ∨
      (p v = 0 ∧ b ≤ normSq (move u v.val))) :
    |level (orders u) T u 0 - P| ≤ errorScale u b T := by
  have hs := (summation (orders u) u (zero_lt_one.trans_le ht) 0).sub hp
  have hh := ((table_sum u (orders u)).subtype (fun v => ∑ i, v i = 0)).hasSum.mul_left
    (T^(∑ i, orders u i) * exp ((1-T)*b))
  rw [← Real.norm_eq_abs]
  refine hs.norm_le_of_bounded hh fun v => ?_
  rcases hb v with h | ⟨h,hv⟩
  · rw [h,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans ht) _) (exp_pos _).le)
      (table_nonneg _ _ _)
  rw [h,sub_zero,Real.norm_eq_abs]
  exact (table_bound u (orders u) ht _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv
      (sub_nonpos.mpr ht))) (pow_nonneg (zero_le_one.trans ht) _)) (table_nonneg _ _ _))

theorem error_rate (hc : c < b) (k : ℕ)
    (hb : ∀ T, 1 ≤ T → |F T| ≤ errorScale u b T) :
    Tendsto (fun T => T^k * exp (c*T) * F T) atTop (𝓝 0) := by
  let d := ∑ i, orders u i
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k+d:ℕ) (b-c) (sub_pos.mpr hc)
  have hl := (he.mul_const (exp b)).mul_const
    (∑' v : Fiber n 0, table u (orders u) v.val)
  simp only [zero_mul,rpow_natCast] at hl
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (1:ℝ),hl.eventually (gt_mem_nhds hε)] with T ht h
  have ht' := zero_le_one.trans ht
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ T^k * exp (c*T))]
  refine (mul_le_mul_of_nonneg_left (hb T ht) (by positivity)).trans_lt (lt_of_eq_of_lt ?_ h)
  simp only [errorScale,d,pow_add]
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (exp (c*T)),mul_assoc (T^k * _),
    ← exp_add,mul_assoc _ (exp (-(b-c)*T)) (exp b),← exp_add]
  ring_nf

theorem upper_level (hu : minimal u) (hc : c < normSq u) (k : ℕ) :
    Tendsto (fun T => T^k * exp (c*T) * level (orders u) T u 0) atTop (𝓝 0) := by
  apply error_rate (u := u) hc k
  intro T ht
  simpa only [sub_zero] using
    error_bound (u := u) (b := normSq u) ht (show HasSum (fun _ : Fiber n 0 => (0:ℝ)) 0 from hasSum_zero)
      (fun v => Or.inr ⟨rfl,hu.2 v.val v.property⟩)

theorem tail_level (hu : minimal u) {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1) :
    let w := s • u
    Tendsto (fun T => exp (normSq w*T) *
      (level (orders w) T w 0 - lifted (orders w) T w 0)) atTop (𝓝 0) := by
  classical
  let w := s • u
  let z : Fiber n 0 := ⟨0,by simp⟩
  have hc : normSq w < normSq w + (1-s)*2 := by linarith
  have hh (T : ℝ) (ht : 1 ≤ T) :
      |level (orders w) T w 0 - lifted (orders w) T w 0| ≤ errorScale w (normSq w + (1-s)*2) T := by
    apply error_bound ht (hasSum_ite_eq z (lifted (orders w) T w 0))
    intro v
    by_cases h : v = z
    · subst v
      exact Or.inl (if_pos rfl)
    refine Or.inr ⟨if_neg h,?_⟩
    have hv := MatrixHeat.lift_cost v.property (fun he => h (Subtype.ext he))
    have he := Lattice.separation hu hs v.val v.property
    exact le_sub_iff_add_le'.mp ((mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h1.le)).trans he)
  simpa only [pow_zero,one_mul] using error_rate hc 0 hh

end
end HeatKernel.FirstFoot.CommonRay
