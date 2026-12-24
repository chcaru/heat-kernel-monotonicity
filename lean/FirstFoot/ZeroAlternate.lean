/-
Cyclic sign changes force an entire degree of distinct zeros.
-/
import FirstFoot.ZeroLift

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n m r σ : ℕ} {t y : ℝ} {f : ℝ → ℝ}

def Alternates (n : ℕ) (t : ℝ) (f : ℝ → ℝ) :=
  ∃ x : ℕ → ℝ, x n = x 0 + 2*t ∧
    ∀ i, i < n → x i < x (i+1) ∧ f (x i) * f (x (i+1)) < 0

theorem Alternates.lift (ha : Alternates n t f) (hn : 0 < n) (hc : Continuous f)
    (he : ∀ x, f (x+2*t) = 0 ↔ f x = 0) :
    (∃ x, f x ≠ 0) ∧ ∃ X, OrderedLift n t X ∧ ∀ j, f (X j) = 0 := by
  obtain ⟨x,hx,hs⟩ := ha
  refine ⟨⟨x 0,fun h => ?_⟩,?_⟩
  · have h0 := (hs 0 hn).2
    simp [h] at h0
  have hh (i : ℕ) : ∃ z, i < n → z ∈ Set.Ioo (x i) (x (i+1)) ∧ f z = 0 := by
    by_cases hi : i < n
    · obtain ⟨hi',hz⟩ := hs i hi
      suffices (0:ℝ) ∈ f '' Set.Ioo (x i) (x (i+1)) by
        obtain ⟨z,hz⟩ := this
        exact ⟨z,fun _ => hz⟩
      rcases mul_neg_iff.mp hz with h|h
      · exact intermediate_value_Ioo' hi'.le hc.continuousOn ⟨h.2,h.1⟩
      exact intermediate_value_Ioo hi'.le hc.continuousOn h
    exact ⟨0,fun h => (hi h).elim⟩
  choose u hu using hh
  refine ⟨extend n t u,extend_ordered hn (fun i hi =>
    (hu i (by omega)).1.2.trans (hu (i+1) hi).1.1) ?_,?_⟩
  · have ht := (hu (n-1) (by omega)).1.2
    rw [Nat.sub_add_cancel hn,hx] at ht
    exact ht.trans (add_lt_add_left (hu 0 hn).1.1 _)
  refine all_indices (p := fun j => f (extend n t u j) = 0) hn ?_ ?_
  · intro i
    rw [extend_shift hn,he]
  intro i hi
  rw [extend_first _ hi]
  exact (hu i hi).2

theorem even_shift (m r σ : ℕ) (ht : 0 < t) (y : ℝ) :
    (bank m (σ+2) y r).eval t = (bank m σ y r).eval t := by
  funext x
  rw [coefficient_value m r (σ+2) ht 0,coefficient_value m r σ ht 0,coefficient_period]

theorem at_time (ht : 0 < t) (hn : 0 < m+r)
    (ha : Alternates (m+r) t ((bank m (m+r) y r).eval t)) :
    ∃ X, Roots m r (m+r+1) y ht X := by
  rw [← even_shift _ _ _ ht] at ha
  obtain ⟨h0,X,hr,hx⟩ := ha.lift hn (continuous_iff_continuousAt.mpr
    fun x => (Heat.derivative _ ht x).continuousAt) (fun x => by
      rw [columns_period (columns _ _ _ _) ht,mul_eq_zero,or_iff_right (by positivity)])
  exact roots_exist _ _ _ _ ht hr hx h0

end ThetaRows

end
end HeatKernel.FirstFoot
