/-
Density of polynomials in the folded coordinates. The integral of a
continuous function against these monomials determines it everywhere.
-/
import ClassicalGroups.Weyl

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

open MeasureTheory

variable {r : ℕ}

def coordinate (i : Fin r) : C(Chamber r, ℝ) :=
  ⟨fun u => folded u i, (continuous_apply i).comp folded_cont⟩

def evaluate (r : ℕ) : MvPolynomial (Fin r) ℝ →ₐ[ℝ] C(Chamber r, ℝ) :=
  MvPolynomial.aeval coordinate

theorem polynomial_dense (r : ℕ) :
    closure ((evaluate r).range : Set C(Chamber r, ℝ)) = Set.univ := by
  rw [← Subalgebra.topologicalClosure_coe]
  suffices (evaluate r).range.SeparatesPoints by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ this]
    rfl
  intro u v h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((folded_injective r).ne h)
  have he : evaluate r (MvPolynomial.X i) = coordinate i := MvPolynomial.aeval_X ..
  exact ⟨_,⟨_,⟨_,he⟩,rfl⟩,hi⟩

def test (D : Chamber r → ℝ) (p : C(Chamber r, ℝ)) := ∫ u, D u * p u ∂cubeMeasure r

theorem continuous_test {D : Chamber r → ℝ} (hc : Continuous D) : Continuous (test D) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine continuousAt_of_dominated (F := fun q : C(Chamber r, ℝ) => fun u => D u * q u)
    (bound := fun u => ‖D u‖ * (‖p‖+1)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun q => (hc.mul q.continuous).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt (gt_mem_nhds
      (show ‖p‖ < ‖p‖ + 1 by linarith))] with q hq
    exact ae_of_all _ fun u => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((q.norm_coe_le_norm u).trans (le_of_lt hq)) (norm_nonneg _)
  · exact integrable_cube (by fun_prop)
  · exact ae_of_all _ fun u => (continuous_const.mul (continuous_eval_const u)).continuousAt

theorem polynomial_test {D : Chamber r → ℝ} (hc : Continuous D)
    (h : ∀ K : Fin r → ℕ, (∫ u, D u * ∏ i, folded u i ^ K i ∂cubeMeasure r) = 0)
    (p : MvPolynomial (Fin r) ℝ) : test D (evaluate r p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [evaluate,MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have he (u : Chamber r) :
        ((algebraMap ℝ C(Chamber r, ℝ) c) * ∏ i, coordinate i ^ m i) u =
        c * ∏ i, folded u i ^ m i := by
      rw [ContinuousMap.mul_apply, ContinuousMap.prod_apply]
      simp only [ContinuousMap.pow_apply]
      rfl
    simp only [test,he,mul_left_comm (D _) c,integral_const_mul,h,mul_zero]
  | add p q hp hq =>
    rw [map_add,test]
    simp only [ContinuousMap.add_apply,mul_add]
    rw [integral_add (f := fun u => D u * evaluate r p u) (g := fun u => D u * evaluate r q u)
      (integrable_cube (hc.mul (evaluate r p).continuous))
      (integrable_cube (hc.mul (evaluate r q).continuous))]
    exact (congrArg₂ (· + ·) hp hq).trans (zero_add _)


theorem separate {D : Chamber r → ℝ} (hc : Continuous D)
    (h : ∀ K : Fin r → ℕ, (∫ u, D u * ∏ i, folded u i ^ K i ∂cubeMeasure r) = 0)
    (u : Chamber r) : D u = 0 := by
  have hz : IsClosed {p | test D p = 0} := isClosed_eq (continuous_test hc) continuous_const
  have hs : closure ((evaluate r).range : Set C(Chamber r, ℝ)) ⊆ {p | test D p = 0} := by
    apply hz.closure_subset_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact polynomial_test hc h p
  rw [polynomial_dense] at hs
  have he : (∫ v, D v * D v ∂cubeMeasure r) = 0 := hs (Set.mem_univ ⟨D,hc⟩)
  by_contra hn
  exact (integral_pos_of_integrable_nonneg_nonzero (μ := cubeMeasure r)
    (f := fun v => D v * D v) (hc.mul hc) (integrable_cube (hc.mul hc))
    (fun v => mul_self_nonneg _) (x := u) (mul_ne_zero hn hn)).ne' he
end
end HeatKernel.ClassicalGroups
