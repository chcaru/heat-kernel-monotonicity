/-
Uniform boundedness permits varying tests in the weak initial condition,
including signed solutions. Adapted from MatrixHeat.Varying for this group.
-/
import ClassicalGroups.GroupSource

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory

theorem moving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ → E →L[ℝ] ℝ) (F : E → ℝ)
    (hL : ∀ x, Tendsto (fun j => L j x) atTop (𝓝 (F x)))
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => L j (v j)) atTop (𝓝 (F x)) := by
  obtain ⟨M,hM⟩ := banach_steinhaus (g := L) (fun y => by
    obtain ⟨C,hC⟩ := (hL y).norm.bddAbove_range
    exact ⟨C,fun j => hC (Set.mem_range_self j)⟩)
  have hd : Tendsto (fun j => L j (v j - x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ((L j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _))) ?_
    simpa using ((hv.sub_const x).norm.const_mul M)
  simpa only [map_sub,sub_add_cancel,zero_add] using hd.add (hL x)

variable {T : Anti E} [FiniteDimensional ℂ E]

def testFunctional {w : group T → ℝ} (hw : Continuous w) :
    C(↥(group T),ℝ) →L[ℝ] ℝ := by
  let L : C(↥(group T),ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ g, w g * f g ∂probability T
    map_add' := fun f q => by
      simp only [ContinuousMap.add_apply,mul_add]
      exact integral_add (integrable_prob (hw.mul f.continuous))
        (integrable_prob (hw.mul q.continuous))
    map_smul' := fun c f => by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
      simp_rw [mul_left_comm (w _) c,integral_const_mul] }
  refine L.mkContinuous (∫ g, ‖w g‖ ∂probability T) fun f => ?_
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_prob hw.norm).mul_const _)
    (Eventually.of_forall fun g => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm g) (norm_nonneg _)

theorem varying (P : group T) {w f : ℕ → group T → ℝ} {q : group T → ℝ}
    (hw : ∀ j, Continuous (w j)) (hf : ∀ j, Continuous (f j)) (hq : Continuous q)
    (hl : ∀ p : group T → ℝ, Continuous p →
      Tendsto (fun j => ∫ g, w j g * p g ∂probability T) atTop (𝓝 (p P)))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ g, ‖f j g - q g‖ ≤ ε) :
    Tendsto (fun j => ∫ g, w j g * f j g ∂probability T) atTop (𝓝 (q P)) := by
  let L := fun j => testFunctional (hw j)
  let V := fun j => (⟨f j,hf j⟩ : C(↥(group T),ℝ))
  let Q : C(↥(group T),ℝ) := ⟨q,hq⟩
  have hv : Tendsto V atTop (𝓝 Q) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hu _ (half_pos he)] with j hj
    rw [dist_eq_norm]
    exact ((ContinuousMap.norm_le _ (half_pos he).le).mpr hj).trans_lt (half_lt_self he)
  exact moving L (fun x => x P) (fun x => hl x x.continuous) hv
end Polar
end
end HeatKernel.ClassicalGroups
