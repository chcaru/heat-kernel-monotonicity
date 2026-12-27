/-
Two roots for a strictly concave function with zero initial value,
positive initial slope, and a negative value at the right endpoint.
-/
import FootCurvature.ChordLimit
import FootCurvature.Scale

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}
variable {a b v : ℝ}
variable {c δ : ℝ} {F G : ℝ → ℝ}

structure Pattern (F G : ℝ → ℝ) (δ a b : ℝ) : Prop where
  positive : 0 < a
  ordered : a < b
  inside : b < δ
  slopeZero : G a = 0
  valueZero : F b = 0
  slopePos : ∀ v ∈ Set.Ioc 0 δ, 0 < G v ↔ v < a
  slopeNeg : ∀ v ∈ Set.Ioc 0 δ, G v < 0 ↔ a < v
  valuePos : ∀ v ∈ Set.Ioc 0 δ, 0 < F v ↔ v < b
  valueNeg : ∀ v ∈ Set.Ioc 0 δ, F v < 0 ↔ b < v

theorem roots (hd : 0 < δ) (hG : StrictAntiOn G (Set.Icc 0 δ))
    (hc : ContinuousOn G (Set.Icc 0 δ)) (hdv : ∀ x, HasDerivAt F (G x) x)
    (h₀ : F 0 = 0) (hg : 0 < G 0) (hg' : G δ < 0) (hf : F δ < 0) :
    ∃ a b, Pattern F G δ a b := by
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc' hd.le hc
    (show (0:ℝ) ∈ Set.Icc (G δ) (G 0) from ⟨hg'.le,hg.le⟩)
  have hap : 0 < a := ha.1.lt_of_ne fun h => hg.ne (h.symm ▸ ha'.symm)
  have hal : a < δ := ha.2.lt_of_ne fun h => hg'.ne (h ▸ ha')
  have hp (x) (hx : x ∈ Set.Icc (0:ℝ) δ) : 0 < G x ↔ x < a := by
    rw [← ha',hG.lt_iff_gt ha hx]
  have hn (x) (hx : x ∈ Set.Icc (0:ℝ) δ) : G x < 0 ↔ a < x := by
    rw [← ha',hG.lt_iff_gt hx ha]
  have hfc : Continuous F := continuous_iff_continuousAt.mpr fun _ => (hdv _).continuousAt
  have hm : StrictMonoOn F (Set.Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hfc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hdv x).deriv]
    exact (hp x ⟨hx.1.le,(hx.2.trans hal).le⟩).mpr hx.2
  have hl : StrictAntiOn F (Set.Icc a δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hfc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hdv x).deriv]
    exact (hn x ⟨(hap.trans hx.1).le,hx.2.le⟩).mpr hx.1
  have hpos (x) (hx : 0 < x) (hx' : x ≤ a) : 0 < F x :=
    h₀ ▸ hm ⟨le_rfl,hap.le⟩ ⟨hx.le,hx'⟩ hx
  have hfa := hpos a hap le_rfl
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' hal.le hfc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F δ) (F a) from ⟨hf.le,hfa.le⟩)
  have hba : a < b := hb.1.lt_of_ne fun h => hfa.ne (h.symm ▸ hb'.symm)
  have hbl : b < δ := hb.2.lt_of_ne fun h => hf.ne (h ▸ hb')
  refine ⟨a,b,hap,hba,hbl,ha',hb',fun x hx => hp x ⟨hx.1.le,hx.2⟩,
    fun x hx => hn x ⟨hx.1.le,hx.2⟩,?_,?_⟩
  · intro x hx
    rcases le_total x a with h|h
    · exact iff_of_true (hpos x hx.1 h) (h.trans_lt hba)
    rw [← hb',hl.lt_iff_gt hb ⟨h,hx.2⟩]
  intro x hx
  rcases le_total x a with h|h
  · exact iff_of_false (hpos x hx.1 h).not_gt (h.trans_lt hba).not_gt
  rw [← hb',hl.lt_iff_gt ⟨h,hx.2⟩ hb]

end
end HeatKernel.FirstFoot.FootCurvature
