/-
The mixed Hessian vanishes at a good time on any simple facet
midpoint. The two radial inequalities suffice; no parity or
analyticity assumption on the function is required.
-/
import PolarHeat.Obstruction
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

def second (f : V → ℝ) (x v z : V) : ℝ := fderiv ℝ (fderiv ℝ f) x v z

variable {f : V → ℝ} {x v : V}

set_option maxHeartbeats 650000 in
lemma normal_line (hf : ContDiff ℝ 2 f) (x v z : V) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) (x + t • v - z))
      (second f x v (x-z) + fderiv ℝ f x v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hs := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have he := (hs.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply (hd.sub_const z)
  simpa only [Function.comp_def, zero_smul, add_zero, second] using! he

lemma facet_hessian [FiniteDimensional ℝ V] [DiscreteTopology L]
    (h : ∀ y, Nearest L ((1/2 : ℝ) • z) y ↔ y = 0 ∨ y = z)
    (hv : ⟪v,z⟫ = 0) (hf : ContDiff ℝ 2 f) (hp : Periodic L f) (hm : Radial L f) :
    second f ((1/2 : ℝ) • z) v z = 0 := by
  let x := (1/2 : ℝ) • z
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h0 : Nearest L x 0 := (h 0).mpr (Or.inl rfl)
  have hz : Nearest L x z := (h z).mpr (Or.inr rfl)
  have h₀ := hm.normal hp (hd x).hasFDerivAt h0
  have h₁ := hm.normal hp (hd x).hasFDerivAt hz
  simp only [x, map_sub, map_zero, map_smul, smul_eq_mul] at h₀ h₁
  have he : fderiv ℝ f x z = 0 := by linarith
  have ht (y) (hy : Nearest L x y) : ⟪v,x-y⟫ = 0 := by
    rcases (h y).mp hy with e|e <;> simp [e,x,inner_sub_right,real_inner_smul_right,hv]
  have hmax (y) (hy : Nearest L x y) :
      second f x v (x-y) + fderiv ℝ f x v = 0 := by
    apply IsLocalMax.hasDerivAt_eq_zero _ (normal_line hf x v y)
    have hq : fderiv ℝ f x (x-y) = 0 := by
      rw [map_sub, show fderiv ℝ f x x = 0 by
        change fderiv ℝ f x ((1/2 : ℝ) • z) = 0
        rw [map_smul, he, smul_zero]]
      rcases (h y).mp hy with e|e <;> simp [e, he]
    filter_upwards [tangent_stability ht] with t hh
    simp only [zero_smul, add_zero, hq]
    exact hm.normal hp (hd _).hasFDerivAt ((hh y).mpr hy)
  have ha := hmax 0 h0
  have hb := hmax z hz
  simp only [second, sub_zero, map_sub] at ha hb
  change second f x v z = 0
  unfold second
  linarith
end
end PolarHeat
