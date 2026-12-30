/-
The complete off-cut limits on translated planes with the reciprocal diagonal normalization.
-/
import PolarHeat.SheetProfile
import PolarHeat.SmoothLaplacian

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

open Bridge PDE

namespace ExpansionAt
variable {c z : D} (a : ExpansionAt (z-c) G d F b)

include a in
theorem off_cut {ι : Type} [Fintype ι] {R : ι → Factor D}
    (hb : 2 < b) (hs : ∀ t, 0 < t → ContDiff ℝ 2 (G t))
    (hv : F 0 (z-c) = amp R (z-c))
    (hg : ∀ v, fderiv ℝ (F 0) (z-c) v = amp R (z-c) * ampSlope R (z-c) v) :
    OffCut R (scale (fun r => (G r 0)⁻¹) (‖z-c‖^2/2)) (fun t y => G t (y-c)) c z := by
  have ha (t) (ht : 0 < t) : ContDiff ℝ 2 (fun y => a.profile t (y-c)) :=
    (a.regular ht).comp (contDiff_id.sub contDiff_const)
  refine ⟨fun t ht => (hs _ ht).comp (contDiff_id.sub contDiff_const),?_,?_,?_⟩
  · have he := a.normalized.mul ((a.initial hb).comp (atStart_fix (z-c)))
    rw [one_mul,hv] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hi := (a.unweighted ht).self_of_nhds
    simp only [unweight,sub_self,zero_div,exp_zero,one_mul,Pi.smul_apply,smul_eq_mul] at hi
    simp only [Function.comp_apply,Function.uncurry,mul_assoc,← hi]
  · intro v
    have he := a.normalized.mul ((a.gradient hb v).comp (atStart_fix (z-c)))
    rw [one_mul,hg] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply,(a.unweighted ht).fderiv_eq,
      fderiv_const_smul ((ha t ht).differentiable (by norm_num) z),
      translate_deriv (a.regular ht),_root_.smul_apply,smul_eq_mul,mul_assoc]
  intro v w
  have he := a.normalized.mul ((a.hessian hb v w).comp (atStart_fix (z-c)))
  rw [one_mul] at he
  refine ⟨_,he.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hh : ∀ (p q : D → ℝ), p =ᶠ[𝓝 z] q → second p z v w = second q z v w := by
    intro p q hp
    rw [second,second,hp.fderiv.fderiv_eq]
  simp only [Function.comp_apply,hh _ _ (a.unweighted ht),second_scalar (ha t ht).contDiffAt,
    translate_second (a.regular ht),mul_assoc]
end ExpansionAt
end
end PolarHeat.Riemann
