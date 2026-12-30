/-
Uniqueness of the normalized leading radial coefficient by integration along a ray.
-/
import PolarHeat.LogAmpRay
import PolarHeat.PrincipalTransport

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

open PDE

theorem Normalized.amplitude (h : Normalized g)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : ι → Factor V} (y : V)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, JacobiFrame.Regular R (t • y))
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, excess g (t • x) = -ampSlope R (t • y) (t • y)) :
    principal g x = amp R y := by
  let p := radialPrimitive (excess g)
  let A := fun t : ℝ => p (t • x) + logAmp R (t • y)
  have hg := excess_smooth h.smooth h.positive
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt A (fderiv ℝ p (t • x) x + ampSlope R (t • y) y) t := by
    have hl : HasDerivAt (fun t : ℝ => t • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    exact (((radialPrimitive_smooth hg).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      hl).add (logAmp_ray R y t (hr t ht))
  have hv (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt A 0 t := by
    have h₀ := Set.Ioo_subset_Icc_self ht
    have hh := radialPrimitive_equation hg (t • x)
    rw [map_smul,smul_eq_mul,he t h₀,ampSlope_ray,excess_zero h.origin,sub_zero] at hh
    have hi : fderiv ℝ p (t • x) x + ampSlope R (t • y) y = 0 := by
      apply mul_left_cancel₀ ht.1.ne'
      rw [mul_add,mul_zero]
      exact add_eq_zero_iff_eq_neg.mpr hh
    exact hi ▸ hd t h₀
  obtain ⟨_,_,hA⟩ := exists_hasDerivAt_eq_slope A (fun _ => 0) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) hv
  have h₀ : p 0 = 0 := by simp [p,radialPrimitive]
  simp only [A,one_smul,zero_smul,h₀,logAmp_zero,zero_add,sub_zero,div_one] at hA
  exact congrArg exp (neg_eq_iff_add_eq_zero.mpr hA.symm)
end
end PolarHeat.Geometry
