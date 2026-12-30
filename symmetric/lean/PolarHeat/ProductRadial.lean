/-
The radial operator separates into the scaled sphere operators.
-/
import PolarHeat.ProductTrace
import PolarHeat.SphereLevels

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

theorem radial [FiniteDimensional ℝ V] (h : Weights r 0 s f R) (F : V → ℝ) (x) :
    radialOp R F x =
      r⁻¹ * ∑ i, (second F x (f i) (f i) +
        s*π*cot (π*entry r f x i)*fderiv ℝ F x (f i)) := by
  let g := fun a => π*cot (π*⟪a,x⟫) * fderiv ℝ F x a
  have hg : Function.Even g := by
    intro a
    simp [g,cot_eq_cos_div_sin,div_neg]
  have he : (∑ i,(R i).m*π*cot ((R i).phase x)*fderiv ℝ F x (R i).a) =
      mass R g := by
    apply sum_congr rfl
    intro i _
    dsimp [g,Factor.phase]; ring
  have ht := trace h.toChart (fderiv ℝ (fderiv ℝ F) x) (stdOrthonormalBasis ℝ V)
  rw [radialOp,he,h.rows g hg,sum_add_distrib]
  simp only [zero_mul,zero_div,add_zero]
  rw [mul_add,show (∑ i, second F x (stdOrthonormalBasis ℝ V i)
      (stdOrthonormalBasis ℝ V i)) = _ from ht]
  refine congrArg₂ (·+·) rfl ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [g,Function.comp_apply,entry,rescale,map_smul,smul_eq_mul]
  ring

end Spheres
end
end PolarHeat.ClassicalType
