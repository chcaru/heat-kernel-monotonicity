/-
Basis-independent addition formula and its expression in orthonormal coordinates.
-/
import PolarHeat.RoundProjectionTrace

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

variable {W : Submodule ℝ C(S V,ℝ)} {K : S V → C(S V,ℝ)}

namespace Reproduces
variable (a : Reproduces W K) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ W)
include a

theorem coordinate_sum (hb : ∀ i j, mean ((b i).val * (b j).val) = if i=j then 1 else 0)
    (x y : S V) : K x y = ∑ i, (b i).val x * (b i).val y := by
  have hc (j) : b.repr (a.vector x) j = (b j).val x := by
    have hu := congrArg (fun u : W => mean (u.val * (b j).val)) (b.sum_repr (a.vector x))
    have he : mean ((a.vector x).val * (b j).val) = (b j).val x := a.reproduces x _ (b j).property
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_mul,
      smul_mul_assoc,map_sum,map_smul,smul_eq_mul,hb,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,if_true,he] using hu
  let U : W →ₗ[ℝ] ℝ := ((ContinuousMap.evalCLM ℝ y).toLinearMap).comp W.subtype
  have hu := congrArg U (b.sum_repr (a.vector x))
  simp only [map_sum,map_smul,smul_eq_mul,hc] at hu
  exact hu.symm

end Reproduces
end
end PolarHeat.Round.Harmonics
