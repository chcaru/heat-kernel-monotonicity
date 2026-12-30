/-
Trace over the flat and all root spaces to obtain the exact polar operator.
-/
import PolarHeat.RootHessian
import PolarHeat.FlatHessian
import PolarHeat.FlatTraceFrame
import PolarHeat.RootFrame
import PolarHeat.PolarEquation
import PolarHeat.Transverse

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable {q : M.Orbit X} {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open PDE Real Module

variable [CompactSpace X] [FiniteDimensional ℝ T] [Fintype (M.Root F)]
    {f : X → ℝ} (hf : q.Invariant f) (v : F) (hv : Free (M.roots h) v)
    (h₁ : ContDiff ℝ 2 (q.centered f v))
    (h₂ : ContDiff ℝ 2 (f ∘ q.chart F))

include hf hv h₁ h₂

omit [Fintype (M.Root F)] in
theorem Invariant.root_trace (i : M.Root F) :
    ∑ j, second (q.centered f v) 0 (orthoVector (M.joint i.1) j) (orthoVector (M.joint i.1) j) =
      (M.roots h i).m * π * cot ((M.roots h i).phase v) *
        fderiv ℝ (f ∘ q.chart F) v (M.roots h i).a := by
  have hp : (M.roots h i).phase v = ⟪M.weight h i,v⟫ := M.pairing h i v
  have hs : sin ⟪M.weight h i,v⟫ ≠ 0 := by rw [← hp];exact hv i
  have hh (j) := hf.vertical h i (ortho_mem (M.joint i.1) j) (ortho_norm _ _) v h₁ hs
  have hd := q.centered_first h v h₁ h₂ 0 (M.weight h i)
  rw [Submodule.coe_zero,add_zero] at hd
  simp only [hh,← hp,hd,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [← M.normalization h i,map_smul,smul_eq_mul]
  change _ = (finrank ℝ (M.joint i.1) : ℝ) * _ * _ * _
  ring

theorem Invariant.radial_trace :
    ∑ i, second (q.centered f v) 0 (M.traceVector F i) (M.traceVector F i) =
      radialOp (M.roots h) (f ∘ q.chart F) v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,radialOp]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun j _ => q.centered_second h v h₁ h₂ (stdOrthonormalBasis ℝ F j)
  exact Finset.sum_congr rfl fun i _ => hf.root_trace h v hv h₁ h₂ i
end Orbit
end SymmetricPair
end
end PolarHeat
