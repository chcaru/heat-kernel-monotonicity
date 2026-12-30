/-
Localization of eigenvalues on the algebraic span of low frequencies.
-/
import PolarHeat.DenseSpectrum
import PolarHeat.EnergyTrace
import PolarHeat.IntrinsicMaximum

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma eigenvalue_nonneg (hf : f ∈ space E X r) (hn : f ≠ 0) :
    0 ≤ r := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hn (ContinuousMap.ext h)
  have h := twice_smooth (smooth hf.1)
  obtain ⟨y,-,hm⟩ := isCompact_univ.exists_isMaxOn ⟨x,Set.mem_univ x⟩
    ((f.continuous.mul f.continuous).continuousOn)
  have hpos : 0 < f y * f y := (mul_self_pos.mpr hx).trans_le (hm (Set.mem_univ x))
  have hmax : IsLocalMax (fun z => f z * f z) y := Eventually.of_forall fun z => hm (Set.mem_univ z)
  have hs : Twice E (fun z => f z * f z) := fun z => (h z).mul (h z)
  have hd := laplacian_nonpos hs hmax
  rw [laplacian_square h,neg_eq_iff_eq_neg.mp (hf.2 y)] at hd
  apply nonneg_of_mul_nonneg_left _ hpos
  linarith [energy_nonneg E f y]

variable (E X) in
def cutoff (B : ℝ) : Submodule ℝ C(X,ℝ) := ⨆ r ≤ B, space E X r

variable (q : Law μ)
include q

theorem Law.below {B : ℝ} (hf : f ∈ space E X r) (h : f ∈ cutoff E X B) (hne : f ≠ 0) :
    r ≤ B := by
  by_contra! hr
  let L : C(X,ℝ) →ₗ[ℝ] ℝ := (innerₛₗ ℝ (ContinuousMap.toLp 2 μ ℝ f)).comp
    (ContinuousMap.toLp 2 μ ℝ).toLinearMap
  have hk : cutoff E X B ≤ LinearMap.ker L := by
    refine iSup_le fun s => iSup_le fun hs g hg => ?_
    change ⟪ContinuousMap.toLp 2 μ ℝ f,ContinuousMap.toLp 2 μ ℝ g⟫ = 0
    rw [l2_pair]
    exact q.orthogonal hf hg (ne_of_gt (hs.trans_lt hr))
  have hz : ⟪ContinuousMap.toLp 2 μ ℝ f,ContinuousMap.toLp 2 μ ℝ f⟫ = 0 := hk h
  exact hne ((ContinuousMap.toLp_injective μ) ((inner_self_eq_zero.mp hz).trans
    (map_zero (ContinuousMap.toLp 2 μ ℝ)).symm))

end
end PolarHeat.Riemann.Modes
