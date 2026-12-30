/-
Pointwise derivative control via the local maximum of an evaluation-vector comparison.
-/
import PolarHeat.ModeDimension
import PolarHeat.SpectralRayleigh
import PolarHeat.ClassicalHeat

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {j : H →ₗ[ℝ] C(X,ℝ)}
    {B : ℝ} {A : H →ₗ[ℝ] H}

open Module

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [μ.IsOpenPosMeasure] in
lemma increments (q : Law μ) (p : System μ W j) (h : Stable E W) (x y : X) (u : H) :
    (j u y - j u x)^2 ≤ ‖u‖^2 * (2 * finrank ℝ H - 2 * j (value j x) y) := by
  have hi : j u y - j u x = ⟪value j y - value j x,u⟫ := by
    rw [inner_sub_left,value_apply,value_apply]
  rw [hi,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq ?_
  rw [mul_pow,norm_sub_sq_real,diagonal q p h,diagonal q p h,value_apply]
  ring

theorem Law.pointwise (q : Law μ) (p : System μ W j) (h : Stable E W)
    (hw : W ≤ cutoff E X B) (u : H) (x : X) :
    energy E (j u) x ≤ ‖u‖^2 * (B * finrank ℝ H) := by
  let f : X → ℝ := fun y => j u y - j u x
  let g : X → ℝ := fun y => ‖u‖^2 * (2 * j (value j x) y)
  have ht (u : H) := twice_smooth (h.smooth _ (p.mem u))
  have hf : Twice E f := (ht u).sub ((constant (E := E) (j u x)).twice 1 one_pos)
  have hg : Twice E g := fun y => contDiffAt_const.mul (contDiffAt_const.mul (ht _ y))
  have hff : Twice E (fun y => f y * f y) := fun y => (hf y).mul (hf y)
  have hm : IsLocalMax (fun y => f y * f y + g y) x := by
    apply Eventually.of_forall
    intro y
    change f y * f y + g y ≤ f x * f x + g x
    unfold f g
    rw [value_self q p h]
    linarith [increments q p h x y u]
  have hd := laplacian_nonpos (E := E) (f := fun y => f y * f y + g y)
    (fun y => (hff y).add (hg y)) hm
  have he : energy E f x = energy E (j u) x := by
    have hc : inChart E f x = fun z => inChart E (j u) x z - j u x := rfl
    simp only [energy,hc,fderiv_sub_const]
  rw [laplacian_add hff hg,laplacian_square hf,he,show f x = 0 by simp [f]] at hd
  unfold g at hd
  have hu : Twice E (fun y => 2 * j (value j x) y) :=
    fun y => contDiffAt_const.mul (ht _ y)
  rw [laplacian_smul hu,laplacian_smul (ht _)] at hd
  obtain ⟨S⟩ := q.symmetric
  obtain ⟨A,hA,ha⟩ := p.laplace h q.invariant S q.joined
  have hk := q.rayleigh p h hw hA ha (value j x)
  rw [value_apply,ha,diagonal q p h] at hk
  linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg ‖u‖)]

end
end PolarHeat.Riemann.Modes
