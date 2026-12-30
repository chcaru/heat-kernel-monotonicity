/-
Realize all matrix symmetric pair data from point symmetries, including invariance of the intrinsic tangent norm.
-/
import PolarHeat.MatrixSymmetricPair
import PolarHeat.OddGenerators
import PolarHeat.IsometryDifferential

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

theorem isotropy_metric (ha : A ∈ h.group) (hf : A (b x) = b x)
    (u w : TangentSpace 𝓘(ℝ,E) x) (he : A (R.P h x u (b x)) = R.P h x w (b x)) :
    ‖w‖ = ‖u‖ := by
  obtain ⟨e,rfl⟩ := ha
  rw [h.apply] at hf
  have hx := h.inj hf
  rw [R.P_action h,R.P_action h,h.D_equivariant (isometry_smooth e),hx] at he
  have hi := Change.differential E E e x u u
  rw [hx,h.D_inj _ he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi

/-- The actual matrix symmetric pair of a Riemannian manifold at x. -/
def pair : SymmetricPair (TangentSpace 𝓘(ℝ,E) x) H where
  G := h.group
  compact := h.compact
  unitary := h.unitary
  one := h.one_mem
  mul := h.mul_mem
  inv := h.star_mem
  g := h.algebra
  skew := h.skew
  bracket := h.bracket
  stable hu := h.conjugate hu (h.star_mem hu) (h.unitary hu).1
  path := h.member
  o := b x
  S := R.S h x
  symmetry := R.S_mem h x
  fix := R.S_fix h x
  involution := R.involutive h x
  natural := by
    rintro _ ⟨e,rfl⟩ he
    rw [h.apply] at he
    have ht := R.S_natural h e x
    rw [h.inj he] at ht
    exact ht
  even := R.stabilizer h x
  P := R.P h x
  mem := R.P_mem h x
  anti := R.P_anti h x
  odd := R.P_surj h x
  faithful := by
    intro u w he
    apply h.D_inj x
    rw [← R.P_action h,← R.P_action h]
    exact he
  metric := R.isotropy_metric h x

end Reflections

end
end PolarHeat.Riemann
