/-
Left translation transports the result to arbitrary pairs in the given smooth atlas.
-/
import PolarHeat.SmoothPoleLaw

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

variable (x : X)
open Geometry Parameters

variable {D : TangentSpace 𝓘(ℝ,E) x →L[ℝ] H →L[ℝ] H}
    (d : (R.pair h x).SideCorrection D)

local notation "I" => 𝓘(ℝ,E)
local notation "T" => TangentSpace 𝓘(ℝ,E) x
local notation "q" => R.orbit h x

theorem product_smooth :
    ContMDiff ((I).prod I) I ∞ (fun p : X × X => d.product q p.1 p.2) := by
  rintro ⟨y,z⟩
  obtain ⟨v,hv,-⟩ := (q).shortest y
  let e := d.left q v
  have he : e x = y := (d.left_center q v).trans hv
  let F : X × X → X × X := fun p => (e.symm p.1,p.2)
  have hf : ContMDiff ((I).prod I) ((I).prod I) ∞ F :=
    ((isometry_smooth e.symm).comp contMDiff_fst).prodMk contMDiff_snd
  have hy : F (y,z) = (x,z) := Prod.ext (e.symm_apply_eq.mpr he.symm) rfl
  have hp : ContMDiffAt ((I).prod I) I ∞ (fun p : X × X => d.product q p.1 p.2) (F (y,z)) :=
    hy.symm ▸ R.product_pole h x d z
  apply ((isometry_smooth e _).comp (y,z) (hp.comp (y,z) (hf _))).congr_of_eventuallyEq
  filter_upwards with p
  change d.product q p.1 p.2 = d.left q v (d.product q (e.symm p.1) p.2)
  rw [← d.product_left,← d.prod_assoc,d.product_left]
  exact congrArg (fun a => d.product q a p.2) (e.apply_symm_apply p.1).symm

end Reflections
end
end PolarHeat.Riemann
