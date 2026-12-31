/-
Descend the smooth group operations through local sections, allowing different model spaces.
-/
import PolarHeat.CoverSmoothSections
import PolarHeat.TranslationDescent

open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace E X] [ChartedSpace T Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    (s : Symmetric E X) (u : Symmetric T Y)

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,T)
include s u

variable [Group X] [Group Y] [LieGroup 𝓘(ℝ,E) ∞ X] {p : X →* Y}

theorem LocalCover.quotient_lie (c : LocalCover p) : LieGroup J ∞ Y := by
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI := u.manifold
  haveI := u.distance
  haveI := u.tensor
  have hp : ContMDiff I J ∞ p := fun x => (c.local_data E T x).1
  haveI : ContMDiffMul J ∞ Y := by
    constructor
    rintro ⟨y,z⟩
    obtain ⟨f,hf,ef⟩ := c.local_section s u y
    obtain ⟨g,hg,eg⟩ := c.local_section s u z
    have hm : ContMDiffAt ((J).prod J) I ∞ (fun w : Y × Y => f w.1 * g w.2) (y,z) :=
      (hf.comp _ contMDiffAt_fst).mul (hg.comp _ contMDiffAt_snd)
    apply ((hp _).comp _ hm).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (y,z)).eventually ef,
      (continuous_snd.tendsto (y,z)).eventually eg] with w hw ht
    exact ((map_mul p _ _).trans (congrArg₂ (· * ·) hw ht)).symm
  constructor
  intro y
  obtain ⟨f,hf,ef⟩ := c.local_section s u y
  apply ((hp _).comp _ hf.inv).congr_of_eventuallyEq
  filter_upwards [ef] with z hz using ((map_inv p _).trans (congrArg Inv.inv hz)).symm

end
end PolarHeat.Riemann
