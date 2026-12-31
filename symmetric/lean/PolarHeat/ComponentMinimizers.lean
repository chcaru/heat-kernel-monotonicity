/-
Minimizing paths in the extended distance lift injectively as paths on the closed unit interval. No smooth extension or choices beyond that interval affect the count.
-/
import PolarHeat.ComponentLogLimit

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [IsManifold 𝓘(ℝ,E) ∞ X] [CompactSpace Y]
    [IsRiemannianManifold 𝓘(ℝ,E) Y]

open Function Set

open scoped unitInterval

def paths (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (a b : X) : Set (I → X) :=
  {f | f 0 = a ∧ f 1 = b ∧ ∀ s t : I, riemannianEDist 𝓘(ℝ,E) (f s) (f t) =
      ENNReal.ofReal (|(s:ℝ)-t| * (riemannianEDist 𝓘(ℝ,E) a b).toReal)}

theorem distinct (a b : Y) (hm : (paths E (p a) (p b)).Infinite) :
    (routes a b).Infinite := by
  letI : Nonempty Y := ⟨a⟩
  apply Infinite.of_image (fun f : I → Y => p ∘ f)
  apply hm.mono
  rintro f ⟨ha,hb,hf⟩
  let j (t : I) := invFun p (f t)
  have he (t : I) : p (j t) = f t := by
    apply invFun_eq
    apply h.remains (mem_range_self a)
    rw [← ha,hf]
    exact ENNReal.ofReal_lt_top
  refine ⟨j,?_,funext he⟩
  let γ : ℝ → Y := fun u => j (Set.projIcc (0:ℝ) 1 zero_le_one u)
  have hu (t : I) : γ t = j t := by simp [γ]
  have h₀ : γ 0 = a := by
    rw [show γ 0 = j 0 from hu 0]
    exact h.embedding.injective ((he _).trans ha)
  have h₁ : γ 1 = b := by
    rw [show γ 1 = j 1 from hu 1]
    exact h.embedding.injective ((he _).trans hb)
  refine ⟨γ,?_,h₀,h₁,funext fun t => (hu t).symm⟩
  intro s hs t ht
  have hx := congrArg ENNReal.toReal (hf ⟨s,hs⟩ ⟨t,ht⟩)
  rw [← he,← he,h.finite,h.finite,ENNReal.toReal_ofReal (by positivity)] at hx
  rw [h₀,h₁,show γ s = j ⟨s,hs⟩ from hu ⟨s,hs⟩,show γ t = j ⟨t,ht⟩ from hu ⟨t,ht⟩]
  exact hx

end Part

end Components
end
end PolarHeat.Riemann
