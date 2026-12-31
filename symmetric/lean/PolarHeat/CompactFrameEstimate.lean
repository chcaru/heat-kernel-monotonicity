/-
Use the extended distance and zero right-hand side across distinct components. A finite subcover supplies a single threshold.
-/
import PolarHeat.ScaledFrameNorm
import PolarHeat.ComponentsOffTensor
import PolarHeat.AbsorbVolumeScale

open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Components
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def frameEstimate (K : ℝ → X → X → ℝ) (n : ℕ) (δ t : ℝ) (y : X) :=
  ∀ x : X, ∀ {ι : Type} [Fintype ι]
    (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) y)),
    Real.sqrt (∑ v : Fin n → ι, Levi.tensor (K t x) y (a ∘ v)^2) ≤
      if riemannianEDist 𝓘(ℝ,E) x y = ⊤ then 0
      else Real.exp ((δ - (riemannianEDist 𝓘(ℝ,E) x y).toReal^2)/(4*t))

theorem common_time [CompactSpace X] {P : ℝ → X → Prop}
    (h : ∀ y : X, ∃ S : Set X, IsOpen S ∧ y ∈ S ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, P t z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, P t y := by
  choose S ho hm hP using h
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover S ho
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hm y⟩)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ F, ∀ z ∈ S i, P t z :=
    (eventually_all_finset F).mpr fun i _ => hP i
  filter_upwards [hp] with t ht y
  obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
  exact ht i hi y hy

end
end PolarHeat.Riemann.Components
