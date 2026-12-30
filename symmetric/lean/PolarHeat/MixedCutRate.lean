/-
The sharp logarithmic rate for an arbitrary shortest-outside cut of the mixed covering problem.
-/
import PolarHeat.CutWeight
import PolarHeat.OrientedWall

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

open Deck
variable {K U : ℝ → V → ℝ} {ξ : V} {i j : ι} {B C : ℝ}

variable [FiniteDimensional ℝ V]

theorem MixedCover.cut_rate (d : MixedCover R L Q K)
    (p : Periods R L Q) (hz : Outside L H z) (hq : Q ≤ H)
    (hi : touched R z i) (hl : 2 * ‖Deck.part R z i‖^2 < ‖z‖^2)
    (hk : RegularKernel L K) (hs : ∀ t, 0 < t → ContDiff ℝ 2 (K t))
    (hp : ∀ t, 0 < t → ∀ x, 0 < K t x) :
    let ξ := Deck.part R z i
    Tendsto (fun t => 2*t * fderiv ℝ (log ∘ K t) (cutPoint z ξ) (z-ξ))
      (𝓝[>] (0:ℝ)) (𝓝 (-(ratio z ξ * ‖z-ξ‖^2))) := by
  obtain ⟨Y,dist,me,bo,co,ν,pr,di,P,k,wt,a,f,τ,ft,W,C,est,hm,rot,tr,⟨u,hu⟩,hc,he,_⟩ := d
  have hr : Rotation f (Deck.part R z i) a := by
    rcases hi.value (p.central hz hq) with ha|ha
    · rw [ha]; exact rot i
    rw [ha]
    exact (rot i).negative est.chart (p.coroot i)
  exact cut_rescale he hc hs (fun _ ht => hp _ ht _)
    ((p.cut hz hq hi hl).sheet_rate hq est hm (p.nonzero hi) hr tr.periods u hu
      (hk.multiply he))
end
end PolarHeat
