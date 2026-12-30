/-
The metric quotient projection is an open local isometry and a covering map.
-/
import PolarHeat.CentralSeparation

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {a : V → X} {σ : X → X ≃ᵢ X}

namespace CentralAction
variable (d : CentralAction Q Λ a σ) {x y : X} {z w : V}
    {Y : Type} {p : X → Y} {L : Submodule ℤ V}

open Set Metric
variable {τ : Type} [Finite τ] {w : τ → V}
    (hi : L ≤ coweights Q) (tr : Transversal L Λ w)

open Topology
variable [MetricSpace Y]
include hi tr

theorem open_projection (ho : Function.Surjective p) (hf : d.Fibers L p)
    (hd : ∀ x y, dist (p x) (p y) = d.gap L x y) : IsOpenMap p := by
  intro U hu
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp hu _ hx
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨u,rfl⟩ := ho y
  obtain ⟨z,hz,h⟩ := (d.least hi tr x u).1
  rw [mem_ball,dist_comm,hd] at hy
  exact ⟨d.move z u,he (by rw [mem_ball,dist_comm]; exact lt_of_eq_of_lt h hy),
    (hf _ _).mpr ⟨z,hz,rfl⟩⟩

theorem quotient_cover [CompactSpace X] :
    ∃ (Y : Type) (_ : MetricSpace Y) (p : X → Y), LocalCover p ∧ d.Fibers L p ∧
      ∀ x y, dist (p x) (p y) = d.gap L x y := by
  obtain ⟨Y,m,p,ho,hf,hd⟩ := d.project hi tr
  have he (x : X) : ∃ r > 0, ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (p u) (p v) = dist u v := by
    simp only [hd]
    exact d.local_gap hi tr x
  refine ⟨Y,m,p,⟨ho,?_,he⟩,hf,hd⟩
  have hp : Continuous p := by
    apply LipschitzWith.continuous (K := 1)
    exact LipschitzWith.of_dist_le_mul fun x y => by simpa [hd] using d.bound hi tr x y
  have h := d.open_projection hi tr ho hf hd
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨r,hr,hm⟩ := he x
  refine ⟨ball x r,ball_mem_nhds _ hr,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hp.comp continuous_subtype_val,?_,h.comp isOpen_ball.isOpenMap_subtype_val⟩⟩
  intro a b hab
  apply Subtype.ext
  exact dist_eq_zero.mp ((hm a a.property b b.property).symm.trans (dist_eq_zero.mpr hab))

end CentralAction
end
end PolarHeat.Riemann
