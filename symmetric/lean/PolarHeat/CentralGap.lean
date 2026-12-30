/-
The least displacement between two orbits defines a pseudometric upstairs.
-/
import PolarHeat.CentralQuotientUniqueness
import PolarHeat.CosetSystem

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

def gap (L : Submodule ℤ V) (x y : X) :=
  sInf ((fun z => dist x (d.move z y)) '' (L : Set V))

include hi tr

lemma finite_orbit (x : X) : ((fun z => d.move z x) '' (L : Set V)).Finite := by
  apply (Set.finite_range (fun i => d.move (w i) x)).subset
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hm⟩ := tr.complete _ hz
  exact ⟨i,((d.free _ (hi hz) _ (hi (tr.periods i)) x).mpr hm).symm⟩

lemma least (x y : X) : IsLeast ((fun z => dist x (d.move z y)) '' (L : Set V)) (d.gap L x y) := by
  have h := (d.finite_orbit hi tr y).isCompact.image (continuous_const.dist continuous_id')
    (f := fun u => dist x u)
  rw [Set.image_image] at h
  exact h.isLeast_sInf ⟨_,0,L.zero_mem,rfl⟩

lemma bound (x y : X) : d.gap L x y ≤ dist x y := by
  simpa only [d.zero] using (d.least hi tr x y).2 ⟨0,L.zero_mem,rfl⟩

lemma gap_symm (x y : X) : d.gap L x y = d.gap L y x := by
  suffices ∀ x y, d.gap L x y ≤ d.gap L y x from le_antisymm (this _ _) (this _ _)
  intro x y
  obtain ⟨z,hz,he⟩ := (d.least hi tr y x).1
  dsimp only at he
  rw [← he,dist_comm,← (d.iso _ (hi (L.neg_mem hz))).dist_eq,
    d.add _ (hi (L.neg_mem hz)) _ (hi hz),neg_add_cancel,d.zero]
  exact (d.least hi tr x y).2 ⟨_,L.neg_mem hz,rfl⟩

lemma gap_triangle (x y u : X) : d.gap L x u ≤ d.gap L x y + d.gap L y u := by
  obtain ⟨z,hz,he⟩ := (d.least hi tr x y).1
  obtain ⟨v,hv,hf⟩ := (d.least hi tr y u).1
  dsimp only at he hf
  rw [← he,← hf,← (d.iso _ (hi hz)).dist_eq y,d.add _ (hi hz) _ (hi hv)]
  exact le_trans ((d.least hi tr x u).2 ⟨_,L.add_mem hz hv,rfl⟩) (dist_triangle _ _ _)

end CentralAction
end
end PolarHeat.Riemann
