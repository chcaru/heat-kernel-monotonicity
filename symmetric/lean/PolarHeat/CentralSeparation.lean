/-
The quotient pseudometric agrees with the original metric on a ball about every point.
-/
import PolarHeat.CentralProjection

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

include hi tr

lemma separated (x : X) : ∃ r > 0, ∀ z ∈ L, dist x (d.move z x) < r → z ∈ Λ := by
  let E := ((fun z => d.move z x) '' (L : Set V)) \ {x}
  have h : E.Finite := (d.finite_orbit hi tr x).sdiff
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp h.isClosed.isOpen_compl x
    (show x ∈ Eᶜ from fun hx => hx.2 rfl)
  refine ⟨r,hr,fun z hz hd => (d.stabilizes (hi hz) x).mp ?_⟩
  by_contra hn
  exact he (show d.move z x ∈ Metric.ball x r by rw [mem_ball,dist_comm]; exact hd)
    ⟨⟨z,hz,rfl⟩,hn⟩

theorem local_gap (x : X) :
    ∃ r > 0, ∀ u ∈ ball x r, ∀ v ∈ ball x r, d.gap L u v = dist u v := by
  obtain ⟨r,hr,hs⟩ := d.separated hi tr x
  refine ⟨r/5,by positivity,fun u hu v hv => ?_⟩
  obtain ⟨z,hz,he⟩ := (d.least hi tr u v).1
  dsimp only at he
  have ht := dist_triangle x u (d.move z x)
  have hm := dist_triangle u (d.move z v) (d.move z x)
  rw [(d.iso _ (hi hz)).dist_eq] at hm
  rw [mem_ball] at hu hv
  rw [dist_comm x u] at ht
  have hz' := hs z hz (by linarith [d.bound hi tr u v,dist_triangle_right u v x])
  rw [(d.stabilizes (hi hz) v).mpr hz'] at he
  exact he.symm

end CentralAction
end
end PolarHeat.Riemann
