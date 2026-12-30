/-
Point reversals descend to isometric involutions of the metric quotient.
-/
import PolarHeat.CentralMetricCover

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

variable [MetricSpace Y] (hf : d.Fibers L p) (hd : ∀ x y, dist (p x) (p y) = d.gap L x y)

include hi tr

include hf hd in
theorem metric_formula (x y : X) :
    IsLeast ((fun z => dist x z) '' {z | p z = p y}) (dist (p x) (p y)) := by
  rw [hd]
  refine ⟨?_,?_⟩
  · obtain ⟨z,hz,he⟩ := (d.least hi tr x y).1
    exact ⟨_,(hf _ _).mpr ⟨z,hz,rfl⟩,he⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨v,hv,rfl⟩ := (hf _ _).mp hz
  exact (d.least hi tr x y).2 ⟨v,hv,rfl⟩

lemma reflected_gap (x y u : X) : d.gap L (σ u x) (σ u y) = d.gap L x y := by
  apply (d.least hi tr _ _).unique
  have h := d.least hi tr x y
  constructor
  · obtain ⟨z,hz,he⟩ := h.1
    refine ⟨-z,L.neg_mem hz,?_⟩
    dsimp only at he ⊢
    rw [← d.reverses z (hi hz),IsometryEquiv.dist_eq,he]
  rintro _ ⟨z,hz,rfl⟩
  have he := d.reverses _ (hi (L.neg_mem hz)) u y
  rw [neg_neg] at he
  dsimp only
  rw [← he,IsometryEquiv.dist_eq]
  exact h.2 ⟨-z,L.neg_mem hz,rfl⟩

include hd in
theorem reverse (ho : Function.Surjective p) (x : X) (hc : σ x x = x)
    (ht : Function.Involutive (σ x)) :
    ∃ s : Y ≃ᵢ Y, s (p x) = p x ∧ Function.Involutive s ∧ ∀ y, s (p y) = p (σ x y) := by
  have he (u v) : dist (p (σ x u)) (p (σ x v)) = dist (p u) (p v) := by
    rw [hd,hd,d.reflected_gap hi tr]
  let f := p ∘ σ x ∘ Function.surjInv ho
  have hi' : Isometry f := by
    apply Isometry.of_dist_eq
    intro u v
    simp only [f,Function.comp_apply,he,Function.surjInv_eq]
  have hh (y) : f (p y) = p (σ x y) := dist_eq_zero.mp (by simp [f,he,Function.surjInv_eq])
  have ht' : Function.Involutive f := by
    intro y
    obtain ⟨u,rfl⟩ := ho y
    rw [hh,hh,ht]
  exact ⟨⟨Equiv.ofBijective _ ht'.bijective,hi'⟩,(hh x).trans (congrArg p hc),ht',hh⟩

end CentralAction
end
end PolarHeat.Riemann
