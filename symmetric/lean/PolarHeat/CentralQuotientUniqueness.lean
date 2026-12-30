/-
The quotient distance is a minimum over the intermediate lattice. Uniqueness respects the projection.
-/
import PolarHeat.CentralKernel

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

variable [MetricSpace Y] {Z : Type} [MetricSpace Z] {r : X → Z}

theorem minimum (hf : d.Fibers L p) (c : Covering p) (x y : X) :
    IsLeast ((fun z => dist x (d.move z y)) '' (L : Set V)) (dist (p x) (p y)) := by
  constructor
  · obtain ⟨w,hw,hd⟩ := c.lift x (p y)
    obtain ⟨z,hz,rfl⟩ := (hf y w).mp hw
    exact ⟨z,hz,hd⟩
  rintro _ ⟨z,hz,rfl⟩
  simpa only [(hf y (d.move z y)).mpr ⟨z,hz,rfl⟩] using c.short x (d.move z y)

theorem unique_quotient (hp : d.Fibers L p) (hr : d.Fibers L r)
    (cp : Covering p) (cr : Covering r) : ∃! e : Y ≃ᵢ Z, ∀ x, e (p x) = r x := by
  have he (x y) : dist (p x) (p y) = dist (r x) (r y) :=
    (d.minimum hp cp x y).unique (d.minimum hr cr x y)
  let f := r ∘ Function.surjInv cp.onto
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [f,Function.comp_apply,← he,Function.surjInv_eq]
  have hh (x) : f (p x) = r x := dist_eq_zero.mp (by simp [f,← he,Function.surjInv_eq])
  have ho : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := cr.onto z
    exact ⟨_,hh x⟩
  refine ⟨⟨Equiv.ofBijective _ ⟨hf.injective,ho⟩,hf⟩,hh,?_⟩
  intro e h
  ext y
  obtain ⟨x,rfl⟩ := cp.onto y
  exact (h x).trans (hh x).symm

omit [MetricSpace Y] in
theorem periods_unique (lo : Λ ≤ L) (hi : L ≤ coweights Q) (hf : d.Fibers L p)
    (ha : ∀ z w, a z = a w ↔ z-w ∈ Λ) (h : PreservesFibers p σ)
    (tr : ∀ x y, ∃ e ∈ transvections σ, e x = y) : L = d.kernel p := by
  ext z
  rw [← d.recovers lo hi hf ha]
  constructor
  · intro he
    exact d.of_pole tr h (hi ((d.recovers lo hi hf ha _).mp he)) he
  intro hz
  rw [← d.translates hz.1]
  exact hz.2 _

end CentralAction
end
end PolarHeat.Riemann
