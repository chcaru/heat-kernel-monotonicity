/-
Construct the metric quotient with the prescribed fibers and minimum distance.
-/
import PolarHeat.CentralGap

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

lemma nonnegative (x y : X) : 0 ≤ d.gap L x y := by
  obtain ⟨z,_,he⟩ := (d.least hi tr x y).1
  exact he ▸ (dist_nonneg : 0 ≤ dist x (d.move z y))

lemma diagonal (x : X) : d.gap L x x = 0 :=
  le_antisymm ((d.bound hi tr x x).trans_eq (dist_self _)) (d.nonnegative hi tr _ _)

lemma gap_zero (x y : X) : d.gap L y x = 0 ↔ ∃ z ∈ L, d.move z x = y := by
  constructor
  · intro he
    have hz := (d.least hi tr y x).1
    rw [he] at hz
    obtain ⟨z,hz,ht⟩ := hz
    exact ⟨z,hz,(dist_eq_zero.mp ht).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact le_antisymm ((d.least hi tr _ _).2 ⟨z,hz,dist_self _⟩) (d.nonnegative hi tr _ _)

omit hi tr in
private theorem separate (A : Type) [PseudoMetricSpace A] :
    ∃ (Y : Type) (_ : MetricSpace Y) (p : A → Y), Function.Surjective p ∧
      ∀ a b, dist (p a) (p b) = dist a b :=
  ⟨SeparationQuotient A,inferInstance,SeparationQuotient.mk,
    SeparationQuotient.surjective_mk,SeparationQuotient.dist_mk⟩

theorem project :
    ∃ (Y : Type) (_ : MetricSpace Y) (p : X → Y), Function.Surjective p ∧
      d.Fibers L p ∧ ∀ x y, dist (p x) (p y) = d.gap L x y := by
  let m : PseudoMetricSpace X := {
    dist := d.gap L
    dist_self := d.diagonal hi tr
    dist_comm := d.gap_symm hi tr
    dist_triangle := d.gap_triangle hi tr }
  obtain ⟨Y,hY,p,ho,hd⟩ := @separate X m
  have he (x y) : dist (p x) (p y) = d.gap L x y := hd x y
  exact ⟨Y,hY,p,ho,fun x y => by rw [← dist_eq_zero,he,d.gap_zero hi tr],he⟩

end CentralAction
end
end PolarHeat.Riemann
