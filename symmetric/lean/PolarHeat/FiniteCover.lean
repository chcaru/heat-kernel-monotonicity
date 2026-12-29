/-
A finite isometric deck family. Its group multiplication table is not needed to compare the sheet sums.
-/
import PolarHeat.MetricInvariance
import PolarHeat.HomogeneousLaw
import PolarHeat.SymmetryLift

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric

variable {A X : Type} [MetricSpace A] [MetricSpace X] {p : A → X}
    {ι : Type} [Fintype ι] {U : ι → A ≃ᵢ A} {K : ℝ → A → A → ℝ}


structure FiniteCover (p : A → X) (U : ι → A ≃ᵢ A) : Prop extends Covering p where
  inj : ∀ a, Function.Injective (fun i => U i a)
  fiber : ∀ a b, p b = p a ↔ ∃ i, U i a = b

namespace FiniteCover
variable (c : FiniteCover p U)

omit [Fintype ι]
include c

lemma preserve (i : ι) (a : A) : p (U i a) = p a := (c.fiber _ _).mpr ⟨i,rfl⟩

lemma continuous : Continuous p :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun a b => by simpa using c.short a b)).continuous

lemma nearest (a b : A) : ∃ i, dist a (U i b) = dist (p a) (p b) := by
  obtain ⟨z,hz,hd⟩ := c.lift a (p b)
  obtain ⟨i,rfl⟩ := (c.fiber b _).mp hz
  exact ⟨i,hd⟩

lemma others : ∃ r : ℝ, 0 < r ∧ ∀ a b i, dist a (U i b) = dist (p a) (p b) →
    ∀ j,j ≠ i → r ≤ dist a (U j b) := by
  obtain ⟨r,hr,h,-⟩ := c.charts
  refine ⟨r/2,half_pos hr,fun a b i he j hn => ?_⟩
  have hl : dist (p a) (p b) ≤ dist a (U j b) := by
    simpa only [c.preserve] using c.short a (U j b)
  by_contra! ho
  have hi : dist (U j b) (U i b) < r := by
    linarith [dist_triangle_left (U j b) (U i b) a]
  have hd := h _ _ hi
  rw [c.preserve,c.preserve,dist_self] at hd
  exact hn (c.inj b (dist_eq_zero.mp hd.symm))


lemma reindex [Fintype ι] (a b : A) (e : A ≃ᵢ A)
    (he : ∀ i, p (e (U i a)) = p b) (f : A → ℝ) :
    ∑ i,f (e (U i a)) = ∑ i,f (U i b) := by
  choose σ hσ using fun i => (c.fiber b _).mp (he i)
  have hs : Function.Injective σ := by
    intro i j hij
    exact c.inj a (e.injective ((hσ i).symm.trans (by rw [hij,hσ])))
  exact Fintype.sum_equiv (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hs))
    _ _ (fun i => congrArg f (hσ i).symm)

lemma transitive (a b : A) (he : p a = p b) : ∃ e : A ≃ᵢ A,
    e a = b ∧ ∀ z, p (e z) = p z := by
  obtain ⟨i,rfl⟩ := (c.fiber _ _).mp he.symm
  exact ⟨U i,rfl,c.preserve i⟩

omit c in
lemma card_pos [Fintype ι] [Nonempty ι] : 0 < (Fintype.card ι : ℝ) :=
  by exact_mod_cast Fintype.card_pos

end FiniteCover
end
end PolarHeat
