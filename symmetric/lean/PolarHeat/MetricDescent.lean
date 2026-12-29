/-
A quotient metric which is the sum of squared quotient distances
descends to the product, with no choice of compatible sections.
-/
import PolarHeat.MetricProduct

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {A X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)]


namespace MetricProduct

lemma quotient (p : A → X) (q : A → ∀ i,Y i) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hd : ∀ a b, dist (p a) (p b)^2 = ∑ i,dist (q a i) (q b i)^2) :
    ∃ P : MetricProduct X Y, ∀ a, P.e (p a) = q a := by
  have he (a b) : p a = p b ↔ q a = q b := by
    constructor
    · intro h
      have hz := hd a b
      rw [h,dist_self,zero_pow (by decide : 2 ≠ 0)] at hz
      funext i
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ =>
        sq_nonneg _)).mp hz.symm i (mem_univ _)))
    intro h
    have hz := hd a b
    simp [h] at hz
    exact hz
  choose g hg using hp
  let f : X → ∀ i,Y i := fun x => q (g x)
  have hf (a) : f (p a) = q a := (he _ _).mp (hg _)
  have hi : Function.Injective f := fun x y e => by
    simpa [hg] using (he (g x) (g y)).mpr e
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := hq y
    exact ⟨_,hf a⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hi,hs⟩,?_⟩,hf⟩
  intro x y
  simpa [hg,f] using hd (g x) (g y)

end MetricProduct
end
end PolarHeat
