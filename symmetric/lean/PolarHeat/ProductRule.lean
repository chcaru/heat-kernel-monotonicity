/-
Product rule at each time, including arbitrary factor dimensions and the empty product.
-/
import PolarHeat.OneFactor
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y]

namespace MetricProduct

structure Factorization (P : MetricProduct Y X) (F : Y → Y → ℝ)
    (f : (i : ι) → X i → X i → ℝ) : Prop where
  pos : ∀ i a b, 0 < f i a b
  eq : ∀ a b, F a b = ∏ i, f i (P.e a i) (P.e b i)

namespace Factorization

variable {F : Y → Y → ℝ} {f : (i : ι) → X i → X i → ℝ} {P : MetricProduct Y X}
    (h : Factorization P F f)
include h

lemma one (y : Y) (i : ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b, F (P.slice y i a) (P.slice y i b) = C * f i a b := by
  classical
  refine ⟨∏ j ∈ univ.erase i, f j (P.e y j) (P.e y j),prod_pos (fun _ _ => h.pos _ _ _),?_⟩
  intro a b
  rw [h.eq, ← prod_erase_mul _ _ (mem_univ i), P.coordinate, P.coordinate]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [P.unchanged _ _ (mem_erase.mp hj).1,P.unchanged _ _ (mem_erase.mp hj).1]

theorem weak [Nonempty Y] : Decreases F ↔ ∀ i, Decreases (f i) := by
  constructor
  · intro hF i g hg a ha b hb hab
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨C,hC,he⟩ := h.one y i
    have hm := hF _ (P.lift y i hg) ha hb hab
    simp only [he] at hm
    exact le_of_mul_le_mul_left hm hC
  intro hm g hg a ha b hb hab
  simp only [h.eq]
  exact prod_le_prod (fun _ _ => (h.pos _ _ _).le) (fun i _ => hm i _ (P.project hg i) ha hb hab)

theorem strict [Nonempty Y] : StrictlyDecreases F ↔ ∀ i, StrictlyDecreases (f i) := by
  constructor
  · intro hF i g hg hne a ha b hb hab
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨C,hC,he⟩ := h.one y i
    have hm := hF _ (P.lift y i hg) (by simpa only [P.slice_dist] using hne) ha hb hab
    simp only [he] at hm
    exact lt_of_mul_lt_mul_left hm hC.le
  intro hm g hg hne a ha b hb hab
  obtain ⟨j,hj⟩ := P.nontrivial hne
  simp only [h.eq]
  exact prod_lt_prod (fun _ _ => h.pos _ _ _)
    (fun i _ => strict_weak (hm i) _ (P.project hg i) ha hb hab.le)
    ⟨j,mem_univ _, hm j _ (P.project hg j) hj ha hb hab⟩

end Factorization
end MetricProduct
end
end PolarHeat
