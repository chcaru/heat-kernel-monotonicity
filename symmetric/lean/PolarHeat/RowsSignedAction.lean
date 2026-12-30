/-
Preserving all short, doubled and mixed rows under signed reindexing.
-/
import PolarHeat.FlipAxis

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {b : Fin (n+1) → V} {p : Equiv.Perm (Fin (n+1))}

lemma Rows.signed (a : Rows R f s l m) (hc : ∀ i, b i = f (p i) ∨ b i = -f (p i)) :
    Rows R b s l m := by
  intro g hg
  have h₁ (i) : g (b i) = g (f (p i)) := by
    rcases hc i with he|he <;> rw [he]
    exact hg _
  have h₂ (i) : g ((2:ℝ) • b i) = g ((2:ℝ) • f (p i)) := by
    rcases hc i with he|he <;> rw [he]
    rw [smul_neg,hg]
  have h₃ (i j) : PDE.pair g (b i) (b j) = PDE.pair g (f (p i)) (f (p j)) := by
    rcases hc i with hi|hi <;> rcases hc j with hj|hj <;> simp only [hi,hj,PDE.pair]
    · rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]
    · rw [show -f (p i)-f (p j) = -(f (p i)+f (p j)) by abel,
        show -f (p i)+f (p j) = -(f (p i)-f (p j)) by abel,hg,hg,add_comm]
    rw [neg_sub_neg,← neg_add,hg,← neg_sub,hg]
  let F := fun i j => if i = j then (0:ℝ) else PDE.pair g (f i) (f j)
  have h₄ (i j) : (if i = j then 0 else PDE.pair g (b i) (b j)) = F (p i) (p j) := by
    simp [F,h₃]
  rw [a g hg]
  simp only [h₁,h₂,h₄]
  rw [Equiv.sum_comp p (fun i => g (f i)),Equiv.sum_comp p (fun i => g ((2:ℝ) • f i))]
  simp_rw [Equiv.sum_comp p (F _)]
  rw [Equiv.sum_comp p (fun i => ∑ j, F i j)]

lemma Family.reframe (h : Family r s l m f R) (hb : Chart r b)
    (hc : ∀ i, b i = f (p i) ∨ b i = -f (p i)) : Family r s l m b R := by
  refine ⟨hb,h.toRange,h.short,h.long,h.middle,h.rows.signed (p := p) ?_⟩
  intro i
  rcases hc i with hi|hi <;> simp [rescale,hi]

end
end PolarHeat.ClassicalType
