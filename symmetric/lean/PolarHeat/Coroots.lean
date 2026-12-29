/-
The integer span of a crystallographic reflection set has an
additive decomposition by roots with nonnegative cross terms.
No finite-type classification or chosen simple basis is needed.
-/
import PolarHeat.Nearest

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Crystallographic (S : Set V) : Prop where
  nz : ∀ x ∈ S, x ≠ 0
  neg : ∀ x ∈ S, -x ∈ S
  reflect : ∀ x ∈ S, ∀ y ∈ S, ∃ k : ℤ,
    2 * ⟪x,y⟫ = k * ‖x‖ ^ 2 ∧ y - (k : ℝ) • x ∈ S

/-- A decomposition chosen to make the squared norm superadditive
at every step. -/
inductive RootSum (S : Set V) : V → Prop
  | empty : RootSum S 0
  | step {x y : V} (hx : x ∈ S) (hy : RootSum S y) (ha : 0 ≤ ⟪x,y⟫) :
      RootSum S (x+y)

variable {S : Set V} {x y : V}

namespace Crystallographic

lemma negative (h : Crystallographic S)
    (hx : x ∈ S) (hy : y ∈ S) (hn : ⟪x,y⟫ < 0) : x+y ∈ S ∨ ⟪x,y⟫ ≤ -‖x‖ ^ 2 := by
  obtain ⟨k,hk,hr⟩ := h.reflect _ hx _ hy
  have h' : (k : ℝ) < 0 := neg_of_mul_neg_left (hk ▸ (by linarith : 2 * ⟪x,y⟫ < 0)) (sq_nonneg _)
  have hi : k < 0 := by exact_mod_cast h'
  by_cases he : k = -1
  · left
    simpa [he,add_comm] using hr
  have hl : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
  exact Or.inr (by linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)])

lemma combine (h : Crystallographic S)
    (hx : x ∈ S) (hy : y ∈ S) (hn : ⟪x,y⟫ < 0) : x+y ∈ S ∨ x+y = 0 := by
  by_cases he : x+y ∈ S
  · exact Or.inl he
  have ha := (h.negative hx hy hn).resolve_left he
  have hb := (h.negative hy hx (by rwa [real_inner_comm])).resolve_left (by rwa [add_comm])
  rw [real_inner_comm x y] at hb
  right
  apply norm_eq_zero.mp
  nlinarith [norm_add_sq_real x y,norm_nonneg (x+y)]

lemma prepend (h : Crystallographic S) (hx : x ∈ S) (hy : RootSum S y) :
    RootSum S (x+y) := by
  induction hy generalizing x with
  | empty => exact RootSum.step hx .empty (by simp)
  | @step w u hw hu he ih =>
    by_cases hn : ⟪x,w⟫ < 0
    · rw [← add_assoc]
      rcases h.combine hx hw hn with hs|hs
      · exact ih hs
      rwa [hs,zero_add]
    rw [add_left_comm]
    exact RootSum.step hw (ih hx) (by
      rw [inner_add_right,real_inner_comm x w]; exact add_nonneg (le_of_not_gt hn) he)

lemma sum_mem (h : Crystallographic S) (hx : RootSum S x) (hy : RootSum S y) :
    RootSum S (x+y) := by
  induction hx with
  | empty => simpa
  | step ha _ _ ih => rw [add_assoc]; exact h.prepend ha ih

lemma neg_sum (h : Crystallographic S) (hx : RootSum S x) : RootSum S (-x) := by
  induction hx with
  | empty => simpa using (RootSum.empty (S := S))
  | step ha _ _ ih => rw [neg_add]; exact h.prepend (h.neg _ ha) ih

lemma decompose (h : Crystallographic S) (hx : x ∈ Submodule.span ℤ S) :
    RootSum S x := by
  let G : AddSubgroup V := {
    carrier := {y | RootSum S y}
    zero_mem' := .empty
    add_mem' := h.sum_mem
    neg_mem' := h.neg_sum }
  have he : Submodule.span ℤ S ≤ G.toIntSubmodule := by
    apply Submodule.span_le.mpr
    intro y hy
    exact (add_zero y) ▸ (h.prepend hy .empty)
  exact he hx

end Crystallographic
end
end PolarHeat
