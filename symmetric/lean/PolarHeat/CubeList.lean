/-
Type B, C, D or BC, in one formula that also handles rank one.
-/
import PolarHeat.SignedAxes

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {n : ℕ} {f : Fin (n+1) → V} {x : V} {r : ℝ} {w : Mirror V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


def pair (g : V → ℝ) (x y : V) := g (x-y) + g (x+y)

omit [InnerProductSpace ℝ V] in
lemma pair_swap {g : V → ℝ} (hg : Function.Even g) (x y : V) : pair g y x = pair g x y := by
  rw [pair,pair,add_comm y x,← neg_sub x y,hg]

omit [InnerProductSpace ℝ V] in
lemma pair_sign {g : V → ℝ} (hg : Function.Even g) {x x' y y' : V}
    (hx : x = x' ∨ x = -x') (hy : y = y' ∨ y = -y') : pair g x y = pair g x' y' := by
  rcases hx with rfl|e <;> rcases hy with rfl|h <;> unfold pair
  · rfl
  · rw [h,sub_neg_eq_add,← sub_eq_add_neg, add_comm]
  · rw [e,show -x'-y = -(x'+y) by abel,show -x'+y = -(x'-y) by abel,hg,hg,add_comm]
  rw [e,h,show -x' - -y' = -(x'-y') by abel,show -x' + -y' = -(x'+y') by abel,hg,hg]

structure CubeList (R : ι → Factor V) (d : Fin (n+1) → V) : Prop where
  data : ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ g : V → ℝ, Function.Even g →
    mass R g = a * (∑ i, g (d i)) + b * (∑ i, g ((2:ℝ) • d i)) +
      c/2 * ∑ i, ∑ j, if i = j then 0 else pair g (d i) (d j)

variable {d : Fin (n+1) → V}

lemma even_comp {g : V → ℝ} (hg : Function.Even g) (T : V ≃ₗᵢ[ℝ] V) :
    Function.Even (g ∘ T) := fun x => by rw [Function.comp_apply,map_neg,hg,Function.comp_apply]

lemma CubeList.invariant (h : CubeList R d) {T : V ≃ₗᵢ[ℝ] V} (hs : SignedAxes d T) :
    InvariantMass R T := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨a,b,c,-,-,-,he⟩ := h.data
  intro g hg
  rw [he _ (even_comp hg T),he _ hg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (a * ·) ?_) (congrArg (b * ·) ?_))
    (congrArg (c/2 * ·) ?_)
  · refine Fintype.sum_equiv p _ _ fun i => ?_
    rcases hp i with e | e <;> simp [e, hg _]
  · refine Fintype.sum_equiv p _ _ fun i => ?_
    rcases hp i with e | e <;> simp [e, hg _]
  refine Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j => ?_
  simp only [p.injective.eq_iff]
  split
  · rfl
  simpa only [pair,Function.comp_apply,map_sub,map_add] using pair_sign hg (hp i) (hp j)
end
end PolarHeat.PDE
