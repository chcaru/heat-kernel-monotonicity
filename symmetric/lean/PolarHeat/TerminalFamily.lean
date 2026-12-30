/-
From an end root and an orthogonal translate, construct the signed family including possible double roots.
-/
import PolarHeat.OrthogonalShift

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Terminal
open Signed

/-- Number from the end root a. The other n+1 simple roots are successive differences. -/
structure End (R : ι → Factor V) (q a : V) (n : ℕ) (v : ℕ → V) : Prop extends Plain R q n v where
  first : a ∈ base R q
  orth : ∀ i, 0 < i → i ≤ n → ⟪a,v i⟫ = 0
  full : ∀ x ∈ base R q, x = a ∨ ∃ i ≤ n, v i = x

variable (h : End R q a n v) (f : Frame R q)
include h f

theorem result (t : Tie R) (he : ‖v 0‖^2 = 2*ρ) (hx : ‖x‖^2 = ρ)
    (ha : ∀ i ≤ n, ⟪x,v i⟫ = -ρ * delta i 0)
    (hs : a = x ∨ (a = (2:ℝ) • x ∧ (2:ℝ) • a ∉ roots R))
    (hd : ∀ i ≤ n, (2:ℝ) • v i ∉ roots R) : Nonempty (Cartan R) := by
  let p := Shifted (n := n) v x
  let i : Fin (n+2) := ⟨0,by omega⟩
  let j : Fin (n+2) := ⟨1,by omega⟩
  have hij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hv : p i = x := by change x + partials v 0 = x;rw [partials_zero,add_zero]
  have h1 : Signed.Single p x := ⟨i,Or.inl hv.symm⟩
  have h2 : a = p i ∨ a = (2:ℝ) • p i := by rw [hv];exact hs.imp_right And.left
  have hp := h.shifted_axes f he hx ha
  have hm := f.active.mpr (h.vertex 0 (by omega)).1.1
  have hs' : space p = ⊤ := by
    apply top_unique
    rw [← f.span,Submodule.span_le]
    intro y hy
    rcases h.full y hy with rfl|⟨k,hk,rfl⟩
    · rcases h2 with ht|ht <;> rw [ht]
      · exact space_mem _ i
      exact (space _).smul_mem _ (space_mem _ i)
    exact Plain.in_space _ hk
  have hc (y) (hy : y ∈ roots R) : Form p y := by
    apply hp.contains f _ _ hy
    · intro z hz
      rcases h.full z hz with rfl|⟨k,hk,rfl⟩
      · rcases hs with ht|⟨ht,_⟩
        · rw [ht];exact Or.inl h1
        exact Or.inr (Or.inl ⟨_,h1,ht⟩)
      exact Plain.edge_form _ hk
    intro z hz ht
    rcases h.full z hz with rfl|⟨k,hk,rfl⟩
    · rw [hs.resolve_right (fun hy => hy.2 ht)];exact h1
    exact (hd k hk ht).elim
  have hr : p i ∈ roots R ∨ (2:ℝ) • p i ∈ roots R :=
    by
      rcases h2 with e|e
      · exact Or.inl (by rw [← e];exact h.first.1.1)
      exact Or.inr (by rw [← e];exact h.first.1.1)
  have d : Data R ρ (mult R (p i)) (mult R ((2:ℝ) • p i)) (mult R (v 0)) p := by
    rcases hr with hr|hr
    · exact (h.steps f hp).from_axis f.toSystem hm hs' hc hij one_ne_zero (by simpa)
    exact (h.steps f hp).from_axis f.toSystem hm hs' hc hij two_ne_zero hr
  exact d.family f.toSystem t hm (by omega)
    (fun _ => hr.imp f.active.mpr f.active.mpr)

end Terminal

end
end PolarHeat.Dynkin
