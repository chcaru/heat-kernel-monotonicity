/-
An intrinsic identification induces a signed bijection respecting multiplicity.
-/
import PolarHeat.IntrinsicMultiplicity

open Filter Real Module Finset Submodule
open scoped Topology RealInnerProductSpace

namespace PolarHeat.JacobiFrame
noncomputable section
open PDE
attribute [local instance] normed inner finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
    {Q : ι → Factor V} {J : JacobiFrame Q} {x : V} {w : J.E}

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {κ : Type} [Fintype κ] {P : κ → Factor W} {K : JacobiFrame P}
    {A : V ≃ₗᵢ[ℝ] W} {B : J.E ≃ₗᵢ[ℝ] K.E}

/-- An isometry of flats with its induced bijection of unoriented roots. -/
structure RootMatch (Q : ι → Factor V) (P : κ → Factor W) (A : V ≃ₗᵢ[ℝ] W) where
  index : ι ≃ κ
  sign : ∀ i, A (Q i).a = (P (index i)).a ∨ A (Q i).a = -(P (index i)).a
  mult : ∀ i, (Q i).m = (P (index i)).m

namespace Aligned
variable (h : Aligned J K A B) {i : ι} {j : κ} {z : K.E}
include h

theorem matching (s : Simple Q) (p : Simple P) : Nonempty (RootMatch Q P A) := by
  choose f hf using h.occurs s
  have hi : Function.Injective f := by
    intro i k he
    have hh := reverse_sign (hf i)
    rw [he] at hh
    exact signs_unique s hh (reverse_sign (hf k))
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := h.symm.occurs p j
    exact ⟨i,signs_unique p (hf i) (reverse_sign hi)⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hi,hs⟩,hf,fun i => h.multiplicity s p (hf i)⟩⟩
end Aligned
end
end PolarHeat.JacobiFrame
