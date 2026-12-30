/-
The two possible active root lengths on a single simple axis and their exact mass.
-/
import PolarHeat.MultiplicitySum
import PolarHeat.BaseTypes

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

def sample (x : V) : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj x

namespace Frame
variable (f : Frame R q)
include f

theorem axial (ha : a ∈ base R q) (full : ∀ x ∈ base R q, x = a) (hx : x ∈ roots R) :
    (x = a ∨ x = -a) ∨ x = (2:ℝ) • a ∨ x = -((2:ℝ) • a) := by
  have hn := norm_ne_zero_iff.mpr (f.ne ha.1.1)
  have he : reflect a a = -a := by
    rw [reflect_eq,show height a a = 2 by rw [height_eq,real_inner_self_eq_norm_sq];field_simp]
    module
  refine f.orbit (P := fun x => (x = a ∨ x = -a) ∨ x = (2:ℝ) • a ∨ x = -((2:ℝ) • a))
    (fun y hy => Or.inl (Or.inl (full _ hy))) ?_ ?_ ?_ hx
  · intro y hy _
    rw [full _ hy];exact Or.inr (Or.inl rfl)
  · rintro _ ((rfl|rfl)|rfl|rfl) <;> simp
  intro y hy
  rw [full _ hy]
  rintro _ _ ((rfl|rfl)|rfl|rfl) <;> simp [he]

theorem axial_mass (ha : a ∈ base R q) (full : ∀ x ∈ base R q, x = a)
    (g : V → ℝ) (hg : Function.Even g) :
    mass R g = mult R a * g a + mult R ((2:ℝ) • a) * g ((2:ℝ) • a) := by
  refine rows (sample a + sample ((2:ℝ) • a)) ?_ hg
  have hn := f.ne ha.1.1
  have hd : (2:ℝ) • a ≠ a := fun e => hn (by
    rw [two_smul] at e;exact add_left_cancel (e.trans (add_zero a).symm))
  have he : (2:ℝ) • a ≠ -a := fun e => hn (by
    have hu : (3:ℝ) • a = 0 := by
      rw [show (3:ℝ) = 2+1 by norm_num,add_smul,e,one_smul,neg_add_cancel]
    exact (smul_eq_zero.mp hu).resolve_left (by norm_num))
  intro x hx
  have hs : atom a ((2:ℝ) • a) = 0 := by rw [atom_comm];simp [atom,hd,he]
  have ht : atom ((2:ℝ) • a) a = 0 := by simp [atom,hd,he]
  change atom x a + atom x ((2:ℝ) • a) = 1
  rcases f.axial ha full hx with (rfl|rfl)|rfl|rfl <;>
    simp only [atom_neg,hs,ht] <;> simp [atom]

end Frame

end
end PolarHeat.Dynkin
