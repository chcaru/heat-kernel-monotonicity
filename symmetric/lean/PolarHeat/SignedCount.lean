/-
The coordinate counting functional has weight one on each single and double axis.
-/
import PolarHeat.SignedAtoms

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Signed

def count (p : Fin m → V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  (∑ i, sample (p i)) + (∑ i, sample ((2:ℝ) • p i)) +
    (1/2:ℝ) • ∑ i, ∑ j, if i = j then 0 else sample (p i-p j) + sample (p i+p j)

def middle (p : Fin m → V) (g : V → ℝ) := ∑ i, ∑ j, if i = j then 0 else PDE.pair g (p i) (p j)

theorem count_eval (p : Fin m → V) (g : V → ℝ) :
    count p g = (∑ i, g (p i)) + (∑ i, g ((2:ℝ) • p i)) + 1/2 * middle p g := by
  have ht (i j : Fin m) (u : (V → ℝ) →ₗ[ℝ] ℝ) :
      (if i=j then 0 else u) g = if i=j then 0 else u g := by split <;> rfl
  simp only [count,LinearMap.add_apply,LinearMap.sum_apply,sample,LinearMap.proj_apply,
    LinearMap.smul_apply,smul_eq_mul,ht,PDE.pair,middle]

omit [InnerProductSpace ℝ V] in
theorem separate (hne : ‖x‖^2 ≠ ‖y‖^2) : atom x y = 0 := by
  rw [atom,if_neg]
  rintro (rfl|rfl) <;> simp at hne

end Signed
open Signed
namespace Equiaxial
variable (h : Equiaxial ρ 0 p)
include h

theorem other (hs : ‖x‖^2 ≠ 2*ρ) : middle p (atom x) = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  split
  · rfl
  rename_i he
  rw [PDE.pair,separate (by rwa [h.size he]),separate (by rwa [h.plus_sq he]),zero_add]

theorem axis_count (i) : count p (atom (p i)) = 1 := by
  have hp := h.pos
  have hs (j) : atom (p i) (p j) = if i = j then 1 else 0 := by simpa using h.atom_axis one_ne_zero i j
  have hd (j) : atom (p i) ((2:ℝ) • p j) = 0 :=
    separate (by rw [h.norm_sq,h.double_sq];linarith)
  rw [count_eval,h.other (by rw [h.norm_sq];linarith)]
  simp [hs,hd]

theorem twice_count (i) : count p (atom ((2:ℝ) • p i)) = 1 := by
  have hp := h.pos
  have hs (j) : atom ((2:ℝ) • p i) (p j) = 0 :=
    separate (by rw [h.double_sq,h.norm_sq];linarith)
  rw [count_eval,h.other (by rw [h.double_sq];linarith)]
  simp [hs,h.atom_axis two_ne_zero]

end Equiaxial

end
end PolarHeat.Dynkin
