/-
A product of spheres has a root in each coordinate direction, with the given multiplicity.
-/
import PolarHeat.SphereLevels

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

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

theorem mass_axis (h : Weights r 0 s f R) (i) :
    mass R (atom (rescale r (f i))) = s := by
  rw [h.rows _ (atom_even _),sum_eq_single i]
  · simp [atom]
  · intro j _ he
    have hn : ¬(rescale r (f i) = rescale r (f j) ∨ rescale r (f i) = -rescale r (f j)) := by
      intro e
      have hv := h.dual i i
      rcases e with a|a <;> rw [a] at hv <;> simp [h.dual,he] at hv
    simp only [Function.comp_apply,atom,if_neg hn]
  simp

theorem axis_root (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R) (i) :
    ∃ j, (rescale r (f i) = (R j).a ∨ rescale r (f i) = -(R j).a) ∧ (R j).m = s := by
  obtain ⟨j,e,he⟩ := p.weight _ (show 0 < mass R (atom (rescale r (f i))) by rwa [mass_axis h])
  exact ⟨j,e,he.symm.trans (mass_axis h i)⟩

theorem regular (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R) (hx : Free R x) (i) :
    sin (π * entry r f x i) ≠ 0 := by
  obtain ⟨j,e,_⟩ := axis_root h hs p i
  have ht : sin (π * ⟪(R j).a,x⟫) ≠ 0 := hx j
  rcases e with he|he <;> simp [entry,he,ht]

end Spheres
end
end PolarHeat.ClassicalType
