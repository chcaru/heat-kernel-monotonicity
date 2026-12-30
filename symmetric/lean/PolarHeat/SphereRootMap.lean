/-
Identifying individual roots from the angular mass identity, including all signs and multiplicities.
-/
import PolarHeat.ZonalAxes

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

lemma separates (h : Chart r f) (i j) (he : rescale r (f i) = rescale r (f j) ∨
    rescale r (f i) = -rescale r (f j)) : i = j := by
  by_contra hh
  have a := h.dual i i
  rcases he with he|he <;> rw [he] at a <;> simp [h.dual,Ne.symm hh] at a

theorem all_roots (h : Weights r 0 s f R) (p : Simple R) (j : ι) :
    ∃ i, rescale r (f i) = (R j).a ∨ rescale r (f i) = -(R j).a := by
  classical
  have hp : 0 < mass R (atom (R j).a) := by
    have he := p.singleton (LinearIsometryEquiv.refl ℝ V) j
    exact he.symm ▸ p.positive j
  by_contra! he
  rw [h.rows _ (atom_even _)] at hp
  have hv (i) : atom (R j).a (rescale r (f i)) = 0 := by
    have hh : (R j).a ≠ -rescale r (f i) := fun e => (he i).2 (by rw [e,neg_neg])
    simp [atom,Ne.symm (he i).1,hh]
  simp [hv] at hp

theorem roots_equiv (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R) :
    ∃ e : Fin (n+1) ≃ ι, ∀ i,
      (rescale r (f i) = (R (e i)).a ∨ rescale r (f i) = -(R (e i)).a) ∧ (R (e i)).m = s := by
  choose a ha hb using axis_root h hs p
  have h₁ : Function.Injective a := by
    intro i j he
    apply separates h.toChart
    have ht := ha i
    rw [he] at ht
    rcases ht with e|e <;> rcases ha j with g|g <;> simp [e,g]
  have h₂ : Function.Surjective a := by
    intro j
    obtain ⟨i,hj⟩ := all_roots h p j
    refine ⟨i,p.distinct _ _ ?_⟩
    rcases ha i with e|e <;> rcases hj with g|g <;> rw [e] at g <;>
      first | exact .inl g | exact .inr g | exact .inl (neg_injective g) | exact .inr (neg_eq_iff_eq_neg.mp g)
  exact ⟨Equiv.ofBijective a ⟨h₁,h₂⟩,fun i => ⟨ha i,hb i⟩⟩

end Spheres
end
end PolarHeat.ClassicalType
