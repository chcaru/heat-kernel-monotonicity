/-
Even-flip compatible tensor harmonics span every invariant frequency packet.
-/
import PolarHeat.MixedTensor
import PolarHeat.ZonalTensor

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

variable {A : Packet V} {S : Finset (Fin (n+1))}

def span (r s : ℝ) (f : Fin (n+1) → V) :=
  Submodule.span ℝ {G | ∃ J, Aligned J ∧ G = tensor r s f J}

lemma Aligned.update (h : Aligned J) {k : ℕ} (he : k % 2 = J i % 2) :
    Aligned (Function.update J i k) := by
  simp only [Aligned,Nat.even_iff,Nat.odd_iff] at *
  rcases h with h|h
  · left; intro j
    by_cases a : j = i
    · subst j; rw [Function.update_self,he,h]
    rw [Function.update_of_ne a,h]
  right; intro j
  by_cases a : j = i
  · subst j; rw [Function.update_self,he,h]
  rw [Function.update_of_ne a,h]

theorem mixed_mem (hs : 0 < s) (hJ : Aligned J) (S : Finset (Fin (n+1))) :
    mixed r s f S J ∈ span r s f := by
  induction S using Finset.induction_on generalizing J with
  | empty =>
    apply Submodule.subset_span
    refine ⟨J,hJ,?_⟩
    funext x; simp [mixed,tensor]
  | @insert i u hi ih =>
    rw [insert_cos]
    apply cosine_span hs
    intro k hk
    rw [← insert_zonal r s f J hi k]
    exact ih (hJ.update hk)

theorem packet_mem (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R)
    (hA : A.Symmetric R) (hp : Periodic (even f) A.poly) :
    A.poly ∈ span r s f := by
  rw [product_form h hs p hA]
  refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
  obtain ⟨J,hJ,he⟩ := cos_form (A.integrality hp hv) r
  rw [he]
  rw [show cosTensor r f J = mixed r s f univ J by ext1 x; simp [mixed,cosTensor]]
  exact mixed_mem hs hJ univ

end Spheres
end
end PolarHeat.ClassicalType
