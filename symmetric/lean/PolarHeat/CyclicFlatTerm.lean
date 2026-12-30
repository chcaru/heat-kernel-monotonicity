/-
The first term of the canonically normalized heat kernel of a type A root torus.
-/
import PolarHeat.CyclicLattices
import PolarHeat.FlatModeExpansion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

variable [FiniteDimensional ℝ V]

theorem Frame.flat_term (h : Frame r e) [DiscreteTopology (coroots e)]
    {K : ℝ → Flat (coroots e) → Flat (coroots e) → ℝ} (k : Canonical K) :
    ∃ (τ : Type) (D : Spectrum V τ), (∀ t, 0 < t → ∀ x y,
      K t (proj (coroots e) x) (proj (coroots e) y) = D.profile t (y-x)) ∧
      Leading D (single n r 0 1) (fun x => (elementary r e 1 x).re) := by
  have hi : coroots e ≤ weights e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,k,rfl⟩
    exact (weights e).sub_mem (weight e j) (weight e k)
  haveI := h.full le_rfl
  obtain ⟨τ,D,law,p,hp⟩ := flat_bands k
  have hw : Weights r 0 e FlatLaw.emptyRoots := ⟨h,le_rfl,fun g _ _ => by simp [mass]⟩
  refine ⟨τ,D,hp,?_⟩
  have hs : SmallDegree n (index e (coroots e)) := Or.inl h.origin
  rw [← h.origin]
  refine hw.single_term le_rfl hi law hs ?_
  intro i j t ht x
  obtain ⟨a,_,he⟩ := p.scale t ht
  rw [he]
  exact congrArg (a * ·) ((h.across i j).theta_eq _ _)

end
end PolarHeat.TypeA
