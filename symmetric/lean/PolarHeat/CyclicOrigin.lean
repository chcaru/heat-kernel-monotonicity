/-
The coroot lattice has degree one and its coordinate mirrors are genuine lattice symmetries.
-/
import PolarHeat.CyclicTerms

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

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology L] [IsZLattice ℝ L]

omit [FiniteDimensional ℝ V] in
lemma Frame.across (h : Frame r e) (i j : Fin n) :
    (Mirror.mk (root r e i j) 0).Allowed (coroots e) := by
  refine ⟨Or.inl rfl,?_⟩
  change ∀ z ∈ coroots e, Harmonic.reflect (root r e i j) z ∈ coroots e
  intro z hz
  by_cases hij : i = j
  · simp [reflect_eq,root,hij,hz,rescale]
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl⟩ := hx
    rw [map_sub,h.swap hij,h.swap hij]
    exact coroot _ _ _
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact (coroots e).add_mem hu hv
  | smul a v _ hv => rw [map_zsmul]; exact (coroots e).smul_mem a hv

omit [FiniteDimensional ℝ V] in
lemma Frame.origin (h : Frame r e) : index e (coroots e) = 1 := by
  let i : Fin n := ⟨0,by have := h.rank;omega⟩
  have hi : coroots e ≤ weights e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,k,rfl⟩
    exact (weights e).sub_mem (weight e j) (weight e k)
  have he : stride (coroots e) (e i) = n := by
    refine Nat.dvd_antisymm (h.divides le_rfl _) ?_
    exact Int.natCast_dvd_natCast.mp ((h.modulus _ _).mp (step_mem (coroots e) (e i)))
  rw [h.degree le_rfl hi i,he,Nat.div_self (by have := h.rank;omega)]

end
end PolarHeat.TypeA
