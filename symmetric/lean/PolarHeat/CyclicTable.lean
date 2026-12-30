/-
The first heat term for every nonflat cyclic quotient, with strict positivity of the multiplier.
-/
import PolarHeat.CyclicLattices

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

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma Family.invariant (h : Family r m e R) (law : Law L R D) :
    ∀ i j t, 0 < t → ∀ x, D.profile t (Harmonic.reflect (root r e i j) x) = D.profile t x := by
  refine (h.check law.form.toSimple (P := fun v =>
    ∀ t, 0 < t → ∀ x, D.profile t (Harmonic.reflect v x) = D.profile t x) ?_).mp law.invariant
  constructor
  · intro t _ x
    simp [reflect_eq,height_eq]
  intro v
  have he : Harmonic.reflect (-v) = Harmonic.reflect v := by
    ext x
    simp [reflect_eq,height_eq,neg_div]
  rw [he]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem Family.terms (h : Family r m e R) (law : Law L R D) :
    let d := index e L
    (SmallDegree n d ∧ Leading D (single n r m d) (fun x => (elementary r e d x).re)) ∨
    (LargeDegree n d ∧ Leading D (highest n r m) (fun x => ‖elementary r e 1 x‖^2)) := by
  let g := h.model law.form
  haveI := h.discrete g.hi
  haveI := h.full g.lo
  have hw : Weights r m e R := ⟨h.toFrame,h.mult.le,h.roots⟩
  rcases degree_cases h.rank (h.index_dvd g.lo g.hi) with hs|hs
  · exact .inl ⟨hs,hw.single_term g.lo g.hi law hs (h.invariant law)⟩
  exact .inr ⟨hs,hw.pair_term g.lo g.hi law hs h.mult⟩

end
end PolarHeat.TypeA
