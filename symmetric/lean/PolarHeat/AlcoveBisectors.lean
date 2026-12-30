/-
Bisector inequalities for global forms and simultaneous nearest representatives.
-/
import PolarHeat.AlcoveFolding

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable [Fintype ι]

variable [FiniteDimensional ℝ V]

/-- In an arbitrary intermediate form it suffices to check the central representatives. -/
theorem compare [DiscreteTopology (corootSpan R)] [Finite (group R)]
    (f : Oriented R q) (p : CentralForm R L) (d : Dominant R q x) :
    InCell L x ↔ Closed R q x ∧
      ∀ z ∈ L, Closed R q z → z ≠ 0 → 2 * ⟪x,z⟫ ≤ ‖z‖ ^ 2 := by
  constructor
  · intro hx
    exact ⟨⟨d,cell_iff.mpr fun z hz => cell_iff.mp hx _ (p.lower hz)⟩,
      fun z hz _ _ => cell_iff.mp hx z hz⟩
  rintro ⟨hc,hm⟩
  refine ⟨L.zero_mem,fun z hz => ?_⟩
  obtain ⟨y,⟨hy,he⟩,_⟩ := representative f (included p hz)
  apply le_trans _ (closest f hc hy he)
  by_cases h0 : y = 0
  · rw [h0]
  have hl : y ∈ L := by simpa using L.sub_mem hz (p.lower he)
  rw [sub_zero]
  have hi := hm y hl hy h0
  exact le_of_sq_le_sq (by rw [norm_sub_sq_real];linarith) (norm_nonneg _)

variable (f : Dynkin.Frame R q) {θ : V} (h : Highest R q θ)

/-- The highest-root bound and exactly the additional central bisectors of the form. -/
theorem bisectors (p : CentralForm R L) (d : Dominant R q x) :
    InCell L x ↔ ⟪x,θ⟫ ≤ 1 ∧
      ∀ i : Vertex R q, mark f h i = 1 → omega f i ∈ L →
        2 * ⟪x,omega f i⟫ ≤ ‖omega f i‖ ^ 2 := by
  haveI := discrete f p
  haveI := lattice f p
  haveI := group.finite p
  haveI := Deck.discrete_subgroup p.lower
  rw [compare f.toOriented p d,height_test f.toOriented h,and_iff_right d]
  apply and_congr_right
  intro _
  constructor
  · exact fun k i hi hl => k _ hl ((omega_closed f h i).mpr hi) (omega_ne f i)
  intro k z hz hc hn
  obtain ⟨i,hi,rfl⟩ := (vertices_iff f h).mp ⟨included p hz,hc,hn⟩
  exact k i hi hz

/-- Each extra period coset has one indicated vertex which realizes all these distances. -/
theorem coset (p : CentralForm R L) (hz : z ∈ L) (hn : z ∉ corootSpan R) :
    ∃! i : Vertex R q, mark f h i = 1 ∧ omega f i ∈ L ∧ z-omega f i ∈ corootSpan R ∧
      ∀ x, Closed R q x → ∀ u, z-u ∈ corootSpan R → ‖x-omega f i‖ ≤ ‖x-u‖ := by
  classical
  haveI := discrete f p
  haveI := lattice f p
  haveI := group.finite p
  haveI := Deck.discrete_subgroup p.lower
  obtain ⟨y,⟨hy,he⟩,hu⟩ := representative f.toOriented (included p hz)
  have hl : y ∈ L := by simpa using L.sub_mem hz (p.lower he)
  have hy0 : y ≠ 0 := by rintro rfl; exact hn (by simpa using he)
  obtain ⟨i,hi,rfl⟩ := (vertices_iff f h).mp ⟨included p hl,hy,hy0⟩
  refine ⟨i,⟨hi,hl,he,fun x hx u hu => closest f.toOriented hx hy ?_⟩,?_⟩
  · simpa using (corootSpan R).sub_mem he hu
  rintro j ⟨hj,_,hk,_⟩
  have heq := hu _ ⟨(omega_closed f h j).mpr hj,hk⟩
  have hh := omega_simple f j j
  rw [heq,omega_simple] at hh
  by_contra hne
  simp [hne] at hh

end Alcove

end
end PolarHeat.Harmonic
