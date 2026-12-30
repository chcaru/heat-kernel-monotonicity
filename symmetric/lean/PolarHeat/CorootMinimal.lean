/-
A coset-minimal period in the compact covering lattice is purely Euclidean.
-/
import PolarHeat.ExcludedSpan
import PolarHeat.CompactPeriods

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {K : ℝ → V → ℝ} {S : ℝ → ℝ}
open Deck

omit [Fintype ι] in
lemma pure (hm : InCell (corootSpan R) z) (hz : z ∈ compactPeriods R L) :
    euclidean R z := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  have ho : ⟪u,v⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv.2 _ (coroots_curved R hu)
  have hr := cell_iff.mp hm u hu
  rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm u v,ho] at hr
  have he : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  rw [he,zero_add]
  exact fun i => (Submodule.mem_orthogonal _ _).mp hv.2 _ (Submodule.subset_span ⟨i,rfl⟩)

theorem flat_normal (he : euclidean R z) : Deck.Normal R z := by
  intro v _
  simp [curvature,he _]

end Bisector
end
end PolarHeat
