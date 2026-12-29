/-
Orthogonal decomposition of the full tangent flat by the period-compatible root sectors.
-/
import PolarHeat.Sectors

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

omit [Fintype ι]

def curved (R : ι → Factor V) := Submodule.span ℝ (Set.range fun i => (R i).a)

def sectors (R : ι → Factor V) (L : Submodule ℤ V) : Set (Submodule ℝ V) :=
  insert (curved R)ᗮ (Set.range (sector R L))

theorem sector_curved (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) :
    sector R L i ≤ curved R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,_,rfl⟩
  exact Submodule.subset_span ⟨j,rfl⟩

lemma euclidean.mem (h : euclidean R z) : z ∈ (curved R)ᗮ := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact h i
  | zero => exact inner_zero_left _
  | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
  | smul _ _ _ ha => rw [real_inner_smul_left,ha,mul_zero]

lemma sector_orthogonal (p : Paired R L) (he : sector R L i ≠ sector R L j)
    (hx : x ∈ sector R L i) (hy : y ∈ sector R L j) : ⟪x,y⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,hb,rfl⟩ := hy
      exact orthogonal fun h => he (((ha.join p (Or.inl h)).join p hb.rev).same p)
    | zero => exact inner_zero_right _
    | add _ _ _ _ e f => rw [inner_add_right,e,f,add_zero]
    | smul _ _ _ e => rw [real_inner_smul_right,e,mul_zero]
  | zero => exact inner_zero_left _
  | add _ _ _ _ e f => rw [inner_add_left,e,f,add_zero]
  | smul _ _ _ e => rw [real_inner_smul_left,e,mul_zero]

theorem Paired.orthogonal (p : Paired R L) {S T : Submodule ℝ V}
    (hs : S ∈ sectors R L) (ht : T ∈ sectors R L) (he : S ≠ T)
    (hx : x ∈ S) (hy : y ∈ T) : ⟪x,y⟫ = 0 := by
  rcases hs with rfl|⟨i,rfl⟩ <;> rcases ht with rfl|⟨j,rfl⟩
  · exact (he rfl).elim
  · exact inner_eq_zero_symm.mp (hx _ (sector_curved _ _ _ hy))
  · exact hy _ (sector_curved _ _ _ hx)
  exact sector_orthogonal p he hx hy

theorem spanning [FiniteDimensional ℝ V] (R : ι → Factor V) (L : Submodule ℤ V) :
    (⨆ S ∈ sectors R L, S) = ⊤ := by
  apply top_unique
  rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := curved R)]
  refine sup_le (Submodule.span_le.mpr ?_) (le_iSup₂_of_le _ (Set.mem_insert _ _) le_rfl)
  rintro _ ⟨i,rfl⟩
  exact (le_iSup₂_of_le _ (show sector R L i ∈ sectors R L from
    .inr ⟨i,rfl⟩) le_rfl : sector R L i ≤ _) (together.refl R L i).mem

lemma finite_sectors [Fintype ι] (R : ι → Factor V) (L : Submodule ℤ V) :
    (sectors R L).Finite := (Set.finite_range _).insert _
end
end PolarHeat.Deck
