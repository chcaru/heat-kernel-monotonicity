/-
The lattice equals the orthogonal sum of its intersections with the sectors.
-/
import PolarHeat.SectorGeometry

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

def within (L : Submodule ℤ V) (S : Submodule ℝ V) := L ⊓ S.restrictScalars ℤ

def assembled (R : ι → Factor V) (L : Submodule ℤ V) :=
  ⨆ S ∈ sectors R L, within L S

lemma in_assembled {S : Submodule ℝ V} (hs : S ∈ sectors R L)
    (hz : z ∈ L) (hm : z ∈ S) : z ∈ assembled R L :=
  (le_iSup₂_of_le _ hs le_rfl : within L S ≤ assembled R L) ⟨hz,hm⟩

lemma sector_in (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) :
    sector R L i ∈ sectors R L := Or.inr ⟨i,rfl⟩

lemma single.in_assembled (h : single R z) (hz : z ∈ L) : z ∈ assembled R L := by
  rcases h with h|⟨i,hi⟩
  · exact Deck.in_assembled (Set.mem_insert _ _) hz h.mem
  have he : block R i ≤ sector R L i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (show together R L i j from Or.inl hj).mem
  exact Deck.in_assembled (sector_in R L i) hz (he hi)

lemma axis_sector (h : together R L i j) : axis R j ∈ sector R L i :=
  Submodule.smul_mem _ _ h.mem

lemma Periods.mixed (p : Periods R L Q) (h : Match R i j)
    (hu : x = axis R i ∨ x = -axis R i) (hv : y = axis R j ∨ y = -axis R j)
    (hz : x+y ∈ L) : x+y ∈ assembled R L := by
  by_cases hi : axis R i ∈ L
  · have hx : x ∈ L := hu.elim (fun e => e ▸ hi) (fun e => e ▸ L.neg_mem hi)
    have hy : y ∈ L := by simpa using L.sub_mem hz hx
    apply Submodule.add_mem
    · apply in_assembled (sector_in R L i) hx
      rcases hu with rfl|rfl
      · exact axis_sector (together.refl ..)
      exact Submodule.neg_mem _ (axis_sector (together.refl ..))
    apply in_assembled (sector_in R L j) hy
    rcases hv with rfl|rfl
    · exact axis_sector (together.refl ..)
    exact Submodule.neg_mem _ (axis_sector (together.refl ..))
  have he (i : ι) (z : V) (ha : z = axis R i ∨ z = -axis R i) : axis R i - z ∈ L := by
    rcases ha with rfl|rfl
    · simp
    simpa [two_smul] using p.sub (p.coroot i)
  have hf : axis R i + axis R j ∈ L := by
    convert! L.add_mem (L.add_mem (he i x hu) (he j y hv)) hz using 1
    abel
  have hj : together R L i j := Or.inr ⟨h,hf,hi⟩
  apply in_assembled (sector_in R L i) hz
  exact Submodule.add_mem _
    (hu.elim (fun e => e ▸ axis_sector (together.refl ..))
      (fun e => e ▸ Submodule.neg_mem _ (axis_sector (together.refl ..))))
    (hv.elim (fun e => e ▸ axis_sector hj) (fun e => e ▸ Submodule.neg_mem _ (axis_sector hj)))

theorem Paired.decomposition (h : Paired R L) (p : Periods R L Q) :
    L = ⨆ S ∈ sectors R L, within L S := by
  refine le_antisymm (h.generated.le.trans (Submodule.span_le.mpr ?_))
    (iSup₂_le fun _ _ => inf_le_left)
  rintro _ ⟨hz,he|⟨_,_,hm,_,_,hu,hv,rfl⟩⟩
  · exact he.in_assembled hz
  exact p.mixed hm hu hv hz
end
end PolarHeat.Deck
