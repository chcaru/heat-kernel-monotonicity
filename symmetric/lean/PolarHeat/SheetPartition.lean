/-
The inverse image of each subset of a trivializing neighbourhood is a disjoint union of sheets.
-/
import PolarHeat.CoverBranches

open Filter Metric Bundle Set
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Sheets

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}

namespace Branches

variable (b : Branches p y) {s : Set Y} {z : Y} {i j : (p ⁻¹' {y})}

lemma projects (i : (p ⁻¹' {y})) (hz : z ∈ b.U) : p (b.q i z) = z := by
  obtain ⟨e,h⟩ := b.enumerate z hz
  rw [← h]
  exact (e i).property

lemma partition (hs : s ⊆ b.U) : p ⁻¹' s = ⋃ i, b.q i '' s := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,h⟩ := b.enumerate (p x) (hs hx)
    let u : (p ⁻¹' {p x}) := ⟨x,rfl⟩
    refine mem_iUnion.mpr ⟨e.symm u,p x,hx,?_⟩
    rw [← h,e.apply_symm_apply]
  · intro hx
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    rwa [mem_preimage,b.projects i (hs hz)]

lemma paired (hs : s ⊆ b.U) : Pairwise (fun i j => Disjoint (b.q i '' s) (b.q j '' s)) := by
  intro i j hn
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have H := congrArg p he
  rw [b.projects i (hs hz),b.projects j (hs hw)] at H
  subst w
  obtain ⟨e,h⟩ := b.enumerate z (hs hz)
  rw [← h,← h] at he
  exact hn (e.injective (Subtype.ext he.symm))

lemma slice (i : (p ⁻¹' {y})) (hs : s ⊆ b.U) :
    b.q i '' s = (b.q i '' b.U) ∩ p ⁻¹' s := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hs hz,rfl⟩,by rwa [mem_preimage,b.projects i (hs hz)]⟩
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    rw [mem_preimage,b.projects i hz] at h
    exact ⟨z,h,rfl⟩

end Branches

end Sheets
end
end PolarHeat.Riemann
