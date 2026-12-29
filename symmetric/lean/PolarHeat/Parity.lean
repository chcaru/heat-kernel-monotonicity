/-
Index-two extensions and all integral intermediate period lattices.
-/
import PolarHeat.SignedCoordinates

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


omit [InnerProductSpace ℝ V] in
lemma parity {u : V} (hu : (2:ℤ) • u ∈ H)
    (hz : z ∈ H ⊔ Submodule.span ℤ {u}) : z ∈ H ∨ z-u ∈ H := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have ht := H.smul_mem (v/2) hu
  rw [← mul_smul] at ht
  by_cases he : v = v/2 * 2
  · exact .inl (H.add_mem ha (he.symm ▸ ht : v • u ∈ H))
  have he' : v = v/2*2+1 := by omega
  right
  rw [add_sub_assoc]
  exact H.add_mem ha (by rw [he',add_smul,one_smul,add_sub_cancel_right]; exact ht)

omit [InnerProductSpace ℝ V] in
lemma unit_mem (f : Fin (n+1) → V) (i) : f i ∈ cube f := Submodule.subset_span ⟨i,rfl⟩

omit [InnerProductSpace ℝ V] in
lemma sum_mem (f : Fin (n+1) → V) (i j) : f i + f j ∈ even f :=
  Submodule.subset_span ⟨i,j,rfl⟩

omit [InnerProductSpace ℝ V] in
lemma diff_mem (f : Fin (n+1) → V) (i j) : f i - f j ∈ even f := by
  simpa using (even f).sub_mem (sum_mem f i 0) (sum_mem f j 0)

omit [InnerProductSpace ℝ V] in
lemma double_mem (f : Fin (n+1) → V) (i) : (2:ℤ) • f i ∈ even f := by
  rw [two_smul]; exact sum_mem _ _ _

omit [InnerProductSpace ℝ V] in
lemma even_le (f : Fin (n+1) → V) : even f ≤ cube f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩
  exact (cube f).add_mem (unit_mem f _) (unit_mem f _)

lemma cube_le (f : Fin (n+1) → V) : cube f ≤ half f := le_sup_left

omit [InnerProductSpace ℝ V] in
lemma cube_eq (f : Fin (n+1) → V) (i) :
    cube f = even f ⊔ Submodule.span ℤ {f i} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (even_le f)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (unit_mem f i))))
  rintro _ ⟨j,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,diff_mem f j i,f i,Submodule.subset_span rfl,sub_add_cancel ..⟩

omit [InnerProductSpace ℝ V] in
lemma integral_options (lo : even f ≤ L) (hi : L ≤ cube f) : L = even f ∨ L = cube f := by
  by_cases h : L ≤ even f
  · exact .inl (le_antisymm h lo)
  obtain ⟨z,hz,hn⟩ := Set.not_subset.mp (show ¬(L : Set V) ⊆ even f from h)
  have hx := hi hz
  rw [cube_eq f 0] at hx
  have he := (parity (double_mem f 0) hx).resolve_left hn
  have hm : f 0 ∈ L := by simpa using L.sub_mem hz (lo he)
  right
  refine le_antisymm hi ?_
  rw [cube_eq f 0]
  exact sup_le lo (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm))

lemma half_cases (hz : z ∈ half f) (hn : z ∉ cube f) :
    z - (1/2:ℝ) • ∑ i, f i ∈ cube f := by
  refine (parity ?_ hz).resolve_left hn
  rw [two_smul,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  exact (cube f).sum_mem fun i _ => unit_mem f i
end
end PolarHeat.ClassicalType
