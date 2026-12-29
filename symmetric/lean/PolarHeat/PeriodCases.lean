/-
Presentation of every intermediate period lattice and a short test for inclusion of the even subgroup.
-/
import PolarHeat.HalfBounds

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


def halfSum (f : Fin (n+1) → V) := (1/2:ℝ) • ∑ i,f i

omit [InnerProductSpace ℝ V] in
lemma even_below (ht : f 0 + f 0 ∈ L) (hd : ∀ i,f 0 - f i ∈ L) : even f ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩
  convert! L.sub_mem ht (L.add_mem (hd i) (hd j)) using 1
  abel

lemma half_eq (lo : cube f ≤ L) (hi : L ≤ half f) (he : ¬L ≤ cube f) : L = half f := by
  obtain ⟨z,hz,hn⟩ := Set.not_subset.mp (show ¬(L : Set V) ⊆ cube f from he)
  have ht : halfSum f ∈ L := by simpa [halfSum] using L.sub_mem hz (lo (half_cases (hi hz) hn))
  exact le_antisymm hi (sup_le lo (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ht)))

lemma even_sup (lo : even f ≤ L) (hi : L ≤ half f) (hc : ¬cube f ≤ L)
    (hu : z ∈ L) (hn : z ∉ cube f) :
    L = even f ⊔ Submodule.span ℤ {z} := by
  have ht := integral_options (le_inf lo (even_le f)) (show L ⊓ cube f ≤ cube f from inf_le_right)
  have he := ht.resolve_right fun e => hc (e.symm.trans_le inf_le_left)
  have ha (y) (hy : y ∈ L) (hh : y ∈ cube f) : y ∈ even f :=
    he ▸ (show y ∈ L ⊓ cube f from ⟨hy,hh⟩)
  refine le_antisymm ?_ (sup_le lo (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)))
  intro y hy
  by_cases hh : y ∈ cube f
  · exact Submodule.mem_sup_left (ha y hy hh)
  have hb : y-z ∈ cube f := by
    simpa using (cube f).sub_mem (half_cases (hi hy) hh) (half_cases (hi hu) hn)
  exact Submodule.mem_sup.mpr ⟨y-z,ha _ (L.sub_mem hy hu) hb,z,Submodule.subset_span rfl,
    sub_add_cancel ..⟩

lemma period_cases (lo : even f ≤ L) (hi : L ≤ half f) :
    L = even f ∨ L = cube f ∨ L = half f ∨
    L = even f ⊔ Submodule.span ℤ {halfSum f} ∨
    L = even f ⊔ Submodule.span ℤ {halfSum f - f 0} := by
  by_cases h : L ≤ cube f
  · exact (integral_options lo h).imp_right Or.inl
  right;right
  by_cases h' : cube f ≤ L
  · exact .inl (half_eq h' hi h)
  obtain ⟨z,hz,hn⟩ := Set.not_subset.mp (show ¬(L : Set V) ⊆ cube f from h)
  have ht : z-halfSum f ∈ cube f := half_cases (hi hz) hn
  have h₀ : halfSum f ∉ cube f := fun e => hn (by simpa using (cube f).add_mem ht e)
  have h₁ : halfSum f - f 0 ∉ cube f := fun e =>
    h₀ (by simpa using (cube f).add_mem e (unit_mem f 0))
  rw [cube_eq f 0] at ht
  right
  rcases parity (double_mem f 0) ht with he | he
  · exact .inl (even_sup lo hi h' (by simpa using L.sub_mem hz (lo he)) h₀)
  right
  apply even_sup lo hi h' _ h₁
  convert! L.sub_mem hz (lo ((even f).add_mem he (sum_mem f 0 0))) using 1
  abel
end
end PolarHeat.ClassicalType
