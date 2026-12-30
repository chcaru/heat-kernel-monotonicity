/-
Even-sum lattice reflections and full real span without any nonzero multiplicity assumption.
-/
import PolarHeat.VectorTerm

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

open Harmonic

lemma even_preserved {w : Mirror V} (hw : w.k = 0)
    (he : ∀ i, ∃ j, w.linear (f i) = f j ∨ w.linear (f i) = -f j) :
    w.Allowed (even f) := by
  refine ⟨Or.inl hw,?_⟩
  apply preserved
  rintro _ ⟨i,j,rfl⟩
  rw [map_add]
  obtain ⟨a,ha⟩ := he i
  obtain ⟨b,hb⟩ := he j
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb]
  · exact sum_mem _ _ _
  · rw [← sub_eq_add_neg];exact diff_mem _ _ _
  · rw [add_comm (-f a),← sub_eq_add_neg];exact diff_mem _ _ _
  rw [← neg_add];exact (even f).neg_mem (sum_mem _ _ _)

lemma Chart.even_allowed (h : Chart r f) (i j) :
    (Mirror.mk (rescale r (f i - f j)) 0).Allowed (even f) ∧
      (Mirror.mk (rescale r (f i + f j)) 0).Allowed (even f) := by
  refine ⟨even_preserved rfl (fun k => ⟨_,.inl (h.transposes i j k)⟩),
    even_preserved rfl (fun k => ?_)⟩
  change ∃ a, exchangeNeg r f i j (f k) = f a ∨ exchangeNeg r f i j (f k) = -f a
  rw [h.exchanges]
  split
  · exact ⟨_,.inr rfl⟩
  exact ⟨_,.inl rfl⟩

lemma Chart.full (h : Chart r f) (lo : even f ≤ L) [DiscreteTopology L] : IsZLattice ℝ L := by
  constructor
  apply top_unique
  rw [← h.spans,space,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have ht := Submodule.subset_span (R := ℝ) (s := (L : Set V)) (lo (double_mem f i))
  rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat] at ht
  exact (Submodule.smul_mem_iff _ two_ne_zero).mp ht

end
end PolarHeat.ClassicalType
