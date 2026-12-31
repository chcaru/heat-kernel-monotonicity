/-
The integral span of the signed pairs includes all doubles, and is exactly the D₄ lattice.
-/
import PolarHeat.FourPairCriterion

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

omit [InnerProductSpace ℝ V] in
lemma even_le_iff : even b ≤ L ↔ ∀ i j, i ≠ j → b i-b j ∈ L ∧ b i+b j ∈ L := by
  refine ⟨fun h i j _ => ⟨h (diff_mem b i j),h (ClassicalType.sum_mem b i j)⟩,fun h => ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩
  by_cases he : i = j
  · subst j
    obtain ⟨k,hk⟩ := exists_ne i
    obtain ⟨hm,hp⟩ := h i k hk.symm
    convert! L.add_mem hm hp using 1
    abel
  exact (h i j he).2

lemma pair_coroot (h : Chart r b) (i j : Fin 4) (hij : i ≠ j) :
    corootOf (rescale r (b i)-rescale r (b j)) = b i-b j ∧
    corootOf (rescale r (b i)+rescale r (b j)) = b i+b j := by
  rw [show rescale r (b i)-rescale r (b j) = rescale r (b i-b j) from (smul_sub ..).symm,
    show rescale r (b i)+rescale r (b j) = rescale r (b i+b j) from (smul_add ..).symm]
  constructor <;> apply dual_middle h.positive <;>
    simp only [norm_sub_sq_real,norm_add_sq_real,h.size,h.hf.ortho i j hij] <;> ring

theorem four_short_lower (h : Chart r b) :
    shortTest (rescale r ∘ b) (fun x => corootOf x ∈ L) ↔ even b ≤ L := by
  rw [short_iff (test_span _),even_le_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
  simp only [Function.comp_apply,(pair_coroot h i j hij).1,(pair_coroot h i j hij).2]
end
end PolarHeat.Enlarged
