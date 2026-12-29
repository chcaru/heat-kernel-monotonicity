/-
All coweights in signed coordinates. Infer the half-integral bound
and exclude half-integral periods in the presence of a short root.
-/
import PolarHeat.SignedCoroots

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


lemma Chart.cube_of (h : Chart r f) (hi : ∀ i, ∃ b : ℤ, entry r f x i = b) : x ∈ cube f := by
  choose b hb using hi
  have he : x = ∑ i, b i • f i := by
    apply h.ext
    intro j
    rw [hb,entry,inner_sum]
    simp [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,h.dual]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => (cube f).smul_mem _ (unit_mem _ _)

lemma Chart.half_of (h : Chart r f)
    (hd : ∀ i, ∃ b : ℤ, entry r f x i - entry r f x 0 = b)
    (ht : ∃ a : ℤ, 2 * entry r f x 0 = a) : x ∈ half f := by
  obtain ⟨a,ha⟩ := ht
  have hm : a • halfSum f ∈ half f :=
    (half f).smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
  apply (Submodule.sub_mem_iff_left _ hm).mp
  apply cube_le
  apply h.cube_of
  intro i
  obtain ⟨b,hb⟩ := hd i
  refine ⟨b,?_⟩
  simp [entry,inner_sub_right,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,halfSum,
    inner_sum,h.dual]
  unfold entry at ha hb
  linarith

namespace Family
variable (h : Family r s l m f R) (p : CentralForm R L)
include h p

lemma differences (hz : z ∈ L) (i j) :
    ∃ a : ℤ, entry r f z i - entry r f z j = a := by
  by_cases he : i = j
  · exact ⟨0,by simp [he]⟩
  have hh := (h.check p.toSimple (test_upper L)).mp p.upper
  simpa [entry,rescale,smul_sub,inner_sub_left] using (hh.2.2 i j he).1 z hz

lemma upper : L ≤ half f := by
  intro z hz
  apply h.half_of (fun i => h.differences p hz i 0)
  obtain ⟨i,hi⟩ := h.another 0
  have hh := (h.check p.toSimple (test_upper L)).mp p.upper
  obtain ⟨a,ha⟩ := h.differences p hz 0 i
  obtain ⟨b,hb⟩ := (hh.2.2 _ _ hi).2 z hz
  refine ⟨a+b,?_⟩
  simp only [rescale,smul_add,inner_add_left] at hb
  unfold entry rescale at ha ⊢
  rw [Int.cast_add,← ha,← hb]
  ring

theorem model : Data r s l m f R L := by
  have hl := (h.span_iff p.toSimple).mp p.lower
  refine ⟨h.toChart,h.short,h.long,h.middle,h.rows,hl.1,h.upper p,hl.2,?_⟩
  intro hs z hz
  exact h.cube_of fun i => ((h.check p.toSimple (test_upper L)).mp p.upper).1 hs i z hz

end Family
end
end PolarHeat.ClassicalType
