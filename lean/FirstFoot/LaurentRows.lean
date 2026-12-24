/-
Separate the two rows in the off-diagonal identity without any growth hypothesis on the weights.
-/
import FirstFoot.LaurentPair
import FirstFoot.FromMotion

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

variable {n : ℕ} {T : ℝ} {X g d : ℤ → ℝ}

theorem field_cost (hr : PeriodRow n T X) (hg : Field signedBose X (correction g))
    (hd : Summable d) :
    Summable fun z : ℤ × ℤ => d z.1 * signedBose (X z.2-X z.1) := by
  let S := fun i => ∑' j, |signedBose (X j-X i)|
  have hs : Field (fun x => |signedBose x|) X S := fun i => (hg i).summable.abs.hasSum
  have hn : 0 < n := by have := hr.degree; omega
  obtain ⟨k,_,hk⟩ := exists_max_image (range n) (fun j => S j) (nonempty_range_iff.mpr hn.ne')
  have hb (i : ℤ) : S i ≤ S k := by
    rw [← periodic_index hn (hs.periodic hr) i]
    refine hk _ (mem_range.mpr ?_)
    have := Int.emod_lt_of_pos i (show 0 < (n:ℤ) by omega)
    omega
  have hu (i : ℤ) : HasSum (fun j => |d i*signedBose (X j-X i)|) (|d i| * S i) :=
    ((hs i).mul_left |d i|).congr_fun fun j => abs_mul _ _
  apply summable_abs_iff.mp
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun i => (hu i).summable,?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => abs_nonneg _)) ?_
    (hd.abs.mul_right (S k))
  intro i
  rw [(hu i).tsum_eq]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

/-- For each pair at most one of the two integer counts is nonzero. -/
theorem orient (hr : PeriodRow n T X) (hg : Field signedBose X (correction g))
    (hd : Summable d) (hs : Summable (cross X d)) :
    Summable fun z : ℤ × ℤ => d z.1 * coeff X z.1 z.2 := by
  have hf := field_cost hr hg hd
  have hj : Summable fun z : ℤ × ℤ => d z.1 * jump z.1 z.2 + d z.2 * jump z.2 z.1 := by
    refine ((hs.add hf).add hf.prod_symm).congr fun z => ?_
    simp only [cross,coeff,Prod.fst_swap,Prod.snd_swap]
    ring
  have ht : Summable fun z : ℤ × ℤ => d z.1 * jump z.1 z.2 := by
    refine (hj.indicator {z | jump z.1 z.2 ≠ 0}).congr fun z => ?_
    by_cases hz : jump z.1 z.2 = 0
    · simp [hz]
    have he : jump z.2 z.1 = 0 := by
      unfold jump at *
      split_ifs at * <;> first | omega | rfl | contradiction
    simp [Set.indicator,hz,he]
  exact (ht.sub hf).congr fun z => (mul_sub _ _ _).symm

theorem split_total (hr : PeriodRow n T X) (hg : Field signedBose X (correction g))
    (hd : Summable d) (hs : Summable (cross X d)) :
    HasSum (fun i => d i * (g i-1-side i/2)) ((∑' z, cross X d z)/2) := by
  let F := fun z : ℤ × ℤ => d z.1 * coeff X z.1 z.2
  have hf : Summable F := orient hr hg hd hs
  have hu : HasSum (cross X d) ((∑' z, F z)+(∑' z, F z)) :=
    hf.hasSum.add ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hf.hasSum)
  rw [hu.tsum_eq,add_self_div_two]
  exact hf.hasSum.prod_fiberwise fun i => (row hg i).mul_left (d i)
end Laurent

end
end HeatKernel.FirstFoot
