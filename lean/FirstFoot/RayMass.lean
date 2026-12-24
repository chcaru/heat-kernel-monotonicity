/-
The signed half-period mass is at most minus T divided by n minus one.
-/
import FirstFoot.RayTile
import FirstFoot.RayCenters

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open MeasureTheory Contour
open scoped Interval

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

theorem telescope (hr : OrderedLift n T X) (x : ℝ) :
    (∑ i ∈ range n, (x-X (0-i)-(X i-x))) =
      2*n*x - 2*(∑ i ∈ range n, pairCenter X (-1) i) - 2*T := by
  let f := fun i : ℕ => X (0-i)
  have he (i : ℕ) : x-X (0-i)-(X i-x) =
      2*x - 2*pairCenter X (-1) i + (f (i+1)-f i) := by
    unfold f pairCenter
    rw [Nat.cast_add,Nat.cast_one,show (0:ℤ)-(i+1) = -1-i by ring]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    sum_range_sub]
  unfold f
  rw [hr.shift_sub,Nat.cast_zero,sub_zero]
  ring

theorem mass_le (m : Motion n) (ht : 0 < T) :
    (∑ i ∈ range n, (lower (m.X T)-m.X T (0-i)-(m.X T i-lower (m.X T)))) ≤
      -(2*foot n*T) := by
  have hn := m.degree
  have hu : 2*lower (m.X T) ≤ ∑ i ∈ range n, pairCenter (m.X T) (-1) i := by
    have he : ({0,n-1} : Finset ℕ) ⊆ range n := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he fun i _ _ => (center_bounds m ht i).1)
    rw [sum_pair (show 0 ≠ n-1 by omega),Nat.cast_zero,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one,show (n:ℤ)-1 = -1+n-0 by ring,(m.row T ht).center_opposite]
    unfold pairCenter lower
    rw [sub_zero]
    linarith
  rw [telescope (m.row T ht).toOrderedLift]
  have hv := (center_bounds m ht 0).2
  rw [pairCenter,sub_zero,add_comm] at hv
  change lower (m.X T) ≤ foot n*T at hv
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hf : ((n:ℝ)-1)*foot n = 1 := by
    rw [foot,mul_one_div,div_self (by linarith : (n:ℝ)-1 ≠ 0)]
  linarith only [hu,mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ n-2 by linarith),
    congrArg (fun y : ℝ => y*T) hf]

theorem half_int (m : Motion n) (ht : 0 < T) :
    let f := count (m.X T) 0 (lower (m.X T))
    IntegrableOn f (Set.Ioc 0 T) ∧ (∫ t in Set.Ioc 0 T, f t) ≤ -(foot n*T) := by
  intro f
  obtain ⟨hi,hs⟩ := period_int (m.row T ht).toOrderedLift ht (lower (m.X T))
  have h0 : -T ≤ (0:ℝ) := by linarith
  have ha := hi.mono_set (Set.Ioc_subset_Ioc le_rfl ht.le)
  have hb := hi.mono_set (Set.Ioc_subset_Ioc h0 le_rfl)
  have he : (fun z => f (-z)) = f := funext (Count.even _ _ _)
  have h1 := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := T) f
  rw [he,neg_zero,intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le h0] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr ha)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hb)
  rw [intervalIntegral.integral_of_le h0,intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_of_le (h0.trans ht.le),hs] at h2
  refine ⟨hb,?_⟩
  unfold f at *
  linarith only [h1,h2,mass_le m ht]

end RayCount

end
end HeatKernel.FirstFoot
