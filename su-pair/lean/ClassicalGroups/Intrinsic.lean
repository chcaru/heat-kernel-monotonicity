/-
The angle metric equals the length distance induced by the Frobenius
chord divided by sqrt 2. Rotations attain the minimum, including at the cut.
-/
import ClassicalGroups.Geodesic
import ClassicalGroups.Subdivide

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

def arc (P Q : M.El) (s : ℝ) := P * (M.frame P Q).rotate (s • M.angles P Q)

@[simp] theorem arc_zero (P Q : M.El) : M.arc P Q 0 = P := by simp [arc]
@[simp] theorem arc_one (P Q : M.El) : M.arc P Q 1 = Q := by simp [arc,M.rotate_angles]

theorem arc_dist (P Q : M.El) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    M.dist (M.arc P Q s) (M.arc P Q t) = |t-s| * M.dist P Q := by
  have he : M.arc P Q t = M.arc P Q s * (M.frame P Q).rotate ((t-s) • M.angles P Q) := by
    rw [sub_smul,Frame.rotate_sub,arc,arc,mul_assoc,mul_inv_cancel_left]
  have hn : Principal ((t-s) • M.angles P Q) := by
    intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    have hl : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.1], by linarith [hs.1,ht.2]⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (M.angles_bound _ _ i)
  rw [he,M.dist_turn _ _ hn]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  rfl

theorem arc_length (P Q : M.El) : M.LengthLE (M.arc P Q) (M.dist P Q) := by
  constructor
  · apply (M.chord_continuous_iff _).mpr
    letI := M.metric
    intro t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    have he : Tendsto (fun s => |t-s| * M.dist P Q)
        (𝓝[Set.Icc (0:ℝ) 1] t) (𝓝 0) := by
      have hc : Continuous (fun s => |t-s| * M.dist P Q) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := t) (s := Set.Icc 0 1)
    exact he.congr' (eventually_mem_nhdsWithin.mono fun _ hs => (M.arc_dist P Q hs ht).symm)
  intro n p h0 hn hp
  have hm {i : ℕ} (hi : i ≤ n) : p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨h0 ▸ hp (Nat.zero_le _) hi (Nat.zero_le _), hn ▸ hp hi (Set.mem_Iic.mpr le_rfl) hi⟩
  have he : M.dist P Q = ∑ i ∈ range n, (p (i+1)-p i) * M.dist P Q := by
    rw [← Finset.sum_mul,sum_range_sub,hn,h0,sub_zero,one_mul]
  conv_rhs => rw [he]
  refine sum_le_sum fun i hi => (M.chord_le ..).trans_eq ?_
  have hl := mem_range.mp hi
  rw [M.arc_dist _ _ (hm hl.le) (hm hl),
    abs_of_nonneg (sub_nonneg.mpr (hp hl.le hl i.le_succ))]

theorem intrinsic (P Q : M.El) :
    IsLeast {L | ∃ γ, γ 0 = P ∧ γ 1 = Q ∧ M.LengthLE γ L} (M.dist P Q) := by
  refine ⟨⟨M.arc P Q,M.arc_zero P Q,M.arc_one P Q,M.arc_length P Q⟩,?_⟩
  rintro L ⟨γ,rfl,rfl,h⟩
  exact M.length_lower h
end Model

end Polar
end
end HeatKernel.ClassicalGroups
