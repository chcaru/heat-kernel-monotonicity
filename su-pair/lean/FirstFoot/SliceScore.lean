/-
An antitone score is squeezed by differences of the same three transforms. No estimate on the score in either tail is needed.
-/
import FirstFoot.SliceTests

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

theorem compare_score {u a : ℤ → ℝ} (hu : ∀ i, 0 ≤ u i) (ha : Antitone a) (j : ℕ)
    {F G : ℝ → ℝ} (hf : ∀ s, HasSum (fun i => alpha j s i * u i) (F s))
    (hg : ∀ s, HasSum (fun i => a i * (alpha j s i * u i)) (G s)) :
    2*G 0-G (-2) ≤ a j * (2*F 0-F (-2)) ∧ a j * (2*F 0-F 2) ≤ 2*G 0-G 2 := by
  have h (s : ℝ) :
      HasSum (fun i => (a i-a j)*((2-alpha j s i)*u i))
        (2*G 0-G s-a j*(2*F 0-F s)) := by
    refine ((((hg 0).mul_left 2).sub (hg s)).sub
      ((((hf 0).mul_left 2).sub (hf s)).mul_left _)).congr_fun fun i => ?_
    rw [show alpha j 0 i = 1 by simp [alpha]]
    ring
  refine ⟨sub_nonpos.mp ?_,sub_nonneg.mp ?_⟩
  · apply (h (-2)).nonpos
    intro i
    rcases lt_or_ge i (j:ℤ) with hi|hi
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ha hi.le))
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [low hi]) (hu _))
    have he : alpha j (-2) i ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hi)) (by norm_num))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha hi))
      (mul_nonneg (by linarith only [he]) (hu _))
  apply (h 2).nonneg
  intro i
  rcases le_or_gt i (j:ℤ) with hi|hi
  · have he : alpha j 2 i ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hi)) (by norm_num))
    exact mul_nonneg (sub_nonneg.mpr (ha hi)) (mul_nonneg (by linarith only [he]) (hu _))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hi.le))
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [high hi]) (hu _))

end SliceLimit

end
end HeatKernel.FirstFoot
