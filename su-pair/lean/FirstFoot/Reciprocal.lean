/-
Symmetries at infinity persist at every time. Apply the barrier to
each sign of the reflected center, using only the force at a current
maximum or minimum. This proves reciprocity of the smaller array.
-/
import FirstFoot.FlatEnd
import FirstFoot.Odds

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


variable {n : ℕ} {T : ℝ}

def labels (n : ℕ) : Finset ℤ := Ico 0 (n:ℤ)

theorem mod_mem {k : ℤ} (hn : 0 < n) : k%n ∈ labels n :=
  mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

namespace Trajectory

variable (m : Trajectory n)

theorem symmetry (a : ℤ)
    (he : ∀ i ∈ labels n, Tendsto (fun t => pairCenter (m.X t) a i/t) atTop (𝓝 0))
    (ht : 0 < T) (k : ℤ) : m.X T (a-k) = -m.X T k := by
  have hn := (m.row T ht).degree_pos ht
  have aux (s : ℝ) : s * pairCenter (m.X T) a k ≤ 0 := by
    rw [← (m.row T ht).center_mod a k]
    refine family_barrier (labels n)
      (fun i t => s * pairCenter (m.X t) a i)
      (fun i t => s * pairCenter (m.v t) a i)
      (fun i t => s * pairCenter (m.F t) a i)
      (fun i _ => continuousOn_const.mul (m.continuous_center a i))
      (fun i _ => by simp [pairCenter,m.zero]) ?_
      (fun i _ t ht' => (m.velocity_center a i t ht').const_mul s)
      (fun i _ t ht' => (m.accel_center a i t ht').const_mul s)
      ?_ _ (mod_mem hn) T ht
    · intro i hi ε hε
      have hb := (he i hi).const_mul s
      simpa only [mul_zero,← mul_div_assoc] using
        hb.eventually (gt_mem_nhds (show s*0 < ε by simpa))
    intro i _ t ht' _ hm
    have hr := m.row t ht'
    have hmax (j : ℤ) : s * pairCenter (m.X t) a j ≤ s * pairCenter (m.X t) a i := by
      rw [← hr.center_mod a j]
      exact hm _ (mod_mem hn)
    have hf := (m.law t ht').center a i
    rcases lt_trichotomy 0 s with hs|hs|hs
    · refine mul_nonneg hs.le ?_
      have hu := hf.nonneg (fun j => hr.pull_nonneg (le_of_mul_le_mul_left (hmax j) hs))
      linarith only [hu]
    · simp [← hs]
    refine mul_nonneg_of_nonpos_of_nonpos hs.le ?_
    have hl := hf.nonpos (fun j => hr.pull_nonpos
      (by by_contra! h; exact (hmax j).not_gt (mul_lt_mul_of_neg_left h hs)))
    linarith only [hl]
  have h := aux 1
  have h' := aux (-1)
  unfold pairCenter at h h'
  linarith

theorem reciprocal (he : m.flatEnd) (ht : 0 < T) (k : ℤ) :
    m.X T (-1-k) = -m.X T k := by
  refine m.symmetry (-1) ?_ ht k
  intro i hi
  obtain ⟨hi0,hi1⟩ := mem_Ico.mp hi
  have h1 := he i hi0 hi1
  have h2 := he (-1-i+n) (by omega) (by omega)
  have h := ((h1.add h2).sub (tendsto_const_nhds (x := (2:ℝ)))).div_const 2
  rw [show ((1:ℝ)+1-2)/2=0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  rw [(m.row t ht').shift,pairCenter]
  field_simp
  ring

end Trajectory

end
end HeatKernel.FirstFoot
