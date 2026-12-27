/-
Every velocity increment is strictly positive at each positive time.
-/
import FirstFoot.ImageGain

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

open GapOrder

variable {n : ℕ} (m : Trajectory n) (hn : 0 < n)
    (hl : ∀ i, ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s))
    {T : ℝ}
include hn hl

theorem velocity_order (ht : 0 < T) : Monotone (m.v T) := by
  intro i j hij
  exact sub_nonneg.mp (ordered_derivative ht (m.distance_mono hn hl hij)
    ((m.velocity j T ht).fun_sub (m.velocity i T ht)))

theorem velocity_strict (ht : 0 < T) : StrictMono (m.v T) := by
  intro i j hij
  by_contra! h
  have he := le_antisymm (m.velocity_order hn hl ht hij.le) h
  let k := i-(n:ℤ)
  have hk : k < i := by dsimp [k]; omega
  have hr := m.row T ht
  obtain ⟨d,hd,hs⟩ := hr.separation hn
  obtain ⟨a,ha,hg⟩ := gain_deriv hr.strict hij hk T
  let C := responseCoeff d*controlSum d i+responseCoeff d*controlSum d j
  let G := fun t => gain (m.X T) i j k (2*(t-T)) - C*(m.X t j-m.X t i)
  have hG : HasDerivAt G a T := by
    have hv := (m.velocity j T ht).fun_sub (m.velocity i T ht)
    apply (hg.fun_sub (hv.const_mul C)).congr_deriv
    rw [he,sub_self,mul_zero,sub_zero]
  refine strict_velocity (v := fun t => m.v t i-m.v t j)
    (f := fun t => m.F t i-m.F t j) ht
    (fun t hu => sub_nonpos.mpr (m.velocity_order hn hl hu hij.le))
    (fun t hu => (m.accel i t hu).fun_sub (m.accel j t hu))
    (sub_eq_zero.mpr he) hG ha ?_
  intro t hT
  have hu := ht.trans hT
  have hm := m.forward hn hl (sub_pos.mpr hT) ht
  rw [add_sub_cancel] at hm
  have hl' := gain_sum hd hs hr.strict hm (m.law T ht) (m.law t hu) hij hk
  have hs' (s) (h : 0 < s) : m.X s k+2*s = m.X s i := by
    simpa only [k,sub_add_cancel] using ((m.row s h).shift k).symm
  have hstep : step (m.X T) (m.X t) i-step (m.X T) (m.X t) k = 2*(t-T) := by
    unfold step
    linarith only [hs' T ht,hs' t hu]
  rw [hstep] at hl'
  have hz : gain (m.X T) i j k (2*(T-T)) = 0 := by simp [gain,drop]
  unfold step at hl'
  dsimp only [G,C]
  rw [hz]
  linarith only [hl']

end Trajectory

end
end HeatKernel.FirstFoot
