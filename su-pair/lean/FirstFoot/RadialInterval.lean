/-
An entire interval of rise before the wall, proved from the determinant.
No smoothness assumption on the wrapped sum is needed.
-/
import FirstFoot.RadialContinuity
import FirstFoot.LatSegment

open Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

variable {d : ℕ} {t y : ℝ}

theorem denominator_regular (d : ℕ) (y : ℝ) :
    RegularAt (denominator d y) 0 := by
  have hs : RegularAt sinc (π*0) := by rw [mul_zero]; exact sinc_regular
  have hh := RegularAt.comp (g := fun h => π*h) hs (RegularAt.smooth (by fun_prop))
  unfold denominator
  exact ((hh.pow d).mul (RegularAt.smooth (by fun_prop))).mul (RegularAt.smooth (by fun_prop))

theorem onRay_regular (hd : 0 < d) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    RegularAt (onRay d ht y) 1 := by
  have hn : denominator d y 0 ≠ 0 := by
    rw [denominator_zero]
    exact pow_ne_zero _ (Mixed.sine hy hu).ne'
  have hj : RegularAt (joined d ht y) 0 := by
    cases d with
    | zero => omega
    | succ k => exact joined_regular k ht y
  have ha : RegularAt (adjust d t y) 0 := RegularAt.smooth (by unfold adjust; fun_prop)
  have hc : RegularAt (displaced d ht y) (1-1) := by
    rw [sub_self]
    exact (ha.mul hj).div (denominator_regular d y) hn
  exact RegularAt.comp (g := fun s => s-1) hc (RegularAt.smooth (by fun_prop))

/-- Transfer on the open segment only. No value on the terminal wall is used. -/
theorem Agrees.interval {ht : 0 < t} {H : Wronskians.Vec (d+2) → ℝ}
    (hh : Agrees d t H) (hd : 0 < d) (hg : Good d ht y) :
    ∃ b ∈ Ioo (0:ℝ) 1,
      (∀ s ∈ Ioo b 1, 0 < deriv (fun r : ℝ => H (r • lift d y)) s) ∧
      StrictMonoOn (fun r : ℝ => H (r • lift d y)) (Ioo b 1) := by
  obtain ⟨C,hC,h⟩ := hh
  obtain ⟨hy,_,hu,_,_,hp,_⟩ := hg
  have hr := onRay_regular hd ht hy hu
  have he : ∀ᶠ s in 𝓝[<] (1:ℝ), 0 < deriv (fun r : ℝ => H (r • lift d y)) s := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,hr.1.filter_mono nhdsWithin_le_nhds,
      (hr.2.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with s hs hs' hpos
    have eq : (fun r : ℝ => H (r • lift d y)) =ᶠ[𝓝 s] fun r => C*onRay d ht y r := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      rw [h y r hy hu hr.1 hr.2 _ (represents d ht y r),
        formula ht hr.2.ne (represents d ht y r)]
    rw [eq.deriv_eq,(hs'.hasDerivAt.const_mul C).deriv]
    exact mul_pos hC hpos
  obtain ⟨a,ha,hg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  change a < (1:ℝ) at ha
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha zero_lt_one)
  have hh := max_lt_iff.mp hb
  have hp' (s) (hs : s ∈ Ioo b 1) : 0 < deriv (fun r : ℝ => H (r • lift d y)) s :=
    hg ⟨hh.1.trans hs.1,hs.2⟩
  exact ⟨b,⟨hh.2,hb'⟩,hp',strictMonoOn_of_deriv_pos (convex_Ioo b 1)
    (fun s hs => (differentiableAt_of_deriv_ne_zero (hp' s hs).ne').continuousAt.continuousWithinAt)
    (fun s hs => hp' s (interior_subset hs))⟩

end Radial

namespace Lattice

open Radial

theorem rising_interval {t y : ℝ} {d : ℕ} {ht : 0 < t} (hd : 0 < d) (hg : Good d ht y) :
    ∃ b ∈ Ioo (0:ℝ) 1,
      (∀ s ∈ Ioo b 1, 0 < deriv (fun r : ℝ => wrap t (r • lift d y)) s) ∧
      StrictMonoOn (fun r : ℝ => wrap t (r • lift d y)) (Ioo b 1) :=
  (universal_agrees d ht).interval hd hg

end Lattice

end
end HeatKernel.FirstFoot
