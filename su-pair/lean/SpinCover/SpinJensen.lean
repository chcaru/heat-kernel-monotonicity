/-
Jensen's inequality and a pointwise smoothing bound by the downstairs heat kernel.
-/
import SpinCover.SpinMean

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

namespace Flow
theorem shift (p : Flow a m u) (s : ℝ) : Flow a m (fun t => u (s+t)) := by
  refine ⟨fun t => p.mem _,fun t g => ?_⟩
  simpa only [Function.comp_def,mul_one] using
    (p.time (s+t) g).comp t ((hasDerivAt_id' t).const_add s)

theorem square (p : Flow a m u) (q : Flow a (m+m) v) (h : v 0 = u 0 * u 0)
    (ht : 0 ≤ t) (g : GroupEl n) : (u t g)^2 ≤ v t g := by
  let c := u t g
  have hh := (q.sub ((p.raise (Nat.le_add_right m m)).smul (2*c))).add
    (constant a (m+m) (c^2))
  have h0 (x : GroupEl n) : 0 ≤ ((v 0 - (2*c) • u 0) + algebraMap ℝ (Space n) (c^2)) x := by
    rw [h]
    change 0 ≤ u 0 x * u 0 x - 2*c*u 0 x + c^2
    nlinarith [sq_nonneg (u 0 x - c)]
  have he := hh.positive h0 ht g
  change 0 ≤ v t g - 2*(u t g)*u t g + (u t g)^2 at he
  linarith

theorem averaged (hn : 2 ≤ n) (he : Even n) (hz : Deck z)
    (p : Flow a m u) (ht : 0 < t) (x : GroupEl n) :
    avg z x (u t) = pairing (downstairs hn x t) (u 0) := by
  rw [pair_symm (u 0)]
  exact (down_sol hn a x).dual p.solution (down_source hn he hz x) p.starts ht

theorem smooth_at (hn : 2 ≤ n) (he : Even n) (p : Flow a m u)
    (ht : 0 < t) (x : GroupEl n) : (u t x)^2 ≤ 2*‖downstairs hn x t‖*energy (u 0) := by
  obtain ⟨z,hz⟩ := has_deck (show 0 < n by omega)
  obtain ⟨v,hv,h0⟩ := flow_exists a (tower_join (p.mem 0) (p.mem 0))
  have h₁ := p.square hv h0 ht.le x
  have h₂ := p.square hv h0 ht.le (z*x)
  have hh := hv.averaged hn he hz ht x
  rw [h0,avg] at hh
  have hle : pairing (downstairs hn x t) (u 0 * u 0) ≤ ‖downstairs hn x t‖ * energy (u 0) := by
    rw [pairing_eq,energy,pairing_eq,← integral_const_mul]
    refine integral_mono (prod_int _ _) ((prod_int _ _).const_mul _) fun g => ?_
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((downstairs hn x t).norm_coe_le_norm g)) (mul_self_nonneg _)
  linarith [sq_nonneg (u t (z*x))]

end Flow
end
end HeatKernel.Spin
