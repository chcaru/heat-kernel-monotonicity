/-
One displacement scale at fixed positive time. The mean
value theorem only uses continuous acceleration at the foot.
-/
import FootCurvature.Continuous
import FootCurvature.Physical

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}

def gain (d : ℕ) (t w : ℝ) :=
  -edgeSlope d t (projection d) - w * bend d t (projection d) 1

theorem intermediate (d : ℕ) (ht : 0 < t) (hw : 0 < w) (hu : 0 < u)
    (hy : 0 < projection d-u) (hz : projection d-u < 1) :
    ∃ s ∈ Set.Ioo (1-w*u) 1,
      slope d t (projection d-u) (1-w*u)/u =
        -edgeSlope d t (projection d-u) - w*bend d t (projection d-u) s := by
  let y := projection d-u
  have hh := second d ht y
  have hl : 1-w*u < 1 := sub_lt_self _ (mul_pos hw hu)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (slope d t y) (bend d t y) hl
    (fun x _ => (hh x).continuousAt.continuousWithinAt) (fun x _ => hh x)
  rw [at_end d ht hy hz] at he
  refine ⟨s,hs,?_⟩
  rw [he,sub_sub_cancel]
  unfold y
  field_simp
  ring

theorem linear_limit (hd : 2 ≤ d) (ht : 0 < t) (hw : 0 < w) :
    Tendsto (fun u => slope d t (projection d-u) (1-w*u)/u)
      (𝓝[>] 0) (𝓝 (gain d t w)) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy := hu.const_sub (projection d)
  have hz := (hu.const_mul w).const_sub 1
  rw [sub_zero] at hy
  rw [mul_zero,sub_zero] at hz
  have hh : ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ s ∈ Set.Ioo (1-w*u) 1,
      slope d t (projection d-u) (1-w*u)/u =
        -edgeSlope d t (projection d-u) - w*bend d t (projection d-u) s := by
    filter_upwards [Ioo_mem_nhdsGT hp] with u hu
    exact intermediate d ht hw hu.1 (sub_pos.mpr hu.2) (by linarith [hu.1])
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp hh
  choose! j hj using hs'
  have hj' : ∀ᶠ u in 𝓝[>] (0:ℝ), j u ∈ Set.Ioo (1-w*u) 1 ∧
      slope d t (projection d-u) (1-w*u)/u =
        -edgeSlope d t (projection d-u) - w*bend d t (projection d-u) (j u) :=
    mem_of_superset hs fun x hx => hj x hx
  have hjt : Tendsto j (𝓝[>] (0:ℝ)) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds
      (hj'.mono fun _ h => h.1.1.le) (hj'.mono fun _ h => h.1.2.le)
  have hb := ((continuous_bend d ht).tendsto (projection d,1)).comp (hy.prodMk_nhds hjt)
  have ha := ((continuous_edge d ht).tendsto _).comp hy
  exact (ha.neg.sub (hb.const_mul w)).congr' (hj'.mono fun _ h => h.2.symm)

end
end HeatKernel.FirstFoot.FootCurvature
