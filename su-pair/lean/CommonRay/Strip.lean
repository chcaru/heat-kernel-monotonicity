/-
A common strip in the edge variable and the unit ray parameter
maps into any neighborhood of the foot. Bound the slope loss in
that strip by integrating an upper bound on the second derivative.
-/
import CommonRay.EdgeLine
import CommonRay.Mixture

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {d : ℕ} {t y r : ℝ}

def onAxis (d : ℕ) (y r : ℝ) := ray _ (axis_tangent d y).path r

theorem onAxis_val (d : ℕ) (y r : ℝ) :
    (onAxis d y r).val = point (r • Radial.lift d y) := by
  change NormedSpace.exp (r • generator (Radial.lift d y)) = _
  rw [← generator_smul,exponential]

theorem onAxis_cont (d : ℕ) : Continuous fun z : ℝ × ℝ => onAxis d z.1 z.2 := by
  have hc : Continuous fun z : ℝ × ℝ => (onAxis d z.1 z.2).val := by
    simp only [onAxis_val]
    exact point_cont.comp (continuous_snd.smul ((lift_smooth d).continuous.comp continuous_fst))
  exact hc.subtype_mk _

theorem strip (d : ℕ) {U : Set (SU (d+2))} (hu : U ∈ 𝓝 (endpoint d (projection d))) :
    ∃ l ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ y in 𝓝 (projection d), ∀ r ∈ Set.Icc l 1, onAxis d y r ∈ U := by
  let F := fun z : ℝ × ℝ => onAxis d z.1 z.2
  have hh : F ⁻¹' U ∈ 𝓝 (projection d,(1:ℝ)) := (onAxis_cont d).continuousAt hu
  rw [nhds_prod_eq] at hh
  obtain ⟨V,hV,W,hW,hvw⟩ := mem_prod_iff.mp hh
  obtain ⟨a,b,⟨ha,hb⟩,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt ha zero_lt_one)
  obtain ⟨hal,h0⟩ := max_lt_iff.mp hl
  refine ⟨l,⟨h0,hl'⟩,?_⟩
  filter_upwards [hV] with y hy
  exact fun r hr => hvw (show (y,r) ∈ V ×ˢ W from
    ⟨hy,hw ⟨hal.trans_le hr.1,hr.2.trans_lt hb⟩⟩)

theorem loss (ht : 0 < t) (d : ℕ) (y : ℝ) (hr : r ≤ 1) {M : ℝ}
    (hb : ∀ u ∈ Set.Icc r 1, |bending (by omega) (axis d y) t (onAxis d y u)| ≤ M) :
    let V := velocity (by omega) (axis d y) t
    V (endpoint d y) - V (onAxis d y r) ≤ M * (1-r) := by
  have hp : 0 < d+2 := by omega
  let F := fun s => velocity hp (axis d y) t (onAxis d y s)
  let G := fun s => bending hp (axis d y) t (onAxis d y s)
  have hd (s : ℝ) : HasDerivAt F (G s) s := by
    simpa only [F,G,onAxis,one_mul] using second hp ht (axis_tangent d y) 1 s
  change F 1 - F r ≤ M * (1-r)
  rcases hr.eq_or_lt with rfl|hr'
  · simp
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F G hr'
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  exact (div_le_iff₀ (sub_pos.mpr hr')).mp
    (he.symm.le.trans ((le_abs_self _).trans (hb s (Set.Ioo_subset_Icc_self hs))))

end
end HeatKernel.FirstFoot.CommonRay
