/-
Joint regularity of the closed triangle profile and its first two spatial derivatives, without dividing at a wall.
-/
import ClassicalGroups.TriangleHeat
import MatrixHeat.Joint

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

abbrev Variables := ℝ × ℝ × ℝ
abbrev Angles := ℝ × ℝ

theorem regular (q : Variables) (hq : 0 < q.1) : ContDiffAt ℝ 2 (Value heat) q := by
  let A := fun p : Variables => (p.1,(1:Mat 3),point (triple p.2.1 p.2.2))
  have ha : ContDiff ℝ 2 A := contDiff_fst.prodMk (contDiff_const.prodMk
    (Geometric.point_smooth.comp ((triple_smooth.of_le (show (2:ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd)))
  have h := (MatrixHeat.spaceTime_smooth (by decide) (A q) hq).of_le (show (2:ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)
  apply (h.comp q ha.contDiffAt).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with p hp
  exact (MatrixHeat.spaceTime_value (by decide) hp 1
    (triple_reduction.group p.2.1 p.2.2)).trans
    (by simp [MatrixHeat.heat,Value,heat,kernel]) |>.symm

theorem angular (ht : 0 < t) : ContDiff ℝ 2 (fun p : Angles => heat t p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  exact fun p => (regular (t,p) ht).comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem dx_value (h : DifferentiableAt ℝ (Value U) (t,x,y)) :
    dx U t x y = fderiv ℝ (Value U) (t,x,y) (0,1,0) :=
  (h.hasFDerivAt.comp_hasDerivAt (f := fun r => (t,r,y)) x ((hasDerivAt_const x t).prodMk
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))).deriv

theorem dy_value (h : DifferentiableAt ℝ (Value U) (t,x,y)) :
    dy U t x y = fderiv ℝ (Value U) (t,x,y) (0,0,1) :=
  (h.hasFDerivAt.comp_hasDerivAt (f := fun r => (t,x,r)) y ((hasDerivAt_const y t).prodMk
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))).deriv

theorem grad_reg (q : Variables) (hq : 0 < q.1) :
    ContDiffAt ℝ 1 (Value (dx heat)) q ∧ ContDiffAt ℝ 1 (Value (dy heat)) q := by
  have hr := (regular q hq).fderiv_right (m := 1) (by norm_num)
  constructor
  · apply (hr.clm_apply (contDiffAt_const (c := (0,1,0)))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with p hp
    exact dx_value ((regular p hp).differentiableAt (by norm_num))
  · apply (hr.clm_apply (contDiffAt_const (c := (0,0,1)))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with p hp
    exact dy_value ((regular p hp).differentiableAt (by norm_num))

theorem shifted_continuity (h : ∀ q : Variables, 0 < q.1 → ContinuousAt (Value F) q)
    (ha : 0 < a) : Continuous (Value (start a F)) := by
  let P := fun p : Variables => (a + max p.1 0,p.2)
  have hp : Continuous P := by unfold P; fun_prop
  rw [continuous_iff_continuousAt]
  exact fun p => (h (P p) (by change 0 < a + max p.1 0; positivity)).comp hp.continuousAt

theorem hdx (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun r => heat t r y) (dx heat t x y) x :=
  (((angular ht).differentiable (by norm_num)).comp
    (differentiable_id.prodMk (differentiable_const y)) x).hasDerivAt

theorem hdy (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (heat t x) (dy heat t x y) y :=
  (((angular ht).differentiable (by norm_num)).comp
    ((differentiable_const x).prodMk differentiable_id) y).hasDerivAt


theorem hxd (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun r => dx heat t r y) (dx (dx heat) t x y) x := by
  have h := ((grad_reg (t,x,y) ht).1.differentiableAt one_ne_zero).hasFDerivAt
  have d := h.comp_hasDerivAt (f := fun r => (t,r,y)) x
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))
  exact d.differentiableAt.hasDerivAt

theorem hyd (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (dy heat t x) (dy (dy heat) t x y) y := by
  have h := ((grad_reg (t,x,y) ht).2.differentiableAt one_ne_zero).hasFDerivAt
  have d := h.comp_hasDerivAt (f := fun r => (t,x,r)) y
    ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))
  exact d.differentiableAt.hasDerivAt

theorem hxx_cont (ht : 0 < t) :
    Continuous (fun p : Angles => dx (dx heat) t p.1 p.2) := by
  have h : ContDiff ℝ 1 (fun p : Angles => dx heat t p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (grad_reg (t,p) ht).1.comp p (contDiffAt_const.prodMk contDiffAt_id)
  have hc := (h.fderiv_right (m := 0) (by simp)).continuous.clm_apply (continuous_const (y := ((1,0):Angles)))
  refine hc.congr fun p => ?_
  exact ((h.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt
    (f := fun r => (r,p.2)) p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm

theorem hyy_cont (ht : 0 < t) :
    Continuous (fun p : Angles => dy (dy heat) t p.1 p.2) := by
  have h : ContDiff ℝ 1 (fun p : Angles => dy heat t p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (grad_reg (t,p) ht).2.comp p (contDiffAt_const.prodMk contDiffAt_id)
  have hc := (h.fderiv_right (m := 0) (by simp)).continuous.clm_apply (continuous_const (y := ((0,1):Angles)))
  refine hc.congr fun p => ?_
  exact ((h.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt
    (f := fun r => (p.1,r)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv.symm
end
end HeatKernel.FirstFoot.Triangle
