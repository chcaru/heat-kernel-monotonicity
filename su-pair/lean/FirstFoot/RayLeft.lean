/-
An integral formula at the integer fold, and comparison of the kernels at two angles.
-/
import FirstFoot.RayOrder
import FirstFoot.CircleParameter

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open MeasureTheory Contour Circle
open scoped Interval

variable {X : ℤ → ℝ} {n : ℕ} {T t s : ℝ}

theorem phase_int (hr : OrderedLift n T X) (ht : 0 < T) (x : ℝ) (ha : t ∈ Heights) :
    let f := fun y => K T (cos t) y * count X 0 x y
    IntegrableOn f (Set.Ioc 0 T) ∧
      (∫ y in Set.Ioc 0 T, f y) = 2*((phase X x t+t/2)/sin t) := by
  intro f
  have hc := valid_cos (Set.Ioo_subset_Ico_self ha)
  have hs := (hr.summable_phase ht x ha).hasSum
  have hp := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hf : Continuous (k (cos t)) :=
    continuous_const.div (continuous_cosh.add continuous_const) (fun y => (hc.denom y).ne')
  have he := ((hs.add ((reverseLabel 0).hasSum_iff.mpr hs)).add
    (hasSum_ite_eq (0:ℤ) t)).div_const (sin t/2)
  have hh : HasSum (fun i : ℤ => ∫ y in X i-x..x-X (0-i), k (cos t) y)
      ((phase X x t + phase X x t + t)/(sin t/2)) := by
    refine he.congr_fun fun i => ?_
    change (∫ y in X i-x..x-X (0-i), k (cos t) y) =
      (angleTerm X x t i + angleTerm X x t (0-i) + if i = 0 then t else 0) / (sin t/2)
    rw [eq_div_iff (half_pos hp).ne',mul_comm _ (sin t/2),
      ← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => Atom.deriv ha y) ((continuous_const.mul hf).intervalIntegrable _ _),
      ← neg_sub x (X i)]
    unfold angleTerm
    split_ifs <;> first | omega | linarith only [Atom.refl ha (x-X i)]
  obtain ⟨hi,hv⟩ := Count.integral (X := X) (k := 0) (c := x) (f := k (cos t))
    (fun y => (hc.pos y).le) (fun _ => hf.intervalIntegrable _ _) hh
  obtain ⟨hj,hz⟩ := Count.fold ht hr (k_neg (cos t)) hi
  refine ⟨hj,?_⟩
  rw [hv] at hz
  change 2*(∫ y in Set.Ioc 0 T, f y) = _ at hz
  field_simp at hz ⊢
  linarith only [hz]

theorem diff_anti (ht : 0 < T) {p q : ℝ} (hp : Valid p) (hq : Valid q) (h : p ≤ q) :
    AntitoneOn (fun y => K T p y - K T q y) (Set.Icc 0 T) := by
  intro x hx y hy hxy
  have hm : MonotoneOn (fun c => K T c y - K T c x) (Set.Icc p q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun c => -W T c y - -W T c x) (convex_Icc _ _)
      (((hp.continuous ht y).sub (hp.continuous ht x)).mono
        (Set.Icc_subset_Icc le_rfl hq.2)) ?_ ?_
    · intro c hc
      obtain ⟨hl,hr⟩ := interior_subset hc
      have hu : Valid c := ⟨hp.1.trans_le hl,hr.trans hq.2⟩
      exact ((hu.parameter ht y).fun_sub (hu.parameter ht x)).hasDerivWithinAt
    intro c hc
    obtain ⟨hl,hr⟩ := interior_subset hc
    have hu : Valid c := ⟨hp.1.trans_le hl,hr.trans hq.2⟩
    exact sub_nonneg.mpr (neg_le_neg ((hu.squares ht).antitoneOn hx hy hxy))
  linarith only [hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h]

theorem diff_pos (ht : 0 < T) {p q : ℝ} (hp : Valid p) (hq : Valid q) (h : p ≤ q) (x : ℝ) :
    0 ≤ K T p x - K T q x := by
  refine sub_nonneg.mpr (hasSum_le ?_ (hq.sum ht x) (hp.sum ht x))
  intro i
  exact one_div_le_one_div_of_le (hp.denom _) (add_le_add_right h _)

end RayCount

end
end HeatKernel.FirstFoot
