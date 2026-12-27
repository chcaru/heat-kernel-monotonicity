/-
The location of the unique critical point in physical time and its
limit, characterized by the first nonconstant representation.
-/
import SU4.Moving

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


def critical (t : ℝ) := root (amp t)
def first (s : ℝ) := value s 1 + 2*value s 5 + value s 11

variable {t s : ℝ}

theorem critical_inside (ht : 3/2 ≤ t) :
    critical t ∈ Set.Ioo (39/40) (199/200) :=
  (location (good (amp_unit ht))).1

theorem critical_start : 99/100 < critical (3/2) := by
  have h := good (by norm_num [unit] : (1:ℝ) ∈ unit)
  rw [critical,show amp (3/2) = 1 by simp [amp]]
  apply ((space_mono h).lt_iff_lt (by norm_num [rayEnd]) (on_ray h)).mp
  rw [(location h).2]
  exact left_at_one

lemma amp_diff (t : ℝ) : HasDerivAt amp (-amp t / 4) t := by
  have h := ((((hasDerivAt_id' t).sub_const (3/2)).neg).div_const 4).exp
  exact h.congr_deriv (by simp only [Pi.neg_apply,amp]; ring)

theorem critical_speed (ht : 3/2 ≤ t) :
    HasDerivAt critical (_root_.deriv critical t) t ∧ _root_.deriv critical t < 0 := by
  have h := good (amp_unit ht)
  have hd := (root_diff h).comp t (amp_diff t)
  change HasDerivAt (root ∘ amp) (_root_.deriv (root ∘ amp) t) t ∧
    _root_.deriv (root ∘ amp) t < 0
  rw [hd.deriv]
  have hz : 0 < Zs (amp t) (root (amp t)) := lt_trans (by norm_num) (h.2.2.2 _ (on_ray h))
  have hn : Zv (amp t) (root (amp t)) < 0 :=
    lt_trans (cross (amp_unit ht) (on_ray h)) (by norm_num)
  have hp := amp_pos t
  exact ⟨hd, mul_neg_of_pos_of_neg
    (div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos hn (by positivity))) hz)
    (div_neg_of_neg_of_pos (neg_neg_of_pos hp) (by norm_num))⟩

theorem critical_decreases : StrictAntiOn critical (Set.Ici (3/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun t ht => (critical_speed ht).1.continuousAt.continuousWithinAt
  · exact fun t ht => (critical_speed (Set.mem_Ici.mp (interior_subset ht))).2

lemma amp_limit : Tendsto amp atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp (f := fun t : ℝ => -(t-3/2)/4)
  rw [tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop (3/2-4*b)] with t ht
  linarith

theorem critical_limit : Tendsto critical atTop (𝓝 (root 0)) :=
  (root_diff (good (by norm_num [unit] : (0:ℝ) ∈ unit))).continuousAt.tendsto.comp amp_limit

lemma remU_zero (s : ℝ) : remU 0 s = 0 := by
  have h (k : ℕ) : rawBand (k+3) 0 s = 0 := by
    apply sum_eq_zero
    intro d hd
    have hp := d.late (by rw [(mem_shell _ _).mp hd]; omega)
    rw [Label.raw,zero_pow (by omega : d.P-15 ≠ 0),mul_zero,zero_mul]
  simp only [remU,h,tsum_zero]

theorem first_mode (s : ℝ) : Z 0 s = 8*q^15*_root_.deriv first s := by
  have hd (k : ℕ) : HasDerivAt (fun r => value r k) (rate s k) s := by
    unfold value rate
    exact ((hasDerivAt_id' s).const_mul _).cos.congr_deriv (by ring)
  have hh : HasDerivAt first (rate s 1 + 2*rate s 5 + rate s 11) s :=
    ((hd 1).add ((hd 5).const_mul 2)).add (hd 11)
  rw [hh.deriv,Z,remU_zero]
  norm_num [polyU,U,block15]
  ring

theorem first_unique {x : ℝ} (hx : x ∈ rayEnd) :
    _root_.deriv first x = 0 ↔ x = root 0 := by
  have h := good (by norm_num [unit] : (0:ℝ) ∈ unit)
  rw [← (space_mono h).injOn.eq_iff hx (on_ray h),(location h).2,first_mode]
  have := q_pos
  simp [show 8*q^15 ≠ 0 by positivity]

end
end HeatKernel.FirstFoot.Witness
