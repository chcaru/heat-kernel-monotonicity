/-
Identify the intrinsic distance for every pair, and construct an
exact midpoint. Only a width bound on a minimizing lift is needed.
-/
import CommonRay.Coordinates
import CommonRay.Conjugation
import MetricHeat.Space

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open MetricHeat Geometric
open Radial (minimal)
variable {d : ℕ} {B : Fin d → Mat n} {X : Mat n}

def Halves (h : Axes B) (a b : SU n) :=
  ∃ y, h.space.dist a y = h.space.dist a b / 2 ∧ h.space.dist y b = h.space.dist a b / 2

theorem arc_midpoint (h : Axes B) (a b : SU n) (hT : Tangent X) (hm : Minimizing X)
    (hp : 0 ≤ cost X) (he : NormedSpace.exp X = (a⁻¹*b).val) :
    (h.space.dist a b)^2 = cost X ∧ Halves h a b := by
  letI := h.space.toPseudoMetricSpace
  have hX := hT.path
  rcases hp.eq_or_lt with hz|hp
  · have hx : X = 0 := speed_zero ((pairing_self hT).symm.trans hz.symm)
    have he' : a⁻¹*b = 1 := Subtype.ext (he.symm.trans (hx ▸ NormedSpace.exp_zero))
    have hab : a = b := (inv_mul_eq_one.mp he')
    subst b
    change dist a a ^ 2 = cost X ∧ _
    rw [dist_self,← hz]
    exact ⟨by norm_num,a,by change dist a a = dist a a / 2; simp,
      by change dist a a = dist a a / 2; simp⟩
  let R := √(cost X)
  have hR : 0 < R := sqrt_pos_of_pos hp
  have h0 := arc_start a hX
  have h1 : arc a X hX R = b := by
    have hv : ray X hX (R/R) = a⁻¹*b := by
      apply Subtype.ext
      change NormedSpace.exp ((R/R) • X) = _
      rw [div_self hR.ne',one_smul,he]
    rw [arc,hv,mul_inv_cancel_left]
  have hh := h.distance a hX hT hm hp (r := 0) (s := R) le_rfl hR.le le_rfl
  rw [h0,h1,sub_zero] at hh
  refine ⟨by rw [hh]; exact Real.sq_sqrt hp.le,arc a X hX (R/2),?_,?_⟩
  · have hl := h.distance a hX hT hm hp (r := 0) (s := R/2) le_rfl (half_pos hR).le
      (half_lt_self hR).le
    rw [h0,sub_zero] at hl
    exact hl.trans (congrArg (· / 2) hh.symm)
  have hr := h.distance a hX hT hm hp (r := R/2) (s := R) (half_pos hR).le
    (half_lt_self hR).le le_rfl
  rw [h1] at hr
  rw [hr,hh]; ring

theorem intrinsic (hn : 0 < n) (h : Axes B) (a b : SU n) :
    ∃ u : Vec n, Coordinates (a⁻¹*b).val u ∧ minimal u ∧
      (h.space.dist a b)^2 = cost (generator u) ∧ Halves h a b := by
  obtain ⟨u,hu,hm⟩ := log_coordinates (a⁻¹*b)
  refine ⟨u,hu,hm,?_⟩
  obtain ⟨hz,U,he⟩ := hu
  let X := MatrixHeat.turn U (generator u)
  have hc : cost X = cost (generator u) := cost_conj _ _
  have ht : Tangent X := turn_tangent U ⟨skew u,traceless.mpr hz⟩
  have hx : NormedSpace.exp X = (a⁻¹*b).val := by
    change NormedSpace.exp ((U : Mat n) * generator u * star (U : Mat n)) = _
    rw [Turns.exp_conj,← he,mul_assoc,U.property.2,mul_one]
  rw [← hc]
  exact arc_midpoint h a b ht (turn_minimizing U hz (has_width hn hm))
    ((Turns.cost_nonneg u).trans_eq hc.symm) hx

theorem midpoints (hn : 0 < n) (h : Axes B) (a b : SU n) : Halves h a b := by
  obtain ⟨_,_,_,_,hy⟩ := intrinsic hn h a b
  exact hy

end
end HeatKernel.FirstFoot.CommonRay
