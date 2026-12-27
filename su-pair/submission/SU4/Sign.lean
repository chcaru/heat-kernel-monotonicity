/-
The signs on the full rectangle. Throughout, Z is the spatial
derivative normalized by v^15, and ∂ᵥ Z = v^4 Zv.
-/
import SU4.Blend

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


variable {s v : ℝ}

lemma down {x y z : ℝ} (h : y < x) (hz : z ≤ y) (hn : z ≤ 0)
    (hv : v ∈ Set.Icc 0 1) (n : ℕ) : z ≤ x * v^n := by
  have a := pow_nonneg hv.1 n
  have b := pow_le_one₀ hv.1 hv.2 (n := n)
  exact (show z ≤ z*v^n by simpa using mul_le_mul_of_nonpos_left b hn).trans
    (mul_le_mul_of_nonneg_right (hz.trans h.le) a)

lemma up {x y z : ℝ} (h : x < y) (hz : y ≤ z) (hn : 0 ≤ z)
    (hv : v ∈ Set.Icc 0 1) (n : ℕ) : x * v^n ≤ z := by
  exact (mul_le_mul_of_nonneg_right (h.le.trans hz) (pow_nonneg hv.1 n)).trans
    (mul_le_of_le_one_right hn (pow_le_one₀ hv.1 hv.2))

theorem curvature (hv : v ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc (39/40) 1) :
    1/6 < Zs v s := by
  have hh : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have a := row15.v_lo hs.2
  have b := down (z := tangent 0 576 s) (row20.v_lo hs.2)
    (by unfold tangent; linarith) (by unfold tangent; linarith) hv 5
  have c := down (row32.v_lo hs.2) le_rfl (by unfold tangent; linarith) hv 17
  have d := down (z := tangent 0 26 s) (row36.v_lo hs.2)
    (by unfold tangent; linarith) (by unfold tangent; linarith) hv 21
  have e := down (row39.v_lo hs.2) le_rfl (by unfold tangent; linarith) hv 24
  have f := down (row48.v_lo hs.2) le_rfl (by unfold tangent; linarith) hv 33
  have g := (abs_lt.mp (rem_cost hv s).2.1).1
  unfold tangent at a b c d e f
  unfold Zs polyV
  linarith only [a,b,c,d,e,f,g,hs.1]

theorem cross (hv : v ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc (39/40) 1) :
    Zv v s < -1/200 := by
  have hh : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have hh' := sq_nonneg (1-s)
  have a := row20.u_hi hs.2
  have b := up (row32.u_hi hs.2) le_rfl (by unfold quadratic; linarith) hv 12
  have c := up (z := quadratic 0 0 26 s) (row36.u_hi hs.2)
    (by unfold quadratic; linarith) (by unfold quadratic; linarith) hv 16
  have d := up (z := quadratic 0 (-1087) 36 s) (row39.u_hi hs.2)
    (by unfold quadratic; linarith) (by unfold quadratic; linarith) hv 19
  have e := up (row48.u_hi hs.2) le_rfl (by unfold quadratic; linarith) hv 28
  have f := (abs_lt.mp (rem_cost hv s).2.2).2
  have g := mul_le_mul_of_nonneg_right (show 1-s ≤ 1/40 by linarith [hs.1]) hh
  unfold quadratic at a b c d e
  unfold Zv polyW
  linarith only [a,b,c,d,e,f,g,hh]

theorem left_at_zero : Z 0 (39/40) < 0 := by
  have h := row15.u_hi (by norm_num : (39/40:ℝ) ≤ 1)
  have r := (abs_lt.mp (rem_cost (by norm_num : (0:ℝ) ∈ Set.Icc 0 1) (39/40)).1).2
  norm_num [Z,polyU]
  unfold quadratic at h
  linarith

theorem right_at_one : 1/2000 < Z 1 (199/200) := by
  have h : (199/200:ℝ) ≤ 1 := by norm_num
  have r := (abs_lt.mp (rem_cost (by norm_num : (1:ℝ) ∈ Set.Icc 0 1) (199/200)).1).1
  norm_num [Z,polyU]
  have a := row15.u_lo h
  have b := row20.u_lo h
  have c := row32.u_lo h
  have d := row36.u_lo h
  have e := row39.u_lo h
  have f := row48.u_lo h
  unfold quadratic at a b c d e f
  linarith

theorem left_at_one : Z 1 (99/100) < 0 := by
  have h : (99/100:ℝ) ≤ 1 := by norm_num
  have r := (abs_lt.mp (rem_cost (by norm_num : (1:ℝ) ∈ Set.Icc 0 1) (99/100)).1).2
  norm_num [Z,polyU]
  have a := row15.u_hi h
  have b := row20.u_hi h
  have c := row32.u_hi h
  have d := row36.u_hi h
  have e := row39.u_hi h
  have f := row48.u_hi h
  unfold quadratic at a b c d e f
  linarith

end
end HeatKernel.FirstFoot.Witness
