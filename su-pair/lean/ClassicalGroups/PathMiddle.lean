/-
The interpolated Hessian has no new null directions on the projective-plane orbit.
-/
import ClassicalGroups.SaddleTrace

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


def J (t s : ℝ) (P : SU 3) (X Y : Mat 3) :=
  (1-s) * (P.val * X * Y).trace.re + s * H t P X Y

theorem middle_null (ht : 0 < t) (hs : s ∈ Scene.segment) (hx : Tangent X)
    (h : ∀ Y, Tangent Y → J t s P0 X Y = 0) : off P0 X := by
  let u := (1-s)*2 + s * H t P0 A A
  let v := (1-s)*(-2) + s * H t P0 B B
  have hu : 0 < u := by
    simpa only [mul_zero,add_zero] using convex_lt hs (by norm_num : (0:ℝ) < 2) (H_A ht)
  have hv : v < 0 := by
    simpa only [mul_zero,add_zero] using convex_lt hs (by norm_num : (-2:ℝ) < 0) (H_B ht)
  have e (a b c d : ℝ) :
      u * (alpha X*a + gamma X*c + delta X*d) + v * (beta X*b) = 0 := by
    have hz := h _ (normal_tangent a b c d)
    rw [J,tr_normal hx,H_normal_right ht hx] at hz
    unfold u v
    linarith
  have h1 : alpha X = 0 := by simpa [hu.ne'] using e 1 0 0 0
  have h2 : beta X = 0 := by simpa [hv.ne] using e 0 1 0 0
  have h3 : gamma X = 0 := by simpa [hu.ne'] using e 0 0 1 0
  have h4 : delta X = 0 := by simpa [hu.ne'] using e 0 0 0 1
  simpa only [block,h1,h2,h3,h4,normal,zero_smul,add_zero,sub_zero] using off_block hx

theorem J_transfer (ht : 0 < t) {U : unitary (Mat 3)} (hp : P.val * U.val = U.val * Q.val)
    (s : ℝ) (X Y : Mat 3) :
    J t s P X (ad U Y) = J t s Q (ad (star U) X) Y := by
  have he : (P.val * X * ad U Y) * U.val = U.val * (Q.val * ad (star U) X * Y) := by
    rw [mul_assoc,from_ad,← mul_assoc, mul_assoc P.val,pull,← mul_assoc,hp]
    simp only [mul_assoc]
  rw [J,J,intertwine he,transport ht hp (pull U X) (from_ad U Y)]

theorem clean_middle (ht : 0 < t) (hs : s ∈ Scene.segment) (hp : orbit P P0)
    (hx : Tangent X) (h : ∀ Y, Tangent Y → J t s P X Y = 0) : radical t P X := by
  obtain ⟨U,hu⟩ := hp
  rw [orbit_radical ht ⟨U,hu⟩ hx,off_iff hu]
  apply middle_null ht hs (tangent_conj _ hx)
  intro Y hy
  exact (J_transfer ht hu s X Y).symm.trans (h _ (tangent_conj U hy))
end
end HeatKernel.FirstFoot.Triangle
