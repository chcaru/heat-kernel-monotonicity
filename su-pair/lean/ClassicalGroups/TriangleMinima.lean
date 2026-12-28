/-
Strict coordinate descent to the nontrivial center, and all minimizing group elements.
-/
import ClassicalGroups.TriangleRays

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

theorem along_x (ht : 0 < t) (hy : 0 ≤ y) :
    StrictAntiOn (fun u => heat t u y) (Set.Icc (3*y) π) := by
  have hd : Continuous (fun u => heat t u y) :=
    continuous_iff_continuousAt.mpr fun u => (hdx ht u y).continuousAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hd.continuousOn
  rw [interior_Icc]
  intro u hu
  exact dx_neg ht (x := u) ⟨hy,hu.1.le,hu.2.le,by simp⟩ (by linarith [hu.1]) hu.2

theorem along_y (ht : 0 < t) (hx : x ≤ π) :
    StrictAntiOn (heat t x) (Set.Icc 0 (x/3)) := by
  have hd : Continuous (heat t x) :=
    continuous_iff_continuousAt.mpr fun u => (hdy ht x u).continuousAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hd.continuousOn
  rw [interior_Icc]
  intro u hu
  exact dy_neg ht (x := x) (y := u) ⟨hu.1.le,by linarith [hu.2],hx,by simp⟩ hu.1
    (by linarith [hu.2])

theorem descent (ht : 0 < t) (hc : cell true x y) (hy : y < π/3) :
    heat t π (π/3) < heat t x y := by
  have h1 := along_y ht (le_refl π) ⟨hc.1,hy.le⟩ ⟨by positivity,le_rfl⟩ hy
  have h2 := (along_x ht hc.1).antitoneOn ⟨hc.2.1,hc.2.2.1⟩
    ⟨hc.2.1.trans hc.2.2.1,le_rfl⟩ hc.2.2.1
  exact h1.trans_le h2

theorem center_value (ht : 0 < t) {P : SU 3} (h : minimumSet P) :
    density t P = heat t π (π/3) := by
  rcases h with rfl|rfl
  · rw [← other_point,even_y ht π (π/3)]; rfl
  rw [← far_point]; rfl

theorem strict_descent (ht : 0 < t) (P : SU 3) (h : ¬minimumSet P) :
    heat t π (π/3) < density t P := by
  obtain ⟨x,y,hc,hor⟩ := represent P
  have hy := cell_y hc
  rcases hy.eq_or_lt with he|hl
  · have hx : x = π := by linarith [hc.2.1,hc.2.2.1]
    rw [hx] at hor
    exact (h (far_orbit hor he)).elim
  rw [hor.value ht]
  have hp : heat t x y = heat t x |y| := by
    rcases le_total 0 y with h1|h1
    · rw [abs_of_nonneg h1]
    rw [abs_of_nonpos h1,← even_y ht]
  exact (descent ht hc hl).trans_eq hp.symm

theorem minima (ht : 0 < t) (P : SU 3) :
    (∀ Q : SU 3, density t P ≤ density t Q) ↔ P = center 1 ∨ P = center (-1) := by
  constructor
  · intro h
    exact by_contra fun hn => (strict_descent ht P hn).not_ge
      (h (triple_reduction.group π (π/3)))
  intro h Q
  rw [center_value ht h]
  by_cases hq : minimumSet Q
  · exact (center_value ht hq).symm.le
  exact (strict_descent ht Q hq).le
end
end HeatKernel.FirstFoot.Triangle
