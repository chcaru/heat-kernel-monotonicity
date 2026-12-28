/-
Every element of SU(3) has a shortest ordered representative in the signed triangle.
-/
import ClassicalGroups.TraceComparison
import SmallRanks.Width
import SmallRanks.Ordering

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

variable {u : Vec 3}

theorem from_sorted (hu : ∑ i, u i = 0) (hw : Width u) (ho : Antitone u) :
    ∃ x y : ℝ, u = triple x y ∧ cell true x |y| := by
  rw [Fin.sum_univ_three] at hu
  let x := π*(u 0-u 2)
  let y := -π*u 1
  have h1 := ho (show (0:Fin 3) ≤ 1 by decide)
  have h2 := ho (show (1:Fin 3) ≤ 2 by decide)
  have h3 := span hw 0 2
  have he : u = triple x y := by
    funext i
    fin_cases i
    · change u 0 = (x+y)/(2*π)
      unfold x y
      field_simp
      nlinarith
    · change u 1 = -2*y/(2*π)
      unfold y
      field_simp
    change u 2 = (y-x)/(2*π)
    unfold x y
    field_simp
    nlinarith
  refine ⟨x,y,he,abs_nonneg _,?_,mul_le_of_le_one_right pi_pos.le h3,by simp⟩
  rw [← abs_of_pos (by norm_num : (3:ℝ) > 0),← abs_mul,abs_le]
  unfold x y
  constructor <;> nlinarith [pi_pos]

theorem sorted (hu : ∑ i, u i = 0) (hw : Width u) :
    ∃ x y : ℝ, ∃ p : Equiv.Perm (Fin 3), u ∘ p = triple x y ∧ cell true x |y| := by
  let p := Tuple.sort (-u)
  have h1 : ∑ i, (u ∘ p) i = 0 := (Equiv.sum_comp p u).trans hu
  have h2 : Width (u ∘ p) := by
    obtain ⟨c,hc⟩ := hw
    exact ⟨c,fun i => hc (p i)⟩
  have h3 : Antitone (u ∘ p) := fun i j hij =>
    neg_le_neg_iff.mp (show -u (p i) ≤ -u (p j) from Tuple.monotone_sort (-u) hij)
  obtain ⟨x,y,he,hc⟩ := from_sorted h1 h2 h3
  exact ⟨x,y,p,he,hc⟩

def orbit (P Q : SU 3) : Prop :=
  ∃ U : unitary (Mat 3), P.val * U.val = U.val * Q.val

theorem represent (P : SU 3) :
    ∃ x y : ℝ, cell true x |y| ∧ orbit P (triple_reduction.group x y) := by
  obtain ⟨B,h⟩ := MetricHeat.coordinates_exist (by decide : 0 < 3)
  obtain ⟨u,⟨hz,U,he⟩,_,hc,_⟩ := CommonRay.intrinsic (by decide) h 1 P
  have hw := forced_width (h := h) (by decide) U ((view_eq _ _).mpr he) hz hc
  obtain ⟨x,y,p,hs,hxy⟩ := sorted hz hw
  simp only [inv_one,one_mul] at he
  let V : unitary (Mat 3) := ⟨_,perm_unitary p⟩
  have hv : point (triple x y) * V.val = V.val * point u := hs ▸ point_perm u p
  refine ⟨x,y,hxy,U * star V,?_⟩
  change P.val * (U.val * star V.val) = U.val * star V.val * point (triple x y)
  have hh : point u * star V.val = star V.val * point (triple x y) := by
    calc
      _ = star V.val * (V.val * point u) * star V.val := by
        rw [← mul_assoc,Unitary.coe_star_mul_self,one_mul]
      _ = _ := by rw [← hv,← mul_assoc,mul_assoc,V.property.2,mul_one]
  rw [← mul_assoc,he,mul_assoc,hh,mul_assoc]

theorem orbit.value (ht : 0 < t) {P Q : SU 3} (h : orbit P Q) : density t P = density t Q := by
  obtain ⟨U,hU⟩ := h
  exact density_conjugate (by decide) ht _ _ U hU
end
end HeatKernel.FirstFoot.Triangle
