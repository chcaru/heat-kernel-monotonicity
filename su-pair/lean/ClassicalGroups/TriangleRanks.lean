/-
Critical-level labels along the SU(3) path. Both nonidentity central minima share a single label.
-/
import ClassicalGroups.TrianglePath

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


def label (P : SU 3) : ℕ := if realTrace P.val = 3 then 2 else if realTrace P.val = -1 then 1 else 0

theorem label_le (P : SU 3) : label P ≤ 2 := by unfold label; split_ifs <;> decide

def values (t s : ℝ) :=
  Scene.mix (fun P : SU 3 => P.val.trace.re) (density t) s

theorem labels (ht : 0 < t) (s : ℝ) (hp : stationary t P) :
    (label P = 2 ∧ values t s P = (1-s)*3 + s*heat t 0 0) ∨
    (label P = 1 ∧ values t s P = (1-s)*(-1) + s*heat t π 0) ∨
    (label P = 0 ∧ values t s P = (1-s)*(-(3/2)) + s*heat t π (π/3)) := by
  have e : values t s P = (1-s)*realTrace P.val + s*density t P := rfl
  rw [e]
  rcases (critical ht P).mp hp with rfl|hp|hp
  · left
    have he : density t (1:SU 3) = heat t 0 0 := by rw [← pole]; rfl
    simp only [label,re_pole,he,↓reduceIte,and_self]
  · right; right
    norm_num [label,re_min hp,center_value ht hp]
  right; left
  have he : density t P = heat t π 0 := hp.value ht
  norm_num [label,re_middle hp,he]

theorem convex_lt {a b c d : ℝ} (hs : s ∈ Scene.segment)
    (h1 : a < b) (h2 : c < d) : (1-s)*a + s*c < (1-s)*b + s*d := by
  rcases hs.1.eq_or_lt with h|h
  · simpa [← h] using h1
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hs.2))
    (mul_lt_mul_of_pos_left h2 h)

theorem equal_labels (ht : 0 < t) (hs : s ∈ Scene.segment) (hp : stationary t P)
    (hq : stationary t Q) : values t s P = values t s Q ↔ label P = label Q := by
  have e₁ : heat t π 0 < heat t 0 0 :=
    along_x ht le_rfl ⟨by norm_num,pi_pos.le⟩ ⟨by simpa using pi_pos.le,le_rfl⟩ pi_pos
  have e₂ : heat t π (π/3) < heat t π 0 :=
    along_y ht le_rfl ⟨le_rfl,by positivity⟩ ⟨by positivity,le_rfl⟩ (by positivity)
  have a := convex_lt hs (by norm_num : (-1:ℝ) < 3) e₁
  have b := convex_lt hs (by norm_num : -(3/2:ℝ) < -1) e₂
  have c := b.trans a
  rcases labels ht s hp with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;>
    rcases labels ht s hq with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
    rw [h,k,u,v] <;> norm_num <;> linarith
end
end HeatKernel.FirstFoot.Triangle
