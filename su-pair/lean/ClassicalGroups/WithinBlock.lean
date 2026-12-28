/-
Signs in trace-free blocks and their orthogonality to the radial line.
-/
import ClassicalGroups.Axial

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}


def Flat (z : E n) (S : Finset (Fin n)) := ∀ i ∈ S, ∀ j ∈ S, z.2 i = z.2 j

theorem Supported.cross (h : Supported S x) (F : Family n) (hz : Flat z S) (hw : Flat w S) :
    D w (D (angular x) F.val) z = 0 := by
  rw [D2_angular,h.reduce]
  rcases S.eq_empty_or_nonempty with hs|⟨j,hj⟩
  · simp [hs]
  have hh (i) (hi : i ∈ S) : D w (F.G i) z = D w (F.G j) z := by
    apply sub_eq_zero.mp
    rw [entry F (hz i hi j hj),hw i hi j hj,sub_self,zero_mul]
  rw [sum_congr rfl (fun i hi => congrArg (x i * ·) (hh i hi)),← sum_mul,h.total,zero_mul]

def StrictOn (F : Family n) (z : E n) (S : Finset (Fin n)) (r : ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < r * F.A i j z

theorem StrictOn.sign (hh : StrictOn F z S r) (hz : Flat z S)
    (h : Supported S x) (hx : x ≠ 0) :
    0 < r * D (angular x) (D (angular x) F.val) z := by
  let g := fun i => D (angular x) (F.G i) z
  obtain ⟨a,ha,b,hb,hab⟩ := h.pair hx
  suffices 0 < r * (2*S.card*(∑ i, x i * g i)) by
    rw [D2_angular]
    exact pos_of_mul_pos_left (by simpa only [mul_assoc,mul_comm,mul_left_comm] using this)
      (show (0:ℝ) ≤ 2*S.card by positivity)
  rw [← h.pair_sum,mul_sum]
  have hm (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hd : x i ≠ x j) :
      0 < r*((x i-x j)*(g i-g j)) := by
    unfold g
    rw [entry F (hz i hi j hj)]
    change 0 < r*((x i - x j)*((x i - x j)*_))
    rw [show ∀ e f : ℝ, r*(e*(e*f)) = e^2*(r*f) from fun _ _ => by ring]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hd)) (hh i hi j hj (ne_of_apply_ne _ hd))
  have hn (i) (hi : i ∈ S) (j) (hj : j ∈ S) : 0 ≤ r*((x i-x j)*(g i-g j)) := by
    by_cases hd : x i = x j
    · simp [hd]
    exact (hm _ hi _ hj hd).le
  simp_rw [mul_sum]
  exact sum_pos' (fun i hi => sum_nonneg (hn i hi))
    ⟨a,ha,sum_pos' (hn a ha) ⟨b,hb,hm a ha b hb hab⟩⟩


theorem step_flat_in (S : Finset (Fin n)) : Flat (step S) S := by
  intro i hi j hj
  simp [step_val,hi,hj]

theorem step_flat_out (S : Finset (Fin n)) : Flat (step S) Sᶜ := by
  intro i hi j hj
  simp [step_val,mem_compl.mp hi,mem_compl.mp hj]

theorem at_flat (h : Flat (step S) T) (s r : ℝ) : Flat (atBlock S s r) T := by
  intro i hi j hj
  change 0 + r*(step S).2 i = 0 + r*(step S).2 j
  rw [h i hi j hj]

abbrev H (F : Family n) (z w : E n) := D w (D w F.val) z

theorem split_H (F : Family n) (hz : Flat z S) (hw : Flat w S) (h : Supported S x)
    (a : ℝ) : H F z (angular x+a • w) = H F z (angular x)+a^2*H F z w := by
  have hc := h.cross F hz hw
  have hc' := (mixed F.smooth (angular x) w z).trans hc
  rw [D2_eq F.smooth] at hc hc'
  simp only [H,D2_eq F.smooth,map_add,map_smul,_root_.add_apply,
    _root_.smul_apply,hc,hc',smul_eq_mul]
  ring

theorem StrictOn.definite (hh : StrictOn F z S r) (hz : Flat z S)
    (hw : Flat w S) (h : Supported S x) (a : ℝ) (ha : x ≠ 0 ∨ a ≠ 0)
    (hl : a = 0 ∨ 0 < r*H F z w) :
    0 < r * H F z (angular x + a • w) := by
  rw [split_H F hz hw h,mul_add,mul_left_comm r]
  by_cases hx : x = 0
  · have he : H F z (angular x) = 0 := by rw [hx,show angular (0:Vec n) = 0 from rfl];exact map_zero _
    rw [he,mul_zero,zero_add]
    have ht := ha.resolve_left (not_not.mpr hx)
    exact mul_pos (sq_pos_of_ne_zero ht) (hl.resolve_left ht)
  refine add_pos_of_pos_of_nonneg (hh.sign hz h hx) ?_
  rcases hl with rfl|hp
  · simp
  exact mul_nonneg (sq_nonneg _) hp.le
end
end HeatKernel.FirstFoot.Branches
