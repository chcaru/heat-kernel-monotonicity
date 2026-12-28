/-
Hessian along arbitrary angle variations, including collisions.
-/
import ClassicalGroups.LocalList

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}


def angular (x : Vec n) : E n := (0,x)

theorem angular_eq (x : Vec n) :
    angular x = ∑ i, x i • column i := by
  ext <;> simp [angular,column,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,
    ei,Pi.single_apply,sum_ite_eq]

theorem D_angular (F : Family n) (x : Vec n) (z : E n) :
    D (angular x) F.val z = ∑ i, x i * F.G i z := by
  simp [angular_eq,Family.G,D]

theorem D2_angular (F : Family n) (x : Vec n) (w z : E n) :
    D w (D (angular x) F.val) z = ∑ i, x i * D w (F.G i) z := by
  simp only [Family.G,D2_eq F.smooth,angular_eq,map_sum,map_smul,smul_eq_mul]

theorem D_gap (z w : E n) (i j : Fin n) :
    D w (gap i j) z = gap i j w := by
  have hd := D_line (gap_smooth i j) z w
  have hh : (fun r : ℝ => gap i j (z+r • w)) = fun r => gap i j z + r*gap i j w := by
    ext r
    simp [gap]
    ring
  rw [hh] at hd
  exact hd.unique (by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (gap i j w)).const_add (gap i j z))

theorem entry (F : Family n) (h : z.2 i = z.2 j) (w : E n) :
    D w (F.G i) z - D w (F.G j) z = (w.2 i - w.2 j)*F.A i j z := by
  by_cases hij : i = j
  · simp [hij]
  have he : F.G i - F.G j = gap i j * F.A i j := (funext (F.A_eq hij)).symm
  rw [← Pi.sub_apply,← D_sub (F.G_smooth i) (F.G_smooth j),he,
    D_mul (gap_smooth i j) (F.A_smooth i j)]
  simp only [D_gap,show gap i j z = 0 by exact sub_eq_zero.mpr h,
    zero_mul,add_zero]
  rfl


structure Supported (S : Finset (Fin n)) (x : Vec n) : Prop where
  off : ∀ i, i ∉ S → x i = 0
  sum : ∑ i, x i = 0

theorem Supported.reduce (h : Supported S x) (g : Fin n → ℝ) :
    ∑ i, x i * g i = ∑ i ∈ S, x i * g i := by
  exact (sum_subset (subset_univ S) fun i _ hi => by rw [h.off i hi,zero_mul]).symm

theorem Supported.total (h : Supported S x) : ∑ i ∈ S, x i = 0 := by
  simpa [h.sum] using (h.reduce (fun _ => 1)).symm

theorem Supported.pair (h : Supported S x) (hx : x ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, x i ≠ x j := by
  by_contra! he
  apply hx
  ext i
  by_cases hi : i ∈ S
  · have hs := h.total
    rw [sum_congr rfl (fun j hj => he j hj i hi),sum_const,nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne')
  exact h.off _ hi

theorem Supported.pair_sum (h : Supported S x) (g : Fin n → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (x i-x j)*(g i-g j) = 2*S.card*(∑ i, x i*g i) := by
  rw [h.reduce]
  simp only [sub_mul,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,h.total,zero_mul,
    sum_const,nsmul_eq_mul]
  simp only [mul_left_comm _ (S.card:ℝ),← mul_sum]
  ring
end
end HeatKernel.FirstFoot.Branches
