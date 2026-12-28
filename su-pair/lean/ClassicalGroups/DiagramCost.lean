/-
Superadditivity of the Casimir and submultiplicativity of the absolute dimension in diagram coordinates.
-/
import ClassicalGroups.CauchyLevels

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


abbrev Shape (n : ℕ) := Fin n → ℤ
def C (d : Shape n) := casimir (base n + d)
def D (d : Shape n) := |size (base n + d)|

variable {p q : Shape n}

theorem zero_C (hn : 0 < n) : C (0:Shape n) = 0 := by simp [C,base_energy hn]
theorem zero_D (n : ℕ) : D (0:Shape n) = 1 := by
  rw [D,add_zero,← Real.sqrt_sq_eq_abs,base_size,Real.sqrt_one]
theorem nonneg_D (p : Shape n) : 0 ≤ D p := abs_nonneg _

theorem C_add (hn : 0 < n) (hp : Monotone p) (hq : Monotone q) :
    C p + C q ≤ C (p+q) := by
  have he : spread (base n+p)+spread (base n+q) ≤
      spread (base n+(p+q)) + spread (base n) := by
    simp only [spread,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h := expand_nonneg hp hq i j
    simp only [Pi.add_apply,Int.cast_add] at *
    linarith only [h]
  simp only [spread_eq hn,base_energy hn] at he
  unfold C
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith

def factor (p : Shape n) (i j : Fin n) :=
  1 + ((p j:ℝ)-p i)/((j.val:ℝ)-i.val)

theorem factor_one (hp : Monotone p) {i j : Fin n} (hij : i < j) :
    1 ≤ factor p i j := by
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp hij.le))
    (sub_nonneg.mpr (by exact_mod_cast hij.le)))

theorem normalized_D (hp : Monotone p) :
    D p = ∏ i, ∏ j ∈ Ioi i, factor p i j := by
  have he : size (base n + p) =
      size (base n) * ∏ i, ∏ j ∈ Ioi i, factor p i j := by
    rw [Moves.product,Moves.product,div_mul_eq_mul_div,← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have h : (i.val:ℝ) < j.val := by exact_mod_cast (mem_Ioi.mp hj)
    simp only [Pi.add_apply,Int.cast_add,base,Int.cast_natCast,factor]
    have := sub_ne_zero.mpr h.ne'
    field_simp;ring
  rw [D,he,abs_mul,← Real.sqrt_sq_eq_abs,base_size,Real.sqrt_one,one_mul]
  exact abs_of_nonneg (prod_nonneg fun i _ => prod_nonneg fun j hj =>
    zero_le_one.trans (factor_one hp (mem_Ioi.mp hj)))

theorem D_mul (hp : Monotone p) (hq : Monotone q) : D (p+q) ≤ D p * D q := by
  have hm : Monotone (p+q) := hp.add hq
  rw [normalized_D hm,normalized_D hp,normalized_D hq,←prod_mul_distrib]
  refine prod_le_prod (fun i _ => prod_nonneg fun j hj =>
    zero_le_one.trans (factor_one hm (mem_Ioi.mp hj))) fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun j hj => zero_le_one.trans
    (factor_one hm (mem_Ioi.mp hj))) fun j hj => ?_
  have ha := factor_one hp (mem_Ioi.mp hj)
  have hb := factor_one hq (mem_Ioi.mp hj)
  have he : factor (p+q) i j = factor p i j + factor q i j - 1 := by
    simp only [factor,Pi.add_apply,Int.cast_add];ring
  rw [he]
  nlinarith
end
end HeatKernel.FirstFoot.LateTime
