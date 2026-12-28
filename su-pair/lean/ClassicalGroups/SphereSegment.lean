/-
Radially normalized segments and their continuous unitary lifts.
-/
import ClassicalGroups.AvoidZero

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

def size (x : Column n) := √(∑ i, ‖x i‖^2)
def normed (x : Column n) := (size x)⁻¹ • x
def Off (x y : Column n) := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b → a • x+b • y ≠ 0
def route (s : I) (x y : Column n) := normed ((1-s.val) • x + s.val • y)

theorem size_id (x : Column n) : (size x : ℂ)^2 = star x ⬝ᵥ x := by
  rw [size,← Complex.ofReal_pow,sq_sqrt (by positivity),Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_pow,Pi.star_apply,← starRingEnd_apply,Complex.conj_mul']

theorem size_smul (r : ℝ) (x : Column n) : size (r • x) = |r| * size x := by
  unfold size
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,← mul_sum]
  rw [sqrt_mul (by positivity),sqrt_sq (abs_nonneg _)]

theorem size_nonneg (x : Column n) : 0 ≤ size x := sqrt_nonneg _

theorem size_pos (h : x ≠ 0) : 0 < size x := by
  refine lt_of_le_of_ne (size_nonneg _) ?_
  intro he
  open scoped ComplexOrder in
    exact h (dotProduct_star_self_eq_zero.mp (by rw [← size_id,← he]; simp))

theorem Full.one (h : Full x) : size x = 1 := by
  have he := (size_id x).trans h
  have hh : size x ^ 2 = 1 := by exact_mod_cast he
  nlinarith [size_nonneg x]

theorem normed_full (h : x ≠ 0) : Full (normed x) := by
  rw [Full,← size_id,normed,size_smul,abs_of_pos (inv_pos.mpr (size_pos h)),
    inv_mul_cancel₀ (size_pos h).ne',Complex.ofReal_one,one_pow]

theorem Off.along (h : Off x y) (s : I) :
    (1-s.val) • x+s.val • y ≠ 0 :=
  h _ _ (sub_nonneg.mpr s.property.2) s.property.1 (by linarith)

theorem Off.regular (h : Off x y) (s : I) : x+route s x y ≠ 0 := by
  let a := (size ((1-s.val) • x+s.val • y))⁻¹
  have ha : 0 < a := inv_pos.mpr (size_pos (h.along s))
  have ht : 0 ≤ 1-s.val := sub_nonneg.mpr s.property.2
  have hb := s.property.1
  have hr := h (1+a*(1-s.val)) (a*s.val) (by positivity) (by positivity) (by positivity)
  rw [add_smul,one_smul,mul_smul,mul_smul,add_assoc,← smul_add] at hr
  exact hr

theorem route_start (hx : Full x) (y : Column n) : route 0 x y = x := by
  simp [route,normed,hx.one]

theorem route_end (x y : Column n) : route 1 x y = normed y := by simp [route]

theorem route_cont {A : Type*} [TopologicalSpace A] {a b : A → Column n} {s : A → I}
    (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) (hp : ∀ z, Off (a z) (b z)) :
    Continuous (fun z => route (s z) (a z) (b z)) := by
  let f (z : A) := (1-(s z).val) • a z + (s z).val • b z
  have hc : Continuous f := by unfold f; fun_prop
  have hd : Continuous (fun z => size (f z)) := by unfold size; fun_prop
  exact (hd.inv₀ (fun z => (size_pos ((hp z).along (s z))).ne')).smul hc
end
end HeatKernel.FirstFoot.Cover
