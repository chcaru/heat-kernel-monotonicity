/-
A continuous unitary transport of one complex unit vector to another off the antipodal graph.
-/
import Mathlib
import SmallRanks.Width

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix
open scoped ComplexOrder

variable {n : ℕ} {x y : Fin n → ℂ}

abbrev Column (n : ℕ) := Fin n → ℂ
def Full (x : Column n) := star x ⬝ᵥ x = 1

def price (x y : Column n) := star (x+y) ⬝ᵥ x
def rect (x : Column n) := vecMulVec x (star x)
def slide (x y : Column n) := 1 - (price x y)⁻¹ • rect (x+y)

theorem flip_dot (x y : Column n) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp [dotProduct, star_sum,star_mul]

theorem total (hx : Full x) (hy : Full y) :
    star (x+y) ⬝ᵥ (x+y) = price x y + star (price x y) := by
  rw [price,flip_dot,star_add,add_dotProduct,add_dotProduct,
    dotProduct_add,dotProduct_add,hx,hy]
  ring

theorem price_ne (hx : Full x) (hy : Full y) (hn : x+y ≠ 0) : price x y ≠ 0 := by
  intro he
  apply hn
  apply dotProduct_star_self_eq_zero.mp
  rw [total hx hy,he,star_zero,add_zero]

theorem rect_self (x : Column n) : star (rect x) = rect x := by
  simp only [rect,star_eq_conjTranspose,conjTranspose_vecMulVec,star_star]

theorem rect_sq (x : Column n) : rect x * rect x = (star x ⬝ᵥ x) • rect x := by
  rw [rect,vecMulVec_mul_vecMulVec,vecMulVec_smul]

theorem slide_unit (hx : Full x) (hy : Full y) (hn : x+y ≠ 0) :
    slide x y ∈ unitaryGroup (Fin n) ℂ := by
  have h := price_ne hx hy hn
  have hc := star_ne_zero.mpr h
  rw [mem_unitaryGroup_iff,slide,star_sub,star_one,star_smul,rect_self,
    sub_mul,mul_sub,one_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,mul_smul_comm,
    rect_sq,total hx hy,smul_smul,smul_smul]
  rw [show (price x y)⁻¹ * star (price x y)⁻¹ * (price x y + star (price x y)) =
    (price x y)⁻¹ + star (price x y)⁻¹ by rw [star_inv₀];field_simp;ring,add_smul]
  abel

theorem slide_column (hx : Full x) (hy : Full y) (hn : x+y ≠ 0) :
    slide x y *ᵥ x = -y := by
  have h := price_ne hx hy hn
  rw [slide,sub_mulVec,one_mulVec,smul_mulVec,rect,vecMulVec_mulVec,
    ← price,show MulOpposite.op (price x y) • (x+y) = price x y • (x+y) by
      ext i; simp [mul_comm,add_mul],inv_smul_smul₀ h]
  abel

theorem self_ne (hx : Full x) : x+x ≠ 0 := by
  intro he
  have h := congrArg (fun z => star x ⬝ᵥ z) he
  simp [dotProduct_add,show star x ⬝ᵥ x = 1 from hx] at h

theorem slide_start (hx : Full x) : slide x x * slide x x = 1 := by
  have he := (slide_unit hx hx (self_ne hx)).2
  have hs : star (slide x x) = slide x x := by
    simp [slide,price,star_smul,rect_self,add_dotProduct,show star x ⬝ᵥ x = 1 from hx]
  rwa [hs] at he

theorem slide_fix (i : Fin n) (hx : x i = 0) (hy : y i = 0) :
    slide x y *ᵥ Pi.single i 1 = Pi.single i 1 := by
  rw [slide,sub_mulVec,one_mulVec,smul_mulVec,rect,vecMulVec_mulVec]
  simp [hx,hy]

theorem slide_cont {A : Type*} [TopologicalSpace A] {a b : A → Column n}
    (ha : Continuous a) (hb : Continuous b) (hp : ∀ z, price (a z) (b z) ≠ 0) :
    Continuous (fun z => slide (a z) (b z)) := by
  have hc : Continuous (fun z => price (a z) (b z)) := by unfold price dotProduct;fun_prop
  have hd : Continuous (fun z => rect (a z+b z)) := by
    apply continuous_matrix
    intro i j
    simp only [rect,vecMulVec_apply]
    fun_prop
  exact continuous_const.sub ((hc.inv₀ hp).smul hd)
end
end HeatKernel.FirstFoot.Cover
