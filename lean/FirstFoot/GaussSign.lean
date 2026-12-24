/-
Track both real rays of a single Laurent series through the determinant expansion.
-/
import FirstFoot.GaussSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

def signed (σ : ℕ) (a : Coeff) : Coeff := fun j => wave σ j*a j

variable {a b : Coeff} {σ : ℕ}

theorem sign_next (σ : ℕ) (a : Coeff) : signed (σ+1) a = twist (signed σ a) := by
  funext j
  rw [signed,twist,signed,wave_next,mul_assoc]

theorem sign_period (σ : ℕ) (a : Coeff) : signed (σ+2) a = signed σ a := by
  funext j
  rw [signed,signed,wave_period]

theorem sign_additive (σ : ℕ) (a b : Coeff) :
    signed σ (a+b) = signed σ a + signed σ b := by
  funext i
  simp [signed,mul_add]

theorem sign_product (σ : ℕ) (a b : Coeff) :
    signed σ (conv a b) = conv (signed σ a) (signed σ b) := by
  induction σ with
  | zero =>
    have hz (f : Coeff) : signed 0 f = f := by funext i; simp [signed,wave]
    simp only [hz]
  | succ σ ih => rw [sign_next,sign_next,sign_next,ih,twist_conv]

theorem sign_scale (σ : ℕ) (a : Coeff) (r : ℝ) :
    signed σ (r • a) = r • signed σ a := by
  funext j
  simp [signed,mul_left_comm]

theorem sign_rapid (h : Rapid a) (σ : ℕ) : Rapid (signed σ a) := by
  intro x
  refine Summable.of_norm_bounded (h x).norm fun j => ?_
  simp [stretch,signed,Real.norm_eq_abs,wave_abs]

def Represents (f : ℕ → ℝ → ℝ → ℝ) :=
  ∃ A : Series, ∀ σ y x, f σ y x = value 0 (signed σ (A.f y)) x

namespace Represents

variable {f g : ℕ → ℝ → ℝ → ℝ}

theorem add (h : Represents f) (k : Represents g) :
    Represents (fun σ y x => f σ y x + g σ y x) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := k
  refine ⟨A.add B,fun σ y x => ?_⟩
  change _ = value 0 (signed σ (A.f y + B.f y)) x
  dsimp only
  rw [ha,hb,sign_additive,Wronskians.value,Wronskians.value,Wronskians.value,series_add (sign_rapid (A.bound.rapid y) _)
    (sign_rapid (B.bound.rapid y) _),Complex.add_re]

theorem scale (h : Represents f) (a : ℝ) : Represents (fun σ y x => a*f σ y x) := by
  obtain ⟨A,ha⟩ := h
  refine ⟨A.scale a,fun σ y x => ?_⟩
  change _ = value 0 (signed σ (a • A.f y)) x
  dsimp only
  rw [ha,sign_scale,Wronskians.value,Wronskians.value,series_scale,Complex.re_ofReal_mul]

theorem mul (h : Represents f) (k : Represents g) :
    Represents (fun σ y x => f σ y x*g σ y x) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := k
  refine ⟨A.mul B,fun σ y x => ?_⟩
  change _ = value 0 (signed σ (conv (A.f y) (B.f y))) x
  dsimp only
  rw [ha,hb,sign_product]
  simpa only [one_smul,one_mul] using (value_product (sign_rapid (A.bound.rapid y) σ)
    (sign_rapid (B.bound.rapid y) σ) 1 0 x).symm

theorem fixed (h : Represents f) (z : ℝ) : Represents (fun σ _ x => f σ z x) := by
  obtain ⟨A,ha⟩ := h
  exact ⟨Series.const (A.f z) (A.bound.rapid z),fun σ _ x => ha σ z x⟩

end Represents

end Gaussian

end
end HeatKernel.FirstFoot
