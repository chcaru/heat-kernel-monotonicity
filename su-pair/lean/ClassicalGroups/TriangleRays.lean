/-
Torus and group differentials agree on the signed triangle.
-/
import ClassicalGroups.Vertices

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open Transitions (space space_smooth line_zero scalar_eq scalar_first)

theorem triple_add (x y a b : ℝ) :
    triple (x+a) (y+b) = triple x y + triple a b := by
  funext i
  fin_cases i <;> simp [triple] <;> ring

theorem on_line (ht : 0 < t) (x y a b s : ℝ) :
    space (by decide) t (triple_reduction.group x y) (s • generator (triple a b)) =
      heat t (x+s*a) (y+s*b) := by
  rw [space,← generator_smul,exponential,← triple_linear]
  have h : (triple_reduction.group x y).val * point (triple (s*a) (s*b)) =
      (triple_reduction.group (x+s*a) (y+s*b)).val := by
    change point (triple x y) * point _ = point _
    rw [← point_add,triple_add]
  rw [h,MatrixHeat.field_value (by decide) ht,Complex.ofReal_re]
  rfl

theorem radial (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => heat t (s*x) (s*y))
      (x * dx heat t x |y| + |y| * dy heat t x |y|) 1 := by
  have hd := linear_derivative (F := heat)
    ((hasDerivAt_id' (1:ℝ)).mul_const x) ((hasDerivAt_id' (1:ℝ)).mul_const |y|)
    ((regular (t,1*x,1*|y|) ht).differentiableAt (by norm_num))
  have he : (fun s => heat t (s*x) (s*|y|)) = fun s => heat t (s*x) (s*y) := by
    funext s
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,← even_y ht]
  simpa only [one_mul,he] using hd

theorem stationary_radial (ht : 0 < t) (hs : stationary t (triple_reduction.group x y)) :
    x * dx heat t x |y| + |y| * dy heat t x |y| = 0 := by
  have hx : Geometric.Tangent (generator (triple x y)) :=
    ⟨skew _,traceless.mpr (triple_zero _ _)⟩
  have hd := line_zero (space_smooth (by decide) ht (triple_reduction.group x y))
    (generator (triple x y))
  simp_rw [on_line ht,hs _ hx] at hd
  have hr := ((radial ht x y).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)
    (by simp))
  simp only [Function.comp_def,add_mul,one_mul,mul_one] at hr
  exact hr.unique hd

def minimumSet (P : SU 3) : Prop := P = center 1 ∨ P = center (-1)

theorem far_orbit {P : SU 3} (hor : orbit P (triple_reduction.group π y)) (hy : |y| = π/3) :
    minimumSet P := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at hy
    rw [hy,far_point] at hor
    exact .inr (hor.scalar (scalar_eq _ _))
  rw [abs_of_nonpos h] at hy
  rw [show y = -(π/3) by linarith,other_point] at hor
  exact .inl (hor.scalar (scalar_eq _ _))

theorem center_stationary (ht : 0 < t) (j : ℤ) : stationary t (center j) :=
  fun _ hx => scalar_first _ _ ht hx

theorem critical (ht : 0 < t) (P : SU 3) :
    stationary t P ↔ P = 1 ∨ minimumSet P ∨ orbit P P0 := by
  constructor
  · intro hs
    obtain ⟨x,y,hc,hor⟩ := represent P
    have h := (zero_iff ht hc).mp (stationary_radial ht (hs.transfer ht hor))
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · rw [abs_eq_zero.mp h,pole] at hor
      exact .inl (hor.scalar (z := 1) (by rw [one_smul]; rfl))
    · rw [abs_eq_zero.mp h] at hor
      exact .inr (.inr hor)
    · exact .inr (.inl (far_orbit hor h))
  rintro (rfl|(rfl|rfl)|h)
  · exact at_involution ht (one_mul _)
  · exact center_stationary ht _
  · exact center_stationary ht _
  · exact (at_involution ht square).transfer ht h.symm
end
end HeatKernel.FirstFoot.Triangle
