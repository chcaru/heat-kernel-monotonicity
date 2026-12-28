/-
Vandermonde differentiation along a power-sum gradient. Each gap
has derivative proportional to the gap itself, without any division.
-/
import ClassicalGroups.AngularMoment

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

theorem derivative_product {ι : Type*} (s : Finset ι) {a x : ℝ}
    {f : ι → ℝ → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f i x * a * b i) x) :
    HasDerivAt (fun u => ∏ i ∈ s, f i u)
    ((∏ i ∈ s, f i x) * a * ∑ i ∈ s, b i) x := by
  classical
  apply (HasDerivAt.fun_finsetProd h).congr_deriv
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by
    rw [smul_eq_mul,← mul_assoc,← mul_assoc,prod_erase_mul _ _ hi]

theorem denom_smooth : ContDiff ℝ 1 (@denom r) := by
  have hd : ContDiff ℝ 1 (delta (R := ℝ) (r := r)) := by
    unfold delta
    simp only [Matrix.det_vandermonde]
    fun_prop
  exact hd.comp (coords_smooth.of_le (by norm_num))

theorem expand_vector (v : Coord r) : (∑ i, v i • (Pi.single i (1:ℝ) : Coord r)) = v := by
  ext j
  rw [Finset.sum_apply,sum_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h.symm]
  simp

theorem gradient_deriv {f : Coord r → ℝ} (hf : Differentiable ℝ f) (g : Coord r → ℝ)
    (θ : Coord r) :
    HasDerivAt (fun t : ℝ => f (θ + t • fun i => dir g i θ)) (dot f g θ) 0 := by
  let v := fun i => dir g i θ
  have ha := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add θ
  have hb := (hf _).hasFDerivAt.comp_hasDerivAt 0 ha
  simp only [zero_smul,add_zero,one_smul] at hb
  apply hb.congr_deriv
  rw [← expand_vector v,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,dir_apply hf,mul_comm]

variable (G : Family) (k : ℕ) (θ : Coord r)

def gradientLine (t : ℝ) := θ + t • (fun i => dir (mAngle G k) i θ)

@[simp] theorem gradientLine_zero : gradientLine G k θ 0 = θ := by simp [gradientLine]

theorem node_path (i : Fin r) :
    HasDerivAt (fun t => coords (gradientLine G k θ t) i)
      ((k+1:ℝ) * (point (θ i)^(k+1) - point (θ i)^(k+2))) 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (dir (mAngle G k) i θ)).const_add (θ i)
  have he := (point_deriv _).comp 0 hh
  simp only [zero_mul,add_zero,one_mul] at he
  apply he.congr_deriv
  rw [mAngle_dir]
  linear_combination (k+1:ℝ) * point (θ i)^k * point_square (θ i)

theorem gap_deriv :
    dot denom (mAngle G k) θ = denom θ * (k+1:ℝ) * pairDrift (coords θ) k := by
  apply (gradient_deriv (denom_smooth.differentiable one_ne_zero) (mAngle G k) θ).unique
  change HasDerivAt (fun t => denom (gradientLine G k θ t)) _ _
  nth_rw 2 [← gradientLine_zero G k θ]
  simp only [denom,delta,Matrix.det_vandermonde,pairDrift]
  refine derivative_product univ (a := k+1) (x := 0)
    (b := fun i => ∑ j ∈ Ioi i, interaction k (coords θ j) (coords θ i))
    (f := fun i t => ∏ j ∈ Ioi i,
      (coords (gradientLine G k θ t) j - coords (gradientLine G k θ t) i)) ?_
  intro i _
  refine derivative_product (Ioi i) (a := k+1) (x := 0)
    (b := fun j => interaction k (coords θ j) (coords θ i))
    (f := fun j t =>
      coords (gradientLine G k θ t) j - coords (gradientLine G k θ t) i) ?_
  intro j _
  apply ((node_path G k θ j).sub (node_path G k θ i)).congr_deriv
  rw [gradientLine_zero,mul_right_comm, mul_comm (_ - _) (interaction ..),interaction_mul]
  simp only [coords,Function.comp_apply]
  ring
end Polar
end
end HeatKernel.ClassicalGroups
