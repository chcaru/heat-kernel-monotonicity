/-
The normalized Euclidean Gaussian obeys the weighted heat equation at every regular point.
-/
import PolarHeat.ConeLaplacian

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}


def bell (u c : ℝ) (y : V) := c * exp (-‖y‖^2/(4*u))

def linear (d : V) (y : V) := ⟪y,d⟫

lemma smooth_bell (u c : ℝ) : ContDiff ℝ ∞ (bell u c : V → ℝ) := by
  exact contDiff_const.mul (((contDiff_id.norm_sq ℝ).neg.div_const (4*u)).exp)

lemma smooth_linear (d : V) : ContDiff ℝ ∞ (linear d) := by
  exact contDiff_id.inner ℝ contDiff_const

lemma linear_D (d v y : V) : D v (linear d) y = ⟪v,d⟫ := by
  refine (at_zero (smooth_linear d) y v).unique ?_
  simp only [linear,inner_add_left,real_inner_smul_left]
  simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const ⟪v,d⟫).const_add ⟪y,d⟫

lemma linear_DD (d v y : V) : D v (D v (linear d)) y = 0 := by
  simp only [show D v (linear d) = fun _ => ⟪v,d⟫ from funext (linear_D d v)]
  simp [D]

lemma bell_D (u c : ℝ) (v y : V) :
    D v (bell u c) y = (-bell u c y / (2*u)) * ⟪v,y⟫ := by
  refine (at_zero (smooth_bell u c) y v).unique ?_
  have he : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hd := ((he.norm_sq.neg.div_const (4*u)).exp).const_mul c
  refine hd.congr_deriv ?_
  simp only [Pi.neg_apply,zero_smul,add_zero,bell,real_inner_comm v y]
  ring

lemma bell_DD (u c : ℝ) (v y : V) :
    D v (D v (bell u c)) y =
      bell u c y * ((⟪v,y⟫)^2/(4*u^2) - ‖v‖^2/(2*u)) := by
  refine (at_zero (smoothD (smooth_bell u c) v) y v).unique ?_
  have hh := ((at_zero (smooth_bell u c) y v).neg.div_const (2*u)).mul
    (at_zero (smooth_linear v) y v)
  simp only [bell_D,linear_D,linear,real_inner_comm v y,zero_smul,add_zero,
    real_inner_self_eq_norm_sq] at hh
  simp only [bell_D,real_inner_comm _ v]
  refine hh.congr_deriv ?_
  simp only [Pi.neg_apply,zero_smul,add_zero,real_inner_comm _ v]
  ring


variable [FiniteDimensional ℝ V]

lemma linear_op (hn : ∀ i, ⟪(S i).a,d⟫ = 0) (y : V) : coneOp S (linear d) y = 0 := by
  simp [coneOp,linear_DD,linear_D,hn]

lemma bell_op (hy : FreePoint S y) (u c : ℝ) :
    coneOp S (bell u c) y = bell u c y * (‖y‖^2/(4*u^2)-exponent S/(2*u)) := by
  let b := stdOrthonormalBasis ℝ V
  have hd : ∑ i, ⟪b i,y⟫^2 = ‖y‖^2 := by
    simpa only [real_inner_comm _ y,sq,real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner y y
  have hl (i) : (S i).m / ⟪(S i).a,y⟫ * D (S i).a (bell u c) y =
      -(S i).m * (bell u c y/(2*u)) := by
    rw [bell_D,mul_left_comm,div_mul_cancel₀ _ (hy i)]
    ring
  unfold coneOp
  simp only [hl,bell_DD,(stdOrthonormalBasis ℝ V).orthonormal.1,← mul_sum,sum_sub_distrib,← sum_div,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,sum_neg_distrib,exponent]
  rw [hd]
  ring
end
end PolarHeat.Face
