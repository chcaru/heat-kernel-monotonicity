/-
Column angles for unitary motions. The cosine of a column angle is
a stochastic mixture of cosines of eigenangles. The weights are the
squared moduli of the changes of basis.
-/
import ClassicalGroups.Rotations
import ClassicalGroups.ConvexAngles

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def distanceAngle (P Q : Motion E) (x : E) := arccos (⟪P x,Q x⟫_ℂ).re

def costs (b : OrthonormalBasis ι ℂ E) (P Q : Motion E) (i : ι) := distanceAngle P Q (b i)

def price (b : OrthonormalBasis ι ℂ E) (P Q : Motion E) := ∑ i, costs b P Q i ^ 2

theorem angle_nonneg (P Q : Motion E) (x : E) : 0 ≤ distanceAngle P Q x := arccos_nonneg _

theorem angle_triangle (P Q R : Motion E) {x : E} (hx : ‖x‖ = 1) :
    distanceAngle P R x ≤ distanceAngle P Q x + distanceAngle Q R x := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  have he (U V : Motion E) : InnerProductGeometry.angle (U x) (V x) = distanceAngle U V x := by
    rw [InnerProductGeometry.angle,U.norm_map,V.norm_map,hx,one_mul,div_one,real_inner_eq_re_inner ℂ]
    rfl
  simp only [← he]
  exact InnerProductGeometry.angle_le_angle_add_angle ..

theorem angle_comm (P Q : Motion E) (x : E) :
    distanceAngle P Q x = distanceAngle Q P x := by
  rw [distanceAngle,distanceAngle,← inner_conj_symm (P x) (Q x),Complex.conj_re]

def Resolves (b : OrthonormalBasis ι ℂ E) (P Q : Motion E) (a : ι → ℝ) :=
  (∀ i, |a i| ≤ π) ∧ ∀ i, Q (b i) = cis (a i) • P (b i)

def overlap (a : OrthonormalBasis ι ℂ E) (b : OrthonormalBasis κ ℂ E)
    (i : ι) (j : κ) := ‖⟪a i,b j⟫_ℂ‖^2

variable {b : OrthonormalBasis ι ℂ E} {P Q : Motion E} {a : ι → ℝ}

theorem overlap_nonneg (v : OrthonormalBasis κ ℂ E) (i : κ) (j : ι) :
    0 ≤ overlap v b i j := sq_nonneg _

theorem overlap_sum (v : OrthonormalBasis κ ℂ E) (i : κ) :
    ∑ j, overlap v b i j = 1 := by
  rw [show ∑ j, overlap v b i j = _ from b.sum_sq_norm_inner_left (v i),
    v.orthonormal.norm_eq_one, one_pow]

theorem sum_overlap (v : OrthonormalBasis κ ℂ E) (j : ι) :
    ∑ i, overlap v b i j = 1 := by
  rw [show ∑ i, overlap v b i j = _ from v.sum_sq_norm_inner_right (b j),
    b.orthonormal.norm_eq_one, one_pow]

theorem Resolves.cost_eq (h : Resolves b P Q a) (i : ι) :
    costs b P Q i = |a i| := by
  rw [costs,distanceAngle,h.2,inner_smul_right,P.inner_map_map,
    inner_of_unit (b.orthonormal.norm_eq_one i),mul_one,cis_re,← cos_abs]
  exact arccos_cos (abs_nonneg _) (h.1 i)

theorem Resolves.price_eq (h : Resolves b P Q a) : price b P Q = ∑ i, a i^2 := by
  simp only [price,h.cost_eq,sq_abs]

theorem Resolves.inner_eq (h : Resolves b P Q a) (x : E) :
    ⟪P x,Q x⟫_ℂ = ∑ i, (‖⟪x,b i⟫_ℂ‖:ℂ)^2 * cis (a i) := by
  have he : Q x = ∑ i, ⟪b i,x⟫_ℂ • (cis (a i) • P (b i)) := by
    conv_lhs => arg 2; rw [← b.sum_repr x]
    simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,h.2]
  rw [he,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right,inner_smul_right,P.inner_map_map,← Complex.mul_conj',inner_conj_symm]
  ring

theorem Resolves.mixture (h : Resolves b P Q a) (v : OrthonormalBasis κ ℂ E) (i : κ) :
    (⟪P (v i),Q (v i)⟫_ℂ).re = ∑ j, overlap v b i j * cos (a j) := by
  rw [h.inner_eq,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,cis_re]
  rfl
end Polar
end
end HeatKernel.ClassicalGroups
