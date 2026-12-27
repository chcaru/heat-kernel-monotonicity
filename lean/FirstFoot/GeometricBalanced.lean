/-
The trace-free projections of the n coordinate axes resolve the
diagonal part of the identity. This supplies the diagonal half of
an explicit Parseval frame.
-/
import FirstFoot.GeometricDiagonalFrame

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def balanced (i : Fin n) : Vec n :=
  (1/(2*π):ℝ) • (Torus.unit i - (1/(n:ℝ)) • (1:Vec n))

theorem balanced_sum (i : Fin n) : ∑ j, balanced i j = 0 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by have := i.isLt; omega : n ≠ 0)
  simp [balanced,← mul_sum,sum_sub_distrib,Torus.unit,Pi.single_apply,hn]

theorem tangent_balanced (i : Fin n) : Tangent (generator (balanced i)) :=
  ⟨skew _,traceless.mpr (balanced_sum i)⟩

variable {X : Mat n}

theorem Tangent.pair_balanced (h : Tangent X) (i : Fin n) :
    pairing X (generator (balanced i)) = (X i i).im := by
  rw [pairing_symm,pairing_generator]
  simp only [balanced,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Pi.one_apply,mul_one,mul_assoc,
    ← mul_sum]
  simp only [sub_mul,sum_sub_distrib,← mul_sum,h.sum,mul_zero,sub_zero]
  simp [Torus.unit,Pi.single_apply,ite_mul,← mul_assoc,pi_ne_zero]

theorem Tangent.linear_balanced (h : Tangent X) (b : Fin n) :
    (∑ i, (X i i).im • balanced i) =
      (1/(4*π^2):ℝ) • ((∑ i, pairing (axis b (Torus.unit i)) X • Torus.unit i) -
      (1/(n:ℝ)) • (pairing (axis b 1) X • (1:Vec n))) := by
  rw [h.axis_arg b]
  funext j
  simp only [balanced,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,
    smul_eq_mul,mul_one,mul_sub,sum_sub_distrib,← Finset.sum_mul,h.sum,zero_mul,sub_zero]
  simp [Torus.unit,Pi.single_apply,mul_ite,div_eq_mul_inv]

theorem Tangent.sum_balanced (h : Tangent X) (b : Fin n) :
    (∑ i, pairing X (generator (balanced i)) • generator (balanced i)) =
      Matrix.diagonal (fun i => X i i) := by
  have hh := congrArg (axis b) (h.linear_balanced b)
  simp only [map_smul,map_sum,map_sub] at hh
  have he (i : Fin n) : axis b (balanced i) = generator (balanced i) := by
    rw [axis_eq,chart_fixed b (balanced_sum i)]
  simp only [h.pair_balanced]
  simp only [he] at hh
  exact hh.trans (h.project_eq b)

end
end HeatKernel.FirstFoot.Geometric
