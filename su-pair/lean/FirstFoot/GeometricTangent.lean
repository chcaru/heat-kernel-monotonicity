/-
The negative-trace inner product on traceless skew-Hermitian
matrices. Compute its pairing with each real and imaginary
rotation and with the diagonal directions in turn coordinates.
-/
import FirstFoot.GeometricBlock
import FirstFoot.TorusDirections

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

def Tangent (X : Mat n) : Prop := star X = -X ∧ X.trace = 0

def pairing (X Y : Mat n) : ℝ := (-(X*Y).trace).re

theorem pairing_symm (X Y : Mat n) : pairing X Y = pairing Y X := by
  rw [pairing,pairing,trace_mul_comm]

theorem tangent_turn (b : Fin n) (v : Vec n) : Tangent (generator (chart b v)) :=
  ⟨skew _,traceless.mpr (chart_sum b v)⟩

theorem tangent_rotate {i j : Fin n} (hi : i ≠ j) (c : ℂ) : Tangent (rotation i j c) := by
  refine ⟨off_skew _ _ _,?_⟩
  simp [rotation,off,trace_single_eq_of_ne _ _ _ hi,trace_single_eq_of_ne _ _ _ hi.symm]

variable {X : Mat n}

theorem Tangent.entry (h : Tangent X) (i j : Fin n) : X j i = -conj (X i j) := by
  have ha : star X j i = (-X) j i := by rw [h.1]
  rw [Matrix.star_apply,Matrix.neg_apply,Complex.star_def] at ha
  exact (neg_eq_iff_eq_neg.mpr ha).symm

theorem Tangent.diag (h : Tangent X) (i : Fin n) : (X i i).re = 0 := by
  have hh := congrArg Complex.re (h.entry i i)
  rw [Complex.neg_re,Complex.conj_re] at hh
  linarith

theorem Tangent.sum (h : Tangent X) : ∑ i, (X i i).im = 0 := by
  have hh := congrArg Complex.im h.2
  simp only [trace,diag_apply,Complex.im_sum,Complex.zero_im] at hh
  exact hh

theorem Tangent.coordinate (h : Tangent X) (i j : Fin n) :
    pairing (rotation i j 1) X = 2*(X i j).re ∧
    pairing (rotation i j I) X = 2*(X i j).im := by
  simp only [pairing,rotation,off,add_mul,trace_add,trace_single_mul,smul_eq_mul,h.entry i j,
    map_one,Complex.conj_I,neg_neg,Complex.neg_re,Complex.add_re,one_mul,neg_mul,
    Complex.I_mul_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
  constructor <;> ring

theorem pairing_generator (X : Mat n) (v : Vec n) :
    pairing (generator v) X = 2*π * (∑ i, v i * (X i i).im) := by
  rw [pairing_symm,pairing,generator,trace,← sum_neg_distrib,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem pairing_unit (b i : Fin n) (X : Mat n) :
    pairing (generator (chart b (Torus.unit i))) X = 2*π*((X i i).im - (X b b).im) := by
  rw [pairing_generator]
  simp [chart,Torus.unit,Pi.single_apply,sub_mul,ite_mul,sum_sub_distrib]

theorem Tangent.ones (h : Tangent X) (b : Fin n) :
    pairing (generator (chart b 1)) X = 2*π*(0 - n * (X b b).im) := by
  rw [pairing_generator]
  simp [chart,sub_mul,ite_mul,sum_sub_distrib,h.sum]

end
end HeatKernel.FirstFoot.Geometric
