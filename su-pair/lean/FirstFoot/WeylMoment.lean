/-
All character moments of the group density against the Weyl weight.
The product on the torus is evaluated even where both ordinary
determinants vanish.
-/
import FirstFoot.WeylRead

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory Turns

def groupPoint (b : Fin n) (x : Vec n) : SU n :=
  ⟨point (chart b x),point_special (chart_sum b x)⟩

def paired (b : Fin n) (t : ℝ) (p : Fin n → ℤ) (x : Vec n) : ℂ :=
  (density t (groupPoint b x):ℂ) * conj (character (chart b x) p) *
    (‖delta (chart b x)‖^2:ℝ)

def moment (b : Fin n) (p : Fin n → ℤ) (t : ℝ) :=
  (∫ x, paired b t p x ∂cube n) / (n.factorial:ℂ)

theorem density_chart (b : Fin n) (ht : 0 < t) (x : Vec n) :
    (density t (groupPoint b x):ℂ) = kernel t (chart b x) :=
  (density_spec (by have := b.isLt; omega) ht _ ⟨chart_sum b x,1,by simp [groupPoint]⟩).symm

theorem pair_clear (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) (x : Vec n) :
    paired b t p x = kernel t (chart b x) * delta (chart b x) *
      conj (alternant p (chart b x)) := by
  rw [paired,density_chart b ht,← character_clear (chart_sum b x),
    map_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem pair_signed (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) (x : Vec n) :
    paired b t p x = ∑ s, signedTest b t p s x := by
  rw [pair_clear b ht,alternant_sum,map_sum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul,map_intCast,signedTest,scalarTest]
  ring

theorem pair_int (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) :
    Integrable (paired b t p) (cube n) := by
  rw [funext (pair_signed b ht p)]
  exact integrable_finsetSum _ (fun s _ => signedTest_int b ht p s)

theorem moment_eq (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) :
    moment b p t = weight t p := by
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [moment,funext (pair_signed b ht p),
    integral_finsetSum _ (fun s _ => signedTest_int b ht p s)]
  simp only [signedTest_integral b ht,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel_left₀ _ hf]

end
end HeatKernel.FirstFoot.Weyl
