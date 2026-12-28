/-
Apply the directional estimate to the perpendicular foot in the original u coordinate.
-/
import ClassicalGroups.FourAngles

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

def b (m : ℕ) := lift (0:Fin (m+1)) 1
def atFoot (m : ℕ) := (1+1/(m:ℝ)) • b m

theorem atFoot_sum (m : ℕ) : ∑ i, atFoot m i = 0 := by
  simp [atFoot,b,← mul_sum,lift_sum]

theorem b_zero (m : ℕ) : b m 0 = 1/↑(m+1:ℕ)-1 := by
  simp [b,lift,Lattice.move,sub_eq_add_neg]

theorem b_more (i : Fin n) : b n i.succ = 1/↑(n+1:ℕ) := by
  simp [b,lift,Lattice.move]

theorem foot_zero (hn : 0 < n) : atFoot n 0 = -1 := by
  rw [atFoot,Pi.smul_apply,smul_eq_mul,b_zero]
  push_cast
  field_simp
  ring

theorem foot_more (hn : 0 < n) (i : Fin n) : atFoot n i.succ = 1/n := by
  rw [atFoot,Pi.smul_apply,smul_eq_mul,b_more]
  push_cast
  field_simp

theorem foot_pair (hn : 0 < n) : Pair (atFoot n) (b n) := by
  have h₁ : 1/↑(n+1:ℕ) ≤ (1:ℝ) := (div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.succ_pos n)
  have h₂ : 1/(n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
  have h₃ : (0:ℝ) < 1/↑(n+1:ℕ) := by positivity
  have h₄ : 0 < (1:ℝ)/n := by positivity
  refine ⟨atFoot_sum n,lift_sum _ _,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro i <;> cases i using Fin.cases <;>
    simp only [foot_zero hn,foot_more hn,b_zero,b_more,Pi.neg_apply,Pi.one_apply] <;> linarith

theorem foot_rise (hn : 0 < n) :
    rise (atFoot n) (b n) * ↑(n+1:ℕ) = -2*π*n*sin (2*π/n) := by
  simp only [rise,Fin.sum_univ_succ,foot_zero hn,b_zero,foot_more hn,b_more,
    mul_neg_one,sin_neg,sin_two_pi,neg_zero,zero_mul,zero_add,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
  field_simp

theorem foot_edge (n : ℕ) (ht : 0 < t) :
    traceLine t (atFoot n) (b n) = fun s => EdgeJets.K n (π^2/t) (s+1/n) := by
  funext s
  have hu : Coordinates (EdgeJets.pointAt n (s+1/n)).val (mix (atFoot n) (b n) s) := by
    refine ⟨balanced (atFoot_sum n) (lift_sum _ _) s,1,?_⟩
    change point (b n)*NormedSpace.exp ((s+1/n) • generator (b n))*1 =
      1*point (mix (atFoot n) (b n) s)
    rw [← generator_smul,exponential,mul_one,one_mul,← point_add,mix,atFoot]
    congr 1
    module
  rw [traceLine,density_spec (Nat.succ_pos n) ht _ hu,Complex.ofReal_re,EdgeJets.K,ShortTime.flip_flip]
end
end HeatKernel.FirstFoot.Spectral
