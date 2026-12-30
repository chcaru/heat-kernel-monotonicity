/-
Exact normalization of both components of a tied rank-three first level.
-/
import PolarHeat.TieBalance
import PolarHeat.NormalizedMoments

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}

def vecMult (m : ℝ) := (6*m+5)*(5*m+3)/(4*(m+1))
def spinMult (m : ℝ) := 3*(4*m+3)*(5*m+3)/(m+1)

lemma exact_balance (h : Setting r m s a b c R L) (p : Moments L R e G T (T 1))
    {A B C : ℝ} (hv : e = vectorPrice 2 m s / r) (hp : e = halfPrice 2 m s / r)
    (hs : s = 1+2*m)
    (hg : G = A • vector a b c + B • product a b c + C • (1 : V → ℝ)) :
    A = vecMult m ∧ B = spinMult m ∧ C = A := by
  obtain ⟨hV,hP,hU⟩ := norms h p hs
  obtain ⟨h₁,h₂⟩ := odd_means h p
  have h₀ := p.mean
  have ht := p.start _ (start_vector h hv hs)
  have hk := p.start _ (start_spin h hp)
  have hh : vector a b c 0 = 3 := by norm_num [vector,sig,Z,angle]
  have hh' : product a b c 0 = 1 := by simp [product,spin,angle]
  rw [add_mul,one_mul,map_add,h₀,add_zero,Pi.add_apply,hh,Pi.one_apply] at ht
  simp only [hg,mul_add,mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul,hV,h₁,h₂,
    mul_comm (product a b c) (vector a b c),hh'] at ht hk h₀
  have hb : B*T (product a b c * product a b c) = T 1 := by linarith only [hk]
  have ha : A*(T (vector a b c * vector a b c)-T 1) = 4*T 1 := by linarith only [ht,h₀]
  have hm := h.middle
  have he := p.pos.ne'
  refine ⟨?_,?_,?_⟩
  · rw [vecMult,eq_div_iff (by positivity)]
    apply mul_right_cancel₀ he
    linear_combination (6*m+5)*(5*m+3)/4*ha - A/4*hU
  · rw [spinMult,eq_div_iff (by positivity)]
    apply mul_right_cancel₀ he
    linear_combination 3*(4*m+3)*(5*m+3)*hb - B*hP
  apply mul_right_cancel₀ he
  linarith only [h₀]

end
end PolarHeat.ClassicalType.Band
