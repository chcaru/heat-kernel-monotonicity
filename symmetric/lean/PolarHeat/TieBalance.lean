/-
The projection identities contradict exact cancellation at a tied first level.
-/
import PolarHeat.TieNorms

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

variable (h : Setting r m s a b c R L) (p : Moments L R e G T M)
include h p


omit p in
lemma start_vector (he : e = vectorPrice 2 m s / r) (hs : s = 1+2*m) :
    Test L R e (vector a b c + 1) := by
  have hf := (h.vector_jet 0).smooth
  refine ⟨fun x z hz => by simp only [Pi.add_apply,Pi.one_apply,h.pv x z hz],hf.add contDiff_const,?_⟩
  intro x hx
  have hd : fderiv ℝ (vector a b c + 1) = fderiv ℝ (vector a b c) :=
    funext fun x => fderiv_add_const _
  have ha : radialOp R (vector a b c + 1) x = radialOp R (vector a b c) x := by
    simp only [radialOp,second,hd]
  rw [ha,h.vector_op hx,he,vectorPrice,rate,hs,Pi.add_apply,Pi.one_apply]
  push_cast
  ring

omit p in
lemma start_spin (he : e = halfPrice 2 m s / r) :
    Test L R e (product a b c) := by
  refine ⟨h.pp,(h.product_jet 0).smooth,fun x hx => ?_⟩
  rw [h.product_op hx,he,halfPrice,rate]
  push_cast
  ring

lemma balance {A B C : ℝ} (hv : e = vectorPrice 2 m s / r) (hp : e = halfPrice 2 m s / r)
    (hg : G = A • vector a b c + B • product a b c + C • (1 : V → ℝ)) : B ≠ 8*A := by
  have hs : s = 1+2*m := by
    have he := (div_left_inj' h.pos.ne').mp (hv.symm.trans hp)
    unfold vectorPrice halfPrice at he
    norm_num at he
    linarith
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
  have hb : B*T (product a b c * product a b c) = M := by linarith only [hk]
  have ha : A*(T (vector a b c * vector a b c)-T 1) = 4*M := by linarith only [ht,h₀]
  intro hcancel
  rw [hcancel] at hb
  have hne : (5*m+3)*M = 0 := by
    linear_combination
      -(6*m+5)*(5*m+3)/2 * ha + A*hU/2 +
      3*(4*m+3)*(5*m+3) * hb - 8*A*hP
  exact (by have := h.middle;have := p.pos;positivity : 0 < (5*m+3)*M).ne' hne
end
end PolarHeat.ClassicalType.Band
