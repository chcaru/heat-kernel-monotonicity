/-
Averaging the approximant over the permutations of the phases gives
uniform approximation of continuous class functions by finite modes.
-/
import MatrixHeat.Approximation

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {u : Vec n} {t : ℝ}

def Invariant (f : SU n → ℂ) : Prop :=
  ∀ g h : SU n, ∀ U : unitary (Mat n), g.val * (U:Mat n) = (U:Mat n) * h.val → f g = f h

variable {f : SU n → ℂ}

theorem Invariant.perm (h : Invariant f) (hu : ∑ i, u i = 0)
    (p : Equiv.Perm (Fin n)) :
    f (diag (u ∘ p) ((Equiv.sum_comp p u).trans hu)) = f (diag u hu) :=
  h _ _ ⟨_,perm_unitary p⟩ (point_perm u p)

theorem norm_average (n : ℕ) (P : Equiv.Perm (Fin n) → ℂ) (c : ℂ) {ε : ℝ}
    (h : ∀ p, ‖P p - c‖ ≤ ε) :
    ‖(n.factorial:ℂ)⁻¹ * (∑ p, P p) - c‖ ≤ ε := by
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he : (n.factorial:ℂ)⁻¹ * (∑ p, (P p - c)) = (n.factorial:ℂ)⁻¹ * (∑ p, P p) - c := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hf]
  rw [← he,norm_mul,norm_inv,Complex.norm_natCast]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  rw [inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun p _ => h p))

theorem dense (hn : 0 < n) (hf : Continuous f) (hi : Invariant f) {ε : ℝ} (hε : 0 < ε) :
    ∃ G, Test hn G ∧ ∀ g : SU n, ‖G g.val - f g‖ ≤ ε := by
  obtain ⟨P,hp,he⟩ := approximate hn hf hε
  obtain ⟨G,hg,hh⟩ := hp.symmetrize hn
  refine ⟨_,hg.scale (n.factorial:ℂ)⁻¹,fun g => ?_⟩
  obtain ⟨v,hv,U,hu⟩ := coordinates g.property
  simp only [hg.cyclic.class_eq U hu,hh v hv,hi g (diag v hv) U hu,sym]
  refine norm_average n (fun p => P (v ∘ p.symm)) _ ?_
  intro p
  rw [← hi.perm hv p.symm]
  exact (he _ _).le

end
end HeatKernel.FirstFoot.MatrixHeat
