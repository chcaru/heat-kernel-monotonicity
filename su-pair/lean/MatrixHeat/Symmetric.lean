/-
Multiplying by the Weyl denominator and alternating reduces every
symmetrized trigonometric polynomial to finitely many modes.
Continuity recovers the restriction even at repeated phases.
-/
import MatrixHeat.Finite
import MatrixHeat.Waves

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {u : Vec n} {t : ℝ}

def anti (P : Vec n → ℂ) (u : Vec n) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p:ℤ):ℂ) * P (u ∘ p.symm)

def sym (P : Vec n → ℂ) (u : Vec n) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), P (u ∘ p.symm)

variable {P : Vec n → ℂ}

theorem sym_cont (hp : Continuous P) : Continuous (sym P) :=
  continuous_finsetSum _ fun p _ => hp.comp (by fun_prop)

theorem Waves.alternate (hn : 0 < n) (h : Waves P) :
    ∃ G, Test hn G ∧ ∀ u, ∑ i, u i = 0 → G (point u) * delta u = anti P u := by
  induction h with
  | zero => exact ⟨_,.zero,fun u _ => by simp [anti]⟩
  | mode m =>
    refine ⟨_,.mode m,fun u hu => ?_⟩
    rw [chi_clear hn m hu,alternant_sum,anti]
    simp only [wave_reindex]
  | add _ _ hg hh =>
    obtain ⟨G,hG,he⟩ := hg
    obtain ⟨H,hH,hf⟩ := hh
    refine ⟨_,hG.add hH,fun u hu => ?_⟩
    simp only [add_mul,he u hu,hf u hu,anti,mul_add,sum_add_distrib]
  | scale c _ hg =>
    obtain ⟨G,hG,he⟩ := hg
    refine ⟨_,hG.scale c,fun u hu => ?_⟩
    simp only [mul_assoc,he u hu,anti,mul_sum,mul_left_comm _ c]

theorem sign_square (p : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign p:ℤ):ℂ) * ((Equiv.Perm.sign p:ℤ):ℂ) = 1 := by
  rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
  simp

theorem Waves.symmetrize (hn : 0 < n) (h : Waves P) :
    ∃ G, Test hn G ∧ ∀ u, ∑ i, u i = 0 → G (point u) = sym P u := by
  obtain ⟨G,hG,he⟩ := (h.mul den_waves).alternate hn
  refine ⟨G,hG,fun u hu => diagonal_extension hn
    (hG.smooth.continuous.comp point_cont) (sym_cont h.cont) ?_ hu⟩
  intro v hv
  rw [Function.comp_apply,he v hv,anti,sym,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [delta_perm,Equiv.Perm.sign_symm,mul_left_comm,← mul_assoc _ _ (delta v),sign_square,one_mul]

theorem Waves.realize (hn : 0 < n) (h : Waves P)
    (he : ∀ u, ∀ p : Equiv.Perm (Fin n), P (u ∘ p) = P u) :
    ∃ G, Test hn G ∧ ∀ u, ∑ i, u i = 0 → G (point u) = P u := by
  obtain ⟨G,hG,hg⟩ := h.symmetrize hn
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  refine ⟨_,hG.scale (n.factorial:ℂ)⁻¹,fun u hu => ?_⟩
  simp only [hg u hu,sym,he,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,inv_mul_cancel_left₀ hf]

end
end HeatKernel.FirstFoot.MatrixHeat
