/-
Multiplication by a trace or its conjugate in the alternating numerator.
-/
import ClassicalGroups.SpectralTrace

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

def tone (e : ℤ) (u : Vec n) := ∑ i, Weyl.oscillation e (u i)
def bump (m : Fin n → ℤ) (e : ℤ) (i j : Fin n) := m j + if j = i then e else 0

theorem tone_cont (n : ℕ) (e : ℤ) : Continuous (tone (n := n) e) := by
  unfold tone Weyl.oscillation
  fun_prop

theorem bump_wave (m : Fin n → ℤ) (e : ℤ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (u : Vec n) :
    Weyl.wave (bump m e i ∘ σ) u =
      Weyl.oscillation e (u (σ.symm i))*Weyl.wave (m ∘ σ) u := by
  simp only [Weyl.wave,Function.comp_apply,bump,add_comm (m _),← osc_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    rw [if_neg (mt σ.apply_eq_iff_eq_symm_apply.mp hj)]
    simp [Weyl.oscillation,Weyl.freq]
  simp

theorem bump_sum (m : Fin n → ℤ) (e : ℤ) (u : Vec n) :
    ∑ i, alternant (bump m e i) u = tone e u*alternant m u := by
  simp only [alternant_sum,bump_wave]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum,← sum_mul,Equiv.sum_comp σ.symm (fun i => Weyl.oscillation e (u i)),tone]
  ring

theorem outer_row (hn : 0 < n) (e : ℤ) (i : Fin n)
    (bad : ∀ j, j ≠ i → ¬ Function.Injective (bump (base n) e j))
    (hu : ∑ j, u j = 0) : character u (bump (base n) e i) = tone e u*character u (base n) := by
  refine extend hn (tone_cont n e) ?_ hu
  intro x _
  rw [← bump_sum,sum_eq_single i]
  · intro j _ hj
    have h := bad j hj
    unfold Function.Injective at h
    push Not at h
    obtain ⟨a,b,he,ha⟩ := h
    unfold alternant
    apply Matrix.det_zero_of_row_eq ha
    funext k
    simp [he]
  simp


theorem minus (hn : 2 ≤ n) (hu : ∑ i, u i = 0) :
    character u (band n 1) = tone (-1) u*character u (base n) := by
  let i : Fin n := ⟨0,by omega⟩
  have h : band n 1 = bump (base n) (-1) i := by
    funext j
    simp [band,bump,base,i,Fin.ext_iff,sub_eq_add_neg]
    split <;> simp
  rw [h]
  refine outer_row (by omega) _ _ ?_ hu
  intro j hj hi
  have hp : 0 < j.val := by
    have : j.val ≠ 0 := fun e => hj (Fin.ext e)
    omega
  let k : Fin n := ⟨j.val-1,by omega⟩
  have hne : k ≠ j := by simp only [Ne,Fin.ext_iff,k];omega
  apply hne
  apply hi
  simp [bump,base,hne,k,Nat.cast_sub (show 1 ≤ j.val from hp),sub_eq_add_neg]

theorem plus (hn : 2 ≤ n) (hu : ∑ i, u i = 0) :
    character u (band n (n-1)) = tone 1 u*character u (base n) := by
  let i : Fin n := ⟨n-1,by omega⟩
  have h : band n (n-1) = fun j => bump (base n) 1 i j + (-1) := by
    funext j
    simp only [band,bump,base,i,Fin.ext_iff]
    split_ifs <;> omega
  rw [h,same (by omega) hu]
  refine outer_row (by omega) _ _ ?_ hu
  intro j hj hi
  have hp : j.val ≠ n-1 := fun e => hj (Fin.ext e)
  let k : Fin n := ⟨j.val+1,by omega⟩
  have hne : k ≠ j := by simp only [Ne,Fin.ext_iff,k];omega
  apply hne
  apply hi
  simp [bump,base,hne,k]
end
end HeatKernel.FirstFoot.Spectral
