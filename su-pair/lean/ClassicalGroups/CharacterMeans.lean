/-
The zero-eigenvalue alternants are constant, and all other modes
have mean zero for the angular probability.
-/
import ClassicalGroups.MatrixEquation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

open MeasureTheory

variable {r : ℕ}

theorem ground_only {K : Fin r → ℕ} (hs : StrictMono K)
    (h : G.eigen K = 0) : K = Fin.val := by
  have hp (i : Fin r) : G.rate i.val ≤ G.rate (K i) := by
    apply G.rate_mono.monotone
    let z : Fin r := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hz := increasing_gap hs z i (Nat.zero_le _)
    have : z.val = 0 := rfl
    omega
  have he := sub_eq_zero.mp h
  funext i
  exact G.rate_mono.injective ((sum_eq_sum_iff_of_le (fun j _ => hp j)).mp he.symm i (mem_univ _)).symm

theorem trivial_character {K : Fin r → ℕ} (h : G.eigen K = 0) :
    ∃ c, G.character K = fun _ => c := by
  by_cases hk : Function.Injective K
  · let σ := Tuple.sort K
    have he : G.eigen (K ∘ σ) = G.eigen K := by
      simp only [eigen,energy,Function.comp_apply,Equiv.sum_comp σ (fun i => G.rate (K i))]
    have hf := G.ground_only (sort_strict hk) (he.trans h)
    have hg : K = Fin.val ∘ σ.symm := by
      funext i
      simpa [σ] using congrFun hf (σ.symm i)
    rw [hg]
    refine ⟨((Equiv.Perm.sign σ.symm : ℤ):ℝ) * G.baseCoeff r,funext fun x => ?_⟩
    rw [← G.character_base x]
    exact Matrix.det_permute σ.symm (Matrix.of fun i : Fin r => G.rowMode i.val x)
  have he : ∃ i j, K i = K j ∧ i ≠ j := by simpa [Function.Injective] using hk
  obtain ⟨i,j,hij,hn⟩ := he
  exact ⟨0,funext fun x => Matrix.det_zero_of_row_eq hn
    (show (Matrix.of fun i => G.rowMode (K i) x) i = _ from congrArg (fun u => G.rowMode u x) hij)⟩

theorem character_mean {K : Fin r → ℕ} (h : G.eigen K ≠ 0) :
    G.weyl (G.character K) = 0 := by
  have e : Ends (fun _ : Coord r => (1:ℝ)) := by unfold Ends dir slice; simp
  have he := green G.jacobian_smooth (G.test_smooth K) contDiff_const (G.test_ends K) e
  simp only [one_mul,(G.testMode_flux K).laplacian] at he
  have hl : ∀ x : Coord r, lap G.jacobian (fun _ => 1) x = 0 := by
    intro x
    unfold lap slice
    simp
  simp only [hl,mul_zero,integral_zero,integral_const_mul] at he
  rw [weyl_integral]
  have hz := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr h)
  change ((∫ u, G.jacobian (unbox u) * G.testMode K (unbox u) ∂cubeMeasure r) / π^r / G.mass r) = 0
  rw [hz,zero_div,zero_div]
end Family
end
end HeatKernel.ClassicalGroups
