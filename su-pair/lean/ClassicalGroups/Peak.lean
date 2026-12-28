/-
At every degree from five on, a global temporal maximum has a zero Hessian and a genuine local switch of spatial type.
-/
import ClassicalGroups.Attainment
import ClassicalGroups.ScalarType
import MatrixHeat.Joint
import MatrixHeat.Strict

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem nonidentity (hn : 2 ≤ n) (b : Fin n) : 1 ≠ scalar b 1 := by
  intro he
  have h := congrArg (fun g : SU n => g.val b b) he
  have h' : Turns.phase ((1:ℝ)/n) = Turns.phase 0 := by
    change (1:Mat n) b b = (scalar b 1).val b b at h
    rw [scalar_eq] at h
    simpa [root,Turns.phase] using h.symm
  obtain ⟨k,hk⟩ := same_phase.mp h'
  have hc : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < (k:ℝ) := by linarith [show (0:ℝ) < 1/n by positivity]
  have hq : (k:ℝ) < 1 := by linarith [show (1:ℝ)/n < 1 by rw [div_lt_iff₀ (by positivity)]; linarith]
  have : 0 < k := by exact_mod_cast hp
  have : k < 1 := by exact_mod_cast hq
  omega

theorem start_zero (hn : 2 ≤ n) (b : Fin n) :
    Tendsto (fun r => density r (scalar b 1)) (𝓝[>] 0) (𝓝 0) := by
  have h := (MatrixHeat.off_diagonal (Fin.pos b) 0 1 _ (nonidentity hn b)).comp
    (tendsto_id.prodMk tendsto_const_nhds)
  simpa [Function.comp_def,MatrixHeat.heat] using h

theorem transition (hn : 5 ≤ n) (b : Fin n) :
    ∃ τ : ℝ, 0 < τ ∧
      IsMaxOn (fun r => MatrixHeat.heat r 1 (scalar b 1)) (Set.Ioi 0) τ ∧
      deriv (fun r => MatrixHeat.heat r 1 (scalar b 1)) τ = 0 ∧
      (∀ X Y : Mat n, Geometric.Tangent X → Geometric.Tangent Y →
        second (space (Fin.pos b) τ (scalar b 1)) 0 X Y = 0) ∧
      (∀ᶠ t in 𝓝[<] τ, 0 < deriv (fun r => MatrixHeat.heat r 1 (scalar b 1)) t ∧
        MatrixHeat.heat t 1 (scalar b 1) < MatrixHeat.heat τ 1 (scalar b 1) ∧
        ∀ᶠ y in 𝓝[≠] (scalar b 1), MatrixHeat.heat t 1 (scalar b 1) < MatrixHeat.heat t 1 y) ∧
      (∀ᶠ t in 𝓝[>] τ, deriv (fun r => MatrixHeat.heat r 1 (scalar b 1)) t < 0 ∧
        MatrixHeat.heat t 1 (scalar b 1) < MatrixHeat.heat τ 1 (scalar b 1) ∧
        ∀ᶠ y in 𝓝[≠] (scalar b 1), MatrixHeat.heat t 1 y < MatrixHeat.heat t 1 (scalar b 1)) := by
  have hn' : 2 ≤ n := by omega
  have hf := time_analytic hn' b
  have hd := late hn b
  obtain ⟨τ,ht,hm⟩ := interior_peak hf.continuousOn
    (fun _ ht => MatrixHeat.density_pos (Fin.pos b) ht _) (start_zero hn' b) hd
  obtain ⟨hz,hl,hr⟩ := peak_sides hf hd ht hm
  simp only [MatrixHeat.heat,inv_one,one_mul]
  refine ⟨τ,ht,hm,hz,?_,?_,?_⟩
  · intro X Y hx hy
    rw [central_form hn' b 1 ht hx hy,hz,zero_div,zero_mul]
  · filter_upwards [hl,Ioo_mem_nhdsLT (show 0 < τ from ht)] with t h hp
    exact ⟨h.1,h.2,strict_min hn' b 1 hp.1 h.1⟩
  · filter_upwards [hr,self_mem_nhdsWithin] with t h hp
    exact ⟨h.1,h.2,strict_max hn' b 1 (lt_trans ht hp) h.1⟩
end
end HeatKernel.FirstFoot.Transitions
