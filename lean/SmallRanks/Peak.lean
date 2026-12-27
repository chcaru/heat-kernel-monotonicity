/-
The same trace polynomial serves as initial data in both ranks.
Its powers distinguish the identity and admit exact finite mode
representations including at singular matrices.
-/
import SmallRanks.Detector
import MatrixHeat.Dense

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians

variable {n : ℕ} {u : Vec n}

def bump (g : SU n) := 2*(n:ℝ) - MatrixHeat.gap g

theorem bump_cont : Continuous (bump (n := n)) := continuous_const.sub gap_cont

theorem bump_value (g : SU n) : bump g = (n:ℝ) + g.val.trace.re := by
  unfold bump MatrixHeat.gap
  ring

theorem bump_one : bump (1:SU n) = 2*(n:ℝ) := by
  rw [bump_value]
  change (n:ℝ)+(1 : Mat n).trace.re = _
  simp [two_mul]

theorem bump_top (x : SU n) (h : bump (1:SU n) ≤ bump x) : x = 1 := by
  rw [bump_one,bump] at h
  exact gap_zero x (le_antisymm (by linarith) (gap_nonneg x))

theorem bump_diag (hu : ∑ i, u i = 0) : bump (diag u hu) = peak 0 u := by
  have hp : peak (0:Vec n) 0 = 2*n := by
    simp only [peak,phase_self,Complex.one_re,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [bump,gap_diag,spread,hp];ring

theorem bump_nonneg (x : SU n) : 0 ≤ bump x := by
  obtain ⟨u,hu,U,he⟩ := coordinates x.property
  have hh : bump x = bump (diag u hu) := by rw [bump,gap_class x (diag u hu) U he];rfl
  rw [hh,bump_diag]
  exact peak_nonneg _ _

theorem bump_mode (hn : 0 < n) (k : ℕ) :
    ∃ G, Test hn G ∧ ∀ x : SU n, G x.val = ((bump x^k:ℝ):ℂ) := by
  have hw : Waves (fun u : Vec n => ((peak 0 u ^ k:ℝ):ℂ)) := by
    simp only [Complex.ofReal_pow]
    exact (peak_waves _).pow k
  have hh (u : Vec n) (p : Equiv.Perm (Fin n)) : peak 0 (u ∘ p) = peak 0 u := by
    have hd := spread_perm u p
    unfold spread at hd
    exact sub_right_inj.mp hd
  obtain ⟨G,hg,he⟩ := hw.realize hn (fun u p => by rw [hh u p])
  refine ⟨G,hg,fun x => ?_⟩
  obtain ⟨u,hu,U,hh⟩ := coordinates x.property
  have hv : bump x = bump (diag u hu) := by rw [bump,gap_class x (diag u hu) U hh];rfl
  rw [hg.cyclic.class_eq U hh,he _ hu,hv,bump_diag]

end
end HeatKernel.FirstFoot.SmallRanks
