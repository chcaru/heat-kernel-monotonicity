/-
Joint continuity of the lift and its two limits adjacent to the upper endpoint.
-/
import FirstFoot.RayEnds

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {U : ℤ → ℝ} {x t : ℝ}

theorem atom_joint (ht : t ∈ Heights) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => atom p.2 p.1) (x,t) := by
  have hs := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  unfold atom
  fun_prop (disch := exact hs)

theorem phase_cont (h : Tails U) (x : ℝ) (ht : t ∈ Heights) :
    ContinuousAt (fun p : ℝ × ℝ => phase U p.1 p.2) (x,t) := by
  have hi : ∀ i, ContinuousAt (fun p : ℝ × ℝ => angleTerm U p.1 p.2 i) (x,t) := by
    intro i
    have hs := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    unfold angleTerm atom
    split <;> fun_prop (disch := exact hs)
  refine tendsto_tsum_of_dominated_convergence
    ((h x).mul_left (π * exp 1)) (fun i => (hi i).tendsto) ?_
  have hu : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,t), p.2 ∈ Heights :=
    continuousAt_snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,t), p.1 ∈ Set.Ioo (x-1) (x+1) :=
    continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds
      (show x ∈ Set.Ioo (x-1) (x+1) from ⟨by linarith,by linarith⟩))
  filter_upwards [hu,hv] with p hp hx
  intro i
  refine (term_bound U hp p.1 i).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  unfold odds
  split <;> rw [← exp_add,exp_le_exp] <;> linarith only [hx.1,hx.2]

theorem lift_cont (h : Tails U) (d x : ℝ) (ht : t ∈ Heights) :
    ContinuousAt (fun p : ℝ × ℝ => lift U d p.1 p.2) (x,t) := by
  refine ContinuousAt.add ?_ (phase_cont h x ht)
  have hs := (sin_pos_of_pos_of_lt_pi (supplement ht).1 (supplement ht).2).ne'
  unfold atom
  fun_prop (disch := exact hs)

def landing (U : ℤ → ℝ) (x : ℝ) := if x < U 1 then (0:ℝ) else π

structure Beside (U : ℤ → ℝ) (x : ℝ) : Prop where
  strict : StrictMono U
  left : U 0 < x
  right : x < U 2
  regular : x ≠ U 1

namespace Beside

variable (a : Beside U x)
include a

theorem at_one :
    Tendsto (fun t => atom t (x-U 1)) (𝓝[<] π) (𝓝 (landing U x)) := by
  unfold landing
  split
  next hl => exact atom_top (sub_neg.mpr hl)
  next hr =>
    have he : U 1 < x := lt_of_le_of_ne (le_of_not_gt hr) a.regular.symm
    have hi : Tendsto (fun t : ℝ => t) (𝓝[<] π) (𝓝 π) := nhdsWithin_le_nhds
    have hh := hi.sub (atom_top (sub_neg.mpr he))
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [inside_top] with t ht
    have hh := Atom.refl ht (x-U 1)
    rw [neg_sub] at hh
    linarith only [hh]

theorem limit (i : ℤ) :
    Tendsto (fun t => angleTerm U x t i) (𝓝[<] π)
      (𝓝 (if i = 1 then landing U x else 0)) := by
  by_cases hi : i = 1
  · subst i
    simpa [angleTerm] using a.at_one
  rw [if_neg hi]
  rcases le_or_gt i 0 with hj|hj
  · have he := (a.strict.monotone hj).trans_lt a.left
    have hl := (atom_top (sub_neg.mpr he)).neg
    rw [neg_zero] at hl
    refine hl.congr' ?_
    filter_upwards [inside_top] with t ht
    exact (angleTerm_neg hj ht U x).symm
  have he := a.right.trans_le (a.strict.monotone (show 2 ≤ i by omega))
  simpa only [angleTerm,if_neg hj.not_ge,sub_zero] using atom_top (sub_neg.mpr he)

theorem phase_top (h : Tails U) : Tendsto (phase U x) (𝓝[<] π) (𝓝 (landing U x)) := by
  have he := tendsto_tsum_of_dominated_convergence ((h x).mul_left π) a.limit
    (inside_top.mono fun _ ht => term_bound U ht x)
  simp only [tsum_ite_eq] at he
  exact he

theorem lift_top (h : Tails U) (d : ℝ) :
    Tendsto (lift U d x) (𝓝[<] π) (𝓝 (landing U x)) := by
  have hl := (atom_supp_top (d-x)).add (a.phase_top h)
  rw [zero_add] at hl
  exact hl

end Beside

end RayCount

end
end HeatKernel.FirstFoot
