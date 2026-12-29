/-
A shortest nontrivial period can be chosen dominant by maximizing one linear functional on a finite set.
-/
import PolarHeat.SimpleAxes

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}


variable (h : Frame r a w) (p : Central r a L Q)
include h p

lemma label_options (hz : Outside L Q z) (i) :
    label r a z i = -1 ∨ label r a z i = 0 ∨ label r a z i = 1 := by
  obtain ⟨b,hb⟩ := p.integer z hz.mem i
  have hu := hz.bound (p.axis i)
  have hl := hz.bound (Q.neg_mem (p.axis i))
  rw [real_inner_comm,h.value,h.norm,hb] at hu
  rw [inner_neg_right,real_inner_comm,h.value,norm_neg,h.norm,hb] at hl
  have hh : (b:ℝ) ≤ 1 := by apply le_of_mul_le_mul_left _ h.pos;linarith
  have he : -1 ≤ (b:ℝ) := by apply le_of_mul_le_mul_left _ h.pos;linarith
  rw [hb]
  have hh' : b ≤ 1 := by exact_mod_cast hh
  have he' : -1 ≤ b := by exact_mod_cast he
  exact_mod_cast (show b = -1 ∨ b = 0 ∨ b = 1 by omega)

lemma dominant [FiniteDimensional ℝ V] [DiscreteTopology L] (hL : L ≠ Q) :
    ∃ z, Outside L Q z ∧ ∀ i, label r a z i = 0 ∨ label r a z i = 1 := by
  obtain ⟨x,hx⟩ := outside_exists p.sub (fun hn => hL (le_antisymm hn p.sub))
  have hf : {z | Outside L Q z}.Finite := by
    refine (finite_period_ball L 0 ‖x‖).subset fun z hz => ⟨?_,hz.mem⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg z) (norm_nonneg x)).mp (hz.minimal x hx.mem hx.away)
  obtain ⟨z,hz,hm⟩ := hf.isCompact.exists_isMaxOn ⟨x,hx⟩
    (f := fun y => ⟪y,∑ i,w i⟫) (by fun_prop)
  change Outside L Q z at hz
  refine ⟨z,hz,fun i => (label_options h p hz i).resolve_left ?_⟩
  intro he
  have hh : Outside L Q (z+a i) := by
    refine ⟨p.sub,L.add_mem hz.mem (p.sub (p.axis _)),?_,?_⟩
    · exact fun hh => hz.away (by simpa using Q.sub_mem hh (p.axis i))
    intro y hy hn
    rw [norm_add_sq_real,real_inner_comm,h.value,h.norm,he]
    linarith only [hz.minimal y hy hn]
  have hv : ⟪z+a i,∑ j,w j⟫ ≤ ⟪z,∑ j,w j⟫ := hm hh
  rw [inner_add_left,h.weight_sum] at hv
  linarith [h.pos]


theorem no_extension [FiniteDimensional ℝ V] [DiscreteTopology L]
    (hg : ∀ i j, 0 ≤ ⟪w i,w j⟫) (hd : ∀ i, r < ⟪w i,w i⟫)
    (hc : CentralTests R L Q) : L = Q := by
  by_contra hL
  obtain ⟨z,hz,hb⟩ := dominant h p hL
  have hh : ∃ i, label r a z i ≠ 0 := by
    by_contra! he
    exact hz.nonzero (h.vanish he)
  obtain ⟨i,hi⟩ := hh
  have he := (hb i).resolve_left hi
  have hv := h.compare hg (fun j => by rcases hb j with e|e <;> simp [e]) he
  have ht := hd i
  rw [real_inner_self_eq_norm_sq] at ht
  have hn : (1/2:ℝ) • a i ≠ 0 := by
    refine smul_ne_zero (by norm_num) ?_
    intro e
    have ht' := h.norm i
    rw [e,norm_zero] at ht'
    nlinarith [h.pos]
  have hm := hc.length Q le_rfl z hz ((1/2:ℝ) • a i)
    (by rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul];exact p.axis _) hn
    (by rw [real_inner_smul_left,h.value,he,norm_smul,mul_pow,
      Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),h.norm];ring)
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),h.norm] at hm
  linarith
end
end PolarHeat.Exceptional
