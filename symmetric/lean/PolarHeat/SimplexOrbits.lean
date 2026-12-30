/-
Injectivity of orbit parameters and constant coefficients on ordered pairs.
-/
import PolarHeat.SimplexPermutations

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

variable {A : Packet V} (h : Frame r e)
    (p : ∀ i j, A.Symmetry (Harmonic.reflect (root r e i j)))
include h p

lemma Frame.same_pair {l : Fin n} (h₁ : i ≠ j) (h₂ : k ≠ l) :
    A.c (root r e i j) = A.c (root r e k l) := by
  let τ := Equiv.swap i k
  have hk : τ i = k := Equiv.swap_apply_left _ _
  have hn : k ≠ τ j := by rw [← hk];exact τ.injective.ne h₁
  obtain ⟨T,ht,he⟩ := h.permuting p (Equiv.swap (τ j) l * τ)
  rw [← A.reflect ht (root r e i j)]
  simp only [root,rescale,map_smul,map_sub,he,Equiv.Perm.mul_apply,hk,
    Equiv.swap_apply_of_ne_of_ne hn h₂,Equiv.swap_apply_left]

omit p in
lemma Frame.pair_projection (i j k : Fin n) :
    projection e (root r e i j) k =
      (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
  rw [projection,real_inner_comm,h.root_value]

omit p in
lemma Frame.pair_injective {l : Fin n} (h₁ : i ≠ j) (he : root r e i j = root r e k l) :
    i = k ∧ j = l := by
  have hu := congrArg (fun x => projection e x i) he
  have hv := congrArg (fun x => projection e x j) he
  simp only [h.pair_projection,if_true,if_neg h₁,if_neg h₁.symm] at hu hv
  constructor
  · by_contra ha;rw [if_neg (Ne.symm ha)] at hu;split at hu <;> norm_num at hu
  by_contra ha;rw [if_neg (Ne.symm ha)] at hv;split at hv <;> norm_num at hv

omit p in
lemma Frame.set_injective {t : Finset (Fin n)} (hc : s.card = t.card)
    (he : omega r e s = omega r e t) : s = t := by
  ext i
  have hi := congrArg (fun x => projection e x i) he
  simp only [h.omega_coord,hc,sub_left_inj] at hi
  split_ifs at hi <;> first | contradiction | tauto | norm_num at hi

end
end PolarHeat.TypeA
