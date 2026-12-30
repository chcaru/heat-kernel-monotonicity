/-
Vanishing of both Gaussian projections is equivalent to barycentric proportionality.
-/
import PolarHeat.TripleMean
import PolarHeat.ContactLogLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {σ : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

variable {K U : ℝ → V → ℝ} {B C D : ℝ} {b : ℝ → ℝ}

variable {A E F : ℝ} {q : V}

variable [DecidableEq V]

lemma Triple.projection (h : Triple L q v w) {a b : ℝ} (hq : q = a • v + b • w)
    (R : ι → Factor V) :
    let S : Finset V := {0,v,w}
    let Z := ∑ c ∈ S, amp R (q-c)
    ((∀ u ∈ S, (∑ c ∈ S, -⟪q-c,q-u⟫ * amp R (q-c)) = 0) ↔
      amp R q = (1-a-b)*Z ∧ amp R (q-v) = a*Z ∧ amp R (q-w) = b*Z) := by
  intro S Z
  let y := amp R q • q + amp R (q-v) • (q-v) + amp R (q-w) • (q-w)
  have he (u : V) : (∑ c ∈ S, -⟪q-c,q-u⟫ * amp R (q-c)) = -⟪y,q-u⟫ := by
    simp [S,y,h.first.symm,h.second.symm,h.sep,inner_add_left,real_inner_smul_left]
    ring
  have hz : Z = amp R q + amp R (q-v) + amp R (q-w) := by
    simp [Z,S,h.first.symm,h.second.symm,h.sep,add_assoc]
  have hp := h.barycentric hq (amp R q) (amp R (q-v)) (amp R (q-w))
  dsimp only at hp
  rw [hz,← hp]
  simp_rw [he,neg_eq_zero,inner_sub_right]
  change _ ↔ ⟪y,v⟫ = 0 ∧ ⟪y,w⟫ = 0
  simp only [S,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,inner_zero_right,sub_zero]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by linarith,by linarith⟩
  rintro ⟨hv,hw⟩
  have h0 : ⟪y,q⟫ = 0 := by
    conv_lhs => rhs; rw [hq]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hv,hw];ring
  simp [h0,hv,hw]
end
end PolarHeat
