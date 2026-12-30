/-
The ordinary and signed exchanges of two coordinates.
-/
import PolarHeat.MixedCandidates
import PolarHeat.SimplexReflections

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

def transposition (r : ℝ) (f : Fin (n+1) → V) (i j) :=
  Harmonic.reflect (rescale r (f i - f j))

def exchangeNeg (r : ℝ) (f : Fin (n+1) → V) (i j) :=
  Harmonic.reflect (rescale r (f i + f j))

lemma Chart.transposes (h : Chart r f) (i j k) :
    transposition r f i j (f k) = f (Equiv.swap i j k) := by
  unfold transposition Harmonic.reflect
  by_cases ek : k = i
  · rw [ek,Equiv.swap_apply_left]
    exact mirror_swap (inv_ne_zero h.positive.ne') rfl ((h.size i).trans (h.size j).symm)
  by_cases ej : k = j
  · rw [ej,Equiv.swap_apply_right]
    exact mirror_swap (c := -r⁻¹) (neg_ne_zero.mpr (inv_ne_zero h.positive.ne'))
      (by simp [rescale,smul_sub];abel)
      ((h.size j).trans (h.size i).symm)
  rw [Equiv.swap_apply_of_ne_of_ne ek ej]
  apply mirror_fixes
  simp [rescale,real_inner_smul_left,inner_sub_left,h.hf.ortho i k (Ne.symm ek),h.hf.ortho j k (Ne.symm ej)]

lemma Chart.exchanges (h : Chart r f) (i j k) :
    exchangeNeg r f i j (f k) = if k = i ∨ k = j then -f (Equiv.swap i j k) else f k := by
  unfold exchangeNeg Harmonic.reflect
  by_cases ek : k = i
  · rw [ek,if_pos (.inl rfl),Equiv.swap_apply_left]
    exact mirror_swap (inv_ne_zero h.positive.ne') (by simp [rescale])
      (by rw [norm_neg,h.size,h.size])
  by_cases ej : k = j
  · rw [ej,if_pos (.inr rfl),Equiv.swap_apply_right]
    exact mirror_swap (inv_ne_zero h.positive.ne') (by simp [rescale,add_comm])
      (by rw [norm_neg,h.size,h.size])
  rw [if_neg (not_or.mpr ⟨ek,ej⟩)]
  apply mirror_fixes
  simp [rescale,real_inner_smul_left,inner_add_left,h.hf.ortho i k (Ne.symm ek),h.hf.ortho j k (Ne.symm ej)]

end
end PolarHeat.ClassicalType
