/-
Directional derivatives of a finite packet when all active terms have the same weak sign.
-/
import PolarHeat.SpectralMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


def waveSlope (x v w : V) := -(2 * π * ⟪w,v⟫) * sin (2*π*⟪w,x⟫)

lemma waveSlope_neg (x v w : V) : waveSlope x v (-w) = waveSlope x v w := by
  simp [waveSlope]

lemma waveSlope_zero (x v : V) : waveSlope x v 0 = 0 := by simp [waveSlope]

theorem Packet.strict (A : Packet V) {x v : V} (h : ∀ w ∈ A.S, w ≠ 0 → waveSlope x v w ≤ 0)
    (hs : ∃ w ∈ A.S, waveSlope x v w < 0) : fderiv ℝ A.poly x v < 0 := by
  rw [A.derivative]
  apply sum_neg'
  · intro w hw
    apply mul_nonpos_of_nonneg_of_nonpos (A.pos _ hw).le
    by_cases e : w = 0
    · exact (e.symm ▸ (waveSlope_zero x v).le : waveSlope x v w ≤ 0)
    exact h _ hw e
  obtain ⟨w,hw,h₀⟩ := hs
  exact ⟨w,hw,mul_neg_of_pos_of_neg (A.pos _ hw) h₀⟩
end
end PolarHeat.Harmonic
