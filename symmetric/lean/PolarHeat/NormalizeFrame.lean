/-
Identify the orthonormal simplex and its actual side lengths from the unnormalized panel frame.
-/
import PolarHeat.ChamberClosure

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

theorem normalize_frame {b : Fin (k+1) → V} (h : Frame b) (hs : space b = ⊤) :
    ∃ c : Coordinates k V, c.axes = b ∧ ∀ i, c.length i = ‖b 0‖^2 / (2 * ‖b i‖) := by
  let f := fun i => ‖b i‖⁻¹ • b i
  have hp (i) : 0 < ‖b i‖ := (norm_nonneg _).lt_of_ne fun he =>
    (h.pos i).ne' (by rw [← he];norm_num)
  have he (i) : ‖b i‖ • f i = b i := smul_inv_smul₀ (hp i).ne' _
  have ho : Orthonormal ℝ f := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · rw [show f i = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp i).le)]
      exact inv_mul_cancel₀ (hp i).ne'
    · simp only [f,real_inner_smul_left,real_inner_smul_right,h.ortho i j hij,mul_zero]
  have hf : space f = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact he i ▸ (space f).smul_mem ‖b i‖ (space_mem _ i)
  let c : Coordinates k V := ⟨f,ho,hf,fun i => ‖b 0‖^2/(2*‖b i‖),
    fun i => div_pos (h.pos 0) (mul_pos two_pos (hp i))⟩
  refine ⟨c,funext fun i => ?_,fun _ => rfl⟩
  have hh : c.side i = ‖b i‖ := by
    simp only [Coordinates.side,c]
    have h₀ := hp 0
    have hi := hp i
    field_simp
  rw [Coordinates.axes,hh]
  exact he i
end
end PolarHeat.Chamber
