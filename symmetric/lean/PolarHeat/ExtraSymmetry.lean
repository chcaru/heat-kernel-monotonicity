/-
Preservation of the polar density transports the full drift on its open set.
-/
import PolarHeat.LogPolarDensity
import PolarHeat.AlcoveFolding

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {T : V ≃ₗᵢ[ℝ] V} {f : V → ℝ}

/-- An orthogonal symmetry of the flat data, without any extension to the ambient space. -/
structure Extra (R : ι → Factor V) (L : Submodule ℤ V) (n : ι → ℕ)
    (T : V ≃ₗᵢ[ℝ] V) : Prop where
  periods : ∀ z, z ∈ L ↔ T z ∈ L
  normalizes : ∀ A : V ≃ₗᵢ[ℝ] V, A ∈ group R ↔ T * A * T⁻¹ ∈ group R
  density : ∀ z, jac R n (T z) = jac R n z

namespace Extra
variable (h : Extra R L n T)
include h

theorem inverse : Extra R L n T.symm := by
  refine ⟨fun z => ?_,fun A => ?_,fun z => ?_⟩
  · simpa using (h.periods (T.symm z)).symm
  · change A ∈ group R ↔ T⁻¹ * A * (T⁻¹)⁻¹ ∈ group R
    simpa [mul_assoc] using (h.normalizes (T⁻¹ * A * T)).symm
  simpa using (h.density (T.symm z)).symm

theorem free (p : CentralForm R L) (hn : Natural R n) (hx : Free R x) :
    Free R (T x) := by
  by_contra hs
  exact (jac_pos n hx).ne' ((h.density x).symm.trans (jac_zero p hn hs))

theorem drift_eq (p : CentralForm R L) (hn : Natural R n) (hx : Free R x) (v : V) :
    drift R x v = drift R (T x) (T v) := by
  have a := log_smooth hn (h.free p hn hx)
  rw [← log_direction hn hx,← log_direction hn (h.free p hn hx)]
  have ht := fixed_line (a.differentiableAt (by simp)) (T v)
  have he (s : ℝ) : (log ∘ jac R n) (T x+s • T v) = (log ∘ jac R n) (x+s • v) := by
    rw [← map_smul,← map_add,Function.comp_apply,h.density]
    rfl
  simp_rw [he] at ht
  exact (fixed_line ((log_smooth hn hx).differentiableAt (by simp)) v).unique ht

end Extra
end
end PolarHeat.Harmonic
