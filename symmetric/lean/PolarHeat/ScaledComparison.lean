/-
Kernel, individual good times, strict decrease and a fixed rise for the two intrinsic distances.
-/
import PolarHeat.ScaledAssertions
import PolarHeat.Canonical

open Filter MeasureTheory Real
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {e : X ≃ₜ Y} {c s t : ℝ}

open Riemann
variable {K : ℝ → X → X → ℝ} {F : ℝ → Y → Y → ℝ}

namespace Rescales
variable (h : Rescales e c) (a : ∀ t, 0 < t → ∀ x y, K t x y = F (c^2*t) (e x) (e y))
include h a

lemma reverse (t) (ht : 0 < t) (x y : Y) :
    F t x y = K ((c⁻¹)^2*t) (e.symm x) (e.symm y) := by
  have hp := pow_pos h.inverse.pos 2
  rw [a _ (mul_pos hp ht),e.apply_symm_apply,e.apply_symm_apply,inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ h.pos.ne')]

end Rescales

theorem Rescales.compare [CompactSpace Y] (h : Rescales e c) (k : Canonical K) (f : Canonical F) :
    (∀ t, 0 < t → ∀ x y, K t x y = F (c^2*t) (e x) (e y)) ∧
    (∀ t, 0 < t → (Good K t ↔ Good F (c^2*t))) ∧
    (Strict K ↔ Strict F) ∧ (FixedRise K ↔ FixedRise F) := by
  letI := borel X
  letI := borel Y
  haveI : BorelSpace X := ⟨rfl⟩
  haveI : BorelSpace Y := ⟨rfl⟩
  have b (t) (ht : 0 < t) := h.heat_eq k f ht
  exact ⟨b,fun _ ht => h.good b ht,⟨h.strict b,h.inverse.strict (h.reverse b)⟩,
    h.rise b,h.inverse.rise (h.reverse b)⟩

end
end PolarHeat.Walk
