/-
The constant and the derivative of the face coefficient are independent of the contraction.
-/
import PolarHeat.NormalizedIntegral

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {ε r : ℝ} (A : ProductGerm R q) (B : WallGerm R q ε)
attribute [local instance] formNorm formSpace

namespace LocalData
variable (m : LocalData R G q d)

variable {A m} {b b' : ℝ → ℝ} {k k' : ℝ}

lemma HasCoefficient.limit (h : m.HasCoefficient A k b) :
    Tendsto (fun t => m.initial t 0) (𝓝[>] (0:ℝ)) (𝓝 (k * A.val q)) := by
  have ht := h.2.value.const_mul (k * A.val q)
  simpa only [normalized,zero_smul,add_zero,mul_inv_cancel_left₀ (mul_pos h.1 (A.pos q)).ne',
    mul_one] using! ht

theorem HasCoefficient.unique (h : m.HasCoefficient A k b) (h' : m.HasCoefficient A k' b') :
    deriv b 0 = deriv b' 0 := by
  have he := mul_right_cancel₀ (A.pos q).ne' (tendsto_nhds_unique h.limit h'.limit)
  subst k'
  exact h.2.unique h'.2

theorem HasCoefficient.remove (h : m.HasCoefficient A k b) :
    ∃ c : ℝ, 0 < c ∧ Expansion
      (fun t s => scaledFace R G q d t s / (c * amp R (q+s • d))) (fun _ => 1) b := by
  have hm := mass_pos m.flow q (J := incident R q) (Finset.Subset.refl _)
  refine ⟨k / mass R q (incident R q),div_pos h.1 hm,h.2.congr ?_ EventuallyEq.rfl EventuallyEq.rfl⟩
  filter_upwards [tendsto_snd.eventually (m.initial_eq A)] with z hz
  rw [normalized,hz]
  have hk := h.1
  have hp := A.pos (q+z.2 • d)
  have ha : 0 < amp R (q+z.2 • d) := exp_pos _
  field_simp
end LocalData
end
end PolarHeat.Stratum
