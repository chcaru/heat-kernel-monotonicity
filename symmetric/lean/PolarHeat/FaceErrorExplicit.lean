/-
An actual differentiable error term, uniformly bounded together with its derivative on one time-independent interval.
-/
import PolarHeat.StratumFormula

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def errorTerm (f : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t s : ℝ) := f t s - 1 - t * b s

theorem Expansion.actual (h : Expansion f (fun _ => 1) b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in atStart (0:ℝ),
      ContDiffAt ℝ 1 b z.2 ∧ ContDiffAt ℝ 1 (errorTerm f b z.1) z.2 ∧
      |errorTerm f b z.1 z.2| ≤ C*z.1^2 ∧
      |deriv (errorTerm f b z.1) z.2| ≤ C*z.1^2 := by
  obtain ⟨_,hb,C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [he,tendsto_snd.eventually ((hb.of_le (show (1:ℕ∞ω) ≤ ∞ by decide)).eventually (by decide))] with z hz hd
  obtain ⟨hf,h₀,h₁⟩ := hz
  refine ⟨hd,(hf.sub contDiffAt_const).sub (contDiffAt_const.mul
    hd),h₀,?_⟩
  have hg := ((hf.differentiableAt one_ne_zero).hasDerivAt.sub (hasDerivAt_const _ (1:ℝ))).sub
    ((hd.differentiableAt (by simp)).hasDerivAt.const_mul z.1)
  change |deriv (f z.1 - (fun _ => 1) - (fun s => z.1 * b s)) z.2| ≤ _
  rw [hg.deriv]
  simpa only [deriv_const] using h₁

end
end PolarHeat.Stratum
