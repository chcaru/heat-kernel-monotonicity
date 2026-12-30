/-
Finite combinations share a discrete nonnegative sequence of rates with finite sublevel sets.
-/
import PolarHeat.ScalarDiffusion

open Filter Module Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Diffusion
variable {T : ℝ → H →L[ℝ] H} (d : Diffusion T) {s t a b : ℝ} {x y : H}
include d

theorem combinations {ι : Type} [Fintype ι] (u v : ι → H) :
    ∃ D : HeatSeries (bands T), ∀ t : ℝ, 0 < t → D.value t = ∑ i, ⟪u i,T t (v i)⟫ := by
  choose c hc using fun i => d.scalar_series (u i) (v i)
  let a := fun j => ∑ i, c i j
  have hs (t : ℝ) (ht : 0 < t) :
      HasSum (fun j : bands T => a j * exp (-(-log j.val)*t)) (∑ i, ⟪u i,T t (v i)⟫) := by
    have hp := hasSum_sum (s := Finset.univ) (fun i _ => hc i t ht)
    refine hp.congr_fun ?_
    intro j
    simp only [a,Finset.sum_mul,neg_neg]
  exact ⟨⟨fun i => -log i.val,a,d.rates,d.finite,fun t ht => (hs t ht).summable⟩,
    fun t ht => (hs t ht).tsum_eq⟩
end Diffusion
end
end PolarHeat
