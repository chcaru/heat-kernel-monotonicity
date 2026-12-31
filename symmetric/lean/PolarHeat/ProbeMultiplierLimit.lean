/-
Continuity of the moving coefficient at time zero, including across the edge of the patch.
-/
import PolarHeat.SmoothProbeFactor

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
open Diffusion
variable {J : Type*} {q : Filter J} {u : J → E} {v : J → X} {ε : J → ℝ}
include b

theorem multiplier_limit (n : ℕ) (ha : a ∈ S) (hu : Tendsto u q (𝓝 a))
    (hv : Tendsto v q (𝓝 y)) (he : Tendsto ε q (𝓝 0)) :
    Tendsto (fun j => multiplier G F r χ n (u j) (ε j) (v j)) q
      (𝓝 (multiplier G F r χ n a 0 y)) := by
  by_cases hy : y ∈ ball x d
  · have hc := (chartAt E x).continuousAt (b.log a ha y hy).2.2
    have hz := b.moving.log.continuous.continuousAt.tendsto.comp (hu.prodMk_nhds (hc.tendsto.comp hv))
    have h₁ := (b.cutoff.smooth.continuous.continuousAt.tendsto.comp hz).mul
      ((Family.series b.moving.tensor b.moving.normal n).continuous.continuousAt.tendsto.comp
        (he.prodMk_nhds (hu.prodMk_nhds hz)))
    rw [multiplier,b.near ha hy]
    apply h₁.congr'
    filter_upwards [hu.eventually (b.domain.mem_nhds ha),hv.eventually (isOpen_ball.mem_nhds hy)]
      with i hi hj
    exact (b.near hi hj (fun s z => χ z * approx (G (u i)) n s z) (ε i)).symm
  have h₀ {p : E} {z : X} (hp : p ∈ S) (hz : d/2 < dist z x) (s : ℝ) :
      multiplier G F r χ n p s z = 0 := by
    by_cases hd : z ∈ F p '' ball 0 r
    · obtain ⟨w,hw,rfl⟩ := hd
      have hc : χ w = 0 := by
        by_contra hn
        have hh := b.close (subset_tsupport χ hn)
        rw [mem_ball,dist_zero_right] at hh
        have ht := dist_triangle (F p w) (F p 0) x
        rw [(b.window p hp).distance _ hw] at ht
        linarith [b.small p hp]
      rw [multiplier,(b.window p hp).value hw,hc,zero_mul]
    simp [multiplier,Window.push,hd]
  have hl : d/2 < dist y x := (half_lt_self b.moving.small).trans_le (not_lt.mp hy)
  rw [h₀ ha hl]
  apply tendsto_const_nhds.congr'
  filter_upwards [hu.eventually (b.domain.mem_nhds ha),
    (hv.dist tendsto_const_nhds).eventually (lt_mem_nhds hl)] with j hj hj'
  exact (h₀ hj hj' _).symm

end Patch
end Moving
end
end PolarHeat.Riemann
