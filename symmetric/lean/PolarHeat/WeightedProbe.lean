/-
Inserting a continuous test amounts to multiplying the limiting mass by its value at the center.
-/
import PolarHeat.ProbeCancellation

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable {J : Type*} {q : Filter J} {ε : J → ℝ} {u v : J → X} {p : J → C(X,ℝ)}

theorem weighted_probe (d : ℝ) (hl : Positive l) (f : C(X,ℝ))
    (he : Tendsto ε q (𝓝[>] 0)) (hu : Tendsto u q (𝓝 x)) {L : ℝ}
    (h : Tendsto (fun j => l (probe d (ε j) (u j))) q (𝓝 L)) :
    Tendsto (fun j => l (f * probe d (ε j) (u j))) q (𝓝 (f x * L)) := by
  let H := fun j => f * probe d (ε j) (u j) + (1-f x) • probe d (ε j) (u j)
  have hb : Relative H (fun j => probe d (ε j) (u j)) q := by
    refine relative _ he hu (k:=fun _ y => f y - f x) (K:=fun y => f y - f x)
      (fun y => (f.continuous.continuousAt.tendsto.comp tendsto_snd).sub_const _)
      (sub_self _) (Eventually.of_forall fun i y => ?_)
    simp only [H,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  have g := ((hb.limit hl).mpr h).sub (h.const_mul (1 - f x))
  rw [show L - (1 - f x)*L = f x*L by ring] at g
  apply g.congr'
  exact Eventually.of_forall fun i => by simp [H]

end
end PolarHeat.Riemann.Diffusion
