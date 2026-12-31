/-
Joint continuity of the time derivative before integration, with no regular-point restriction.
-/
import PolarHeat.ClippedEnergy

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

variable [FiniteDimensional ℝ V]

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
lemma density_continuous (c : Coordinates k V) (h : ContDiff ℝ ∞ f) :
    Continuous (density c f) := by
  unfold density
  refine continuous_finsetSum _ fun i _ => ?_
  have hd := (smoothD h (c.axis i)).continuous
  unfold half_square
  fun_prop

omit [FiniteDimensional ℝ V] in
lemma speed_continuous (c : Coordinates k V) (h : ContDiff ℝ ∞ U) :
    Continuous (Function.uncurry (speed c U)) := by
  unfold Function.uncurry speed
  refine continuous_finsetSum _ fun i _ => ?_
  have he : (fun z : ℝ × V => plus (D (c.axis i) (slice U z.1)) z.2) =
      (fun z => max 0 (D (spatial (c.axis i)) U z)) := by
    funext ⟨s,y⟩
    rw [slice_grad h]
    rfl
  exact Continuous.mul (he.symm ▸ (continuous_const.max
    (smoothD h (spatial (c.axis i))).continuous)) (smoothD (smoothD h _) clock).continuous

variable [MeasurableSpace V] [BorelSpace V]

theorem cell_integrable (c : Coordinates k V) (hf : Continuous f) : IntegrableOn f (cell c) :=
  (hf.continuousOn.integrableOn_compact (cell_compact c)).mono_set (cell_sub c)

end
end PolarHeat.Chamber
