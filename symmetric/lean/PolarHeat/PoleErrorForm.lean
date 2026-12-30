/-
The differentiated forcing belongs to the same Gaussian error class as the spatial errors.
-/
import PolarHeat.PoleCoreValues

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
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma outside_image (ha : a ∈ S) (hz : z ∈ ball (0:E) r) (ho : z ∉ tsupport χ) :
    F a z ∉ F a '' tsupport χ := by
  rintro ⟨u,hu,he⟩
  exact ho ((b.window a ha).one (b.support hu) hz he ▸ hu)

open scoped Classical
theorem pole_error (ha : a ∈ S) (v : E) (n : ℕ) :
    ErrorForm (core E r d) χ (n+1) 2
      (fun t z => if z ∈ ball 0 r then variation (force G F r χ n) a v t (F a z)
        else 0) := by
  refine ⟨?_,fun t z => shift Z v (rim Z G χ n) (t,a,chartAt E x (F a z)),
    fun t z => shift Z v (lastTerm Z G χ n) (t,a,chartAt E x (F a z)),
    b.core_regular ha (shift_smooth b.moving.log
      (rim_smooth b.moving.log b.moving.tensor b.moving.normal b.cutoff.smooth _) _),
    b.core_regular ha (shift_smooth b.moving.log
      (last_smooth b.moving.log b.moving.tensor b.moving.normal b.cutoff.smooth _) _),?_,?_⟩
  · intro t z hz
    dsimp only
    split
    · next h => exact (b.first_support ha (b.outside_image ha h hz) v n t).2
    rfl
  · have ho : core E r d ∈ 𝓝 (0:E) := inter_mem (ball_mem_nhds _ b.moving.radius)
      (ball_mem_nhds _ (by have := b.moving.small;positivity))
    filter_upwards [rim_zero b.moving.log G b.cutoff a v n,ho] with z hh hz
    exact hh _ (b.core_near ha hz).2
  intro t ht z hz
  dsimp only
  rw [if_pos hz.1,b.force_value ha hz ht]
end Patch
end Moving
end
end PolarHeat.Riemann
