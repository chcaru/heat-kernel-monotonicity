/-
The unit-time image of every sufficiently small spray trajectory is minimizing on every subinterval.
-/
import PolarHeat.SmallSprayCost

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

omit [FiniteDimensional ℝ E] in
lemma scale_energy (g : E → Form E) (z : E × E) (r : ℝ) :
    Geometry.energy g (slow r z) = r^2 * Geometry.energy g z := by
  change (g z.1 (r • z.2) (r • z.2))/2 = r^2 * (g z.1 z.2 z.2 / 2)
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  ring

theorem small_segment (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∃ δ > (0:ℝ), ∀ f : ℝ → E × E, solves (chartForm x) f →
      Set.MapsTo f I (ball (chartAt E x x,0) δ) →
      Segment (fun t => (chartAt E x).symm (f t).1) := by
  obtain ⟨δ,hd,h⟩ := initial_cost H
  refine ⟨δ,hd,fun f hf hm => ?_⟩
  obtain ⟨he,hs⟩ := h f hf hm
  have hle (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      dist ((chartAt E x).symm (f a).1) ((chartAt E x).symm (f b).1) =
        |a-b| * dist ((chartAt E x).symm (f 0).1) ((chartAt E x).symm (f 1).1) := by
    have hu : b-a ∈ I := ⟨sub_nonneg.mpr hab,(sub_le_self _ ha.1).trans hb.2⟩
    have hg := (h _ (hf.interval ha hb) (fun _ ht =>
      (shorter hu _).trans_lt (hm (in_arc ha hb ht)))).1
    simp only [arc,mul_zero,add_zero,mul_one,add_sub_cancel,scale_energy,hs a ha] at hg
    change halfSquare x ((f a).1,(f b).1) = _ at hg
    rw [← he] at hg
    simp only [halfSquare] at hg
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow,sq_abs,sub_sq_comm]
    linarith
  intro a ha b hb
  rcases le_total a b with h|h
  · exact hle a b ha hb h
  rw [dist_comm,abs_sub_comm]
  exact hle b a hb ha h

end Affine

end
end PolarHeat.Riemann
