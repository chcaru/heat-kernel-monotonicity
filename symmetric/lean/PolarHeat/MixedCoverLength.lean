/-
A tangent isometry given as a local diffeomorphism preserves the intrinsic distance on small balls. The model spaces may differ.
-/
import PolarHeat.ImmersionBounds
import PolarHeat.LengthComparison
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace LocalCover

open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y] {p : Y → X}
    (hp : IsLocalDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ p)
    (hv : ∀ y, ∀ v : TangentSpace 𝓘(ℝ,F) y, ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p y v‖ = ‖v‖)
include hp hv

theorem local_length {f : OpenPartialHomeomorph X Y} (hf : EqOn p f.symm f.target)
    (hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f f.source)
    {x : X} {r : ℝ} (hr : 0 < r) (h : ball x (3*r) ⊆ f.source)
    {a b : Y} (ha : a ∈ f.target) (hb : b ∈ f.target)
    (ha' : p a ∈ ball x r) (hb' : p b ∈ ball x r) :
    dist (p a) (p b) = dist a b := by
  apply le_antisymm (ProductMetric.immersion_short hp.contMDiff hv _ _)
  by_contra! hn
  have ht : dist (p a) (p b) < 2*r := by
    rw [mem_ball] at ha' hb'
    linarith [dist_triangle_right (p a) (p b) x]
  have hl : riemannianEDist 𝓘(ℝ,E) (p a) (p b) <
      min (edist a b) (ENNReal.ofReal (2*r)) := by
    rw [← IsRiemannianManifold.out,edist_dist,edist_dist]
    exact lt_min ((ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hn)).mpr hn)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ht)
  obtain ⟨γ,h₀,h₁,hγ,hlt⟩ := exists_lt_of_riemannianEDist_lt hl
  obtain ⟨h₁',h₂⟩ := lt_min_iff.mp hlt
  have hm : MapsTo γ (Icc 0 1) f.source := by
    intro t ht
    have he := (ENNReal.ofReal_lt_ofReal_iff (show 0 < 2*r by positivity)).mp
      ((Join.three E hγ ht.1 ht.2 le_rfl).trans_lt h₂)
    rw [h₀,dist_self] at he
    apply h
    rw [mem_ball] at ha' ⊢
    linarith [dist_triangle_left (γ t) x (p a),dist_nonneg (x := γ t) (y := γ 1)]
  have hc := hs.comp hγ hm
  have hm' : EqOn (p ∘ f ∘ γ) γ (Icc 0 1) := fun t ht => by
    simp only [Function.comp_apply,hf (f.map_source (hm ht)),f.left_inv (hm ht)]
  apply h₁'.not_ge
  rw [← pathELength_congr hm',ProductMetric.path_length hp.contMDiff hv hc,IsRiemannianManifold.out («I» := 𝓘(ℝ,F))]
  exact riemannianEDist_le_pathELength hc
    (by rw [Function.comp_apply,h₀,hf ha,f.right_inv ha])
    (by rw [Function.comp_apply,h₁,hf hb,f.right_inv hb]) zero_le_one

end LocalCover

end
end PolarHeat.Riemann
