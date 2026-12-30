/-
Near-minimizing paths remain in an inverse chart, giving local equality of distances.
-/
import PolarHeat.LiftPathLength

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) X]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  [IsRiemannianManifold 𝓘(ℝ,E) Y] {p : Y → X}

open Set Metric

namespace TangentIsometry

variable {E} (e : TangentIsometry E p)
include e

theorem on_chart {f : OpenPartialHomeomorph X Y} (hf : (f.symm : Y → X) = p)
    (hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 f f.source)
    {x : X} {r : ℝ} (hr : 0 < r) (h : ball x (3*r) ⊆ f.source)
    {a b : Y} (ha : a ∈ f.target) (hb : b ∈ f.target)
    (ha' : p a ∈ ball x r) (hb' : p b ∈ ball x r) :
    dist (p a) (p b) = dist a b := by
  apply le_antisymm (e.short _ _)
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
    simp only [← hf,Function.comp_apply,f.left_inv (hm ht)]
  apply h₁'.not_ge
  rw [← pathELength_congr hm',e.length hc,IsRiemannianManifold.out («I» := 𝓘(ℝ,E))]
  exact riemannianEDist_le_pathELength hc
    (by rw [Function.comp_apply,h₀,← hf,f.right_inv ha])
    (by rw [Function.comp_apply,h₁,← hf,f.right_inv hb]) zero_le_one
end TangentIsometry
end
end PolarHeat.Riemann
