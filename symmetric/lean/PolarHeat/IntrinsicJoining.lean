/-
Every pair of points on a compact Riemannian metric space is joined by a minimizing segment.
-/
import PolarHeat.SegmentCompactness
import PolarHeat.IntrinsicVolume

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]


open scoped ENNReal
variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]

include E

namespace Join

variable {γ : ℝ → X} {u v : ℝ} {a b : X} {ε : ℝ}

lemma three (hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Set.Icc 0 1))
    (hu : 0 ≤ u) (hv : v ≤ 1) (h : u ≤ v) :
    ENNReal.ofReal (dist (γ 0) (γ u) + dist (γ u) (γ v) + dist (γ v) (γ 1)) ≤
      pathELength 𝓘(ℝ,E) γ 0 1 := by
  have h1 (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
      ENNReal.ofReal (dist (γ s) (γ t)) ≤ pathELength 𝓘(ℝ,E) γ s t := by
    rw [← edist_dist,IsRiemannianManifold.out («I» := 𝓘(ℝ,E))]
    exact riemannianEDist_le_pathELength (hc.mono (Set.Icc_subset_Icc hs ht)) rfl rfl hst
  rw [ENNReal.ofReal_add (by positivity) dist_nonneg,ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← pathELength_add (hu.trans h) hv,← pathELength_add hu h]
  exact add_le_add (add_le_add (h1 _ _ le_rfl (h.trans hv) hu) (h1 _ _ hu hv h))
    (h1 _ _ (hu.trans h) le_rfl hv)

theorem approximate (a b : X) (hε : 0 < ε) : ∃ γ, Approx a b ε γ := by
  have hp : 0 < dist a b + ε := by positivity
  have he : riemannianEDist 𝓘(ℝ,E) a b < ENNReal.ofReal (dist a b + ε) := by
    rw [← IsRiemannianManifold.out,edist_dist,ENNReal.ofReal_lt_ofReal_iff hp]
    linarith
  obtain ⟨γ,ha,hb,hc,hl⟩ := exists_lt_of_riemannianEDist_lt he
  obtain ⟨τ,h0,h1,hτ⟩ := hit γ ha hb hc.continuousOn
  refine ⟨γ ∘ τ,by simp only [Function.comp_apply,h0,ha],by simp only [Function.comp_apply,h1,hb],?_⟩
  have hu (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (he : τ s ≤ τ t) : dist (γ (τ s)) (γ (τ t)) ≤ |s-t| * dist a b + ε := by
    have hd := (ENNReal.ofReal_lt_ofReal_iff hp).mp
      ((three E hc (hτ s hs).1.1 (hτ t ht).1.2 he).trans_lt hl)
    have hh := dist_triangle a (γ (τ t)) b
    rw [ha,hb,(hτ s hs).2] at hd
    rw [(hτ t ht).2] at hh
    have hle := mul_le_mul_of_nonneg_right (neg_le_abs (s-t)) (dist_nonneg (x := a) (y := b))
    linarith
  intro s hs t ht
  rcases le_total (τ s) (τ t) with h|h
  · exact hu s t hs ht h
  rw [dist_comm,abs_sub_comm]
  exact hu t s ht hs h

end Join

theorem segments [CompactSpace X] (a b : X) :
    ∃ γ, Segment γ ∧ γ 0 = a ∧ γ 1 = b :=
  Join.compactness (fun _ hε => Join.approximate E a b hε)

end
end PolarHeat.Riemann
