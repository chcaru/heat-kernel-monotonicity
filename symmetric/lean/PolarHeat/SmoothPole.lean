/-
Propagate differentiability in the center by equal short steps along a minimizing segment.
-/
import PolarHeat.SmoothReflection
import PolarHeat.FlipEquiv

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

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


namespace Reflection

open Change Join
variable {e : X ≃ᵢ X} {a b : X}

variable (A : Reflections E X) [CompactSpace X]

lemma uniform_smooth : ∃ r > 0, r ≤ A.r ∧ ∀ a b, dist a b < r →
    ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : X × X => A.s p.1 p.2) (a,b) := by
  choose B C ho hx hp hy hd using fun x => mem_nhds_prod_iff'.mp (near_smooth A x)
  have hv x := (ho x).inter (hp x)
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hv
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x,hy x⟩)
  refine ⟨min r A.r,lt_min hr A.positive,min_le_right ..,?_⟩
  intro a b hab
  obtain ⟨x,hx⟩ := h a trivial
  have ha := hx (Metric.mem_ball_self hr)
  have hb := hx (Metric.mem_ball.mpr ((dist_comm b a).trans_lt (hab.trans_le (min_le_left ..))))
  exact hd x (a := (a,b)) ⟨ha.1,hb.2⟩

set_option maxHeartbeats 600000 in
theorem fixed (y : X) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x => A.s x y) := by
  intro x
  obtain ⟨r,hr,hR,hd⟩ := uniform_smooth A
  obtain ⟨γ,hγ,h₀,h₁⟩ := A.joined x y
  let d := dist (γ 0) (γ 1)
  have h0 : 0 ≤ d := dist_nonneg
  obtain ⟨u,hu,_,hs⟩ := scale_step hr d
  rw [← h₁]
  refine scaled_induction (P := fun t => ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z => A.s z (γ t)) x)
    hu ?_ ?_ 1 (by simp)
  · intro t ht h
    have he : dist x (γ t) < r := by
      rw [← h₀,LocalFlats.advance hγ (by simp) ht ht.1,sub_zero]
      exact (mul_le_mul_of_nonneg_right h h0).trans_lt hs
    exact (hd x _ he).comp (f := fun z => (z,γ t)) x
      (contMDiffAt_id.prodMk contMDiffAt_const)
  intro t ht hl ha hb
  have ht₂ : t-2*u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have ht₁ : t-u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have h1 : dist (γ (t-u)) (γ (t-2*u)) = u*d := by
    rw [dist_comm,LocalFlats.advance hγ ht₂ ht₁ (by linarith),show t-u-(t-2*u) = u by ring]
  have h2 : dist (γ (t-u)) (γ t) = u*d := by
    rw [LocalFlats.advance hγ ht₁ ht (by linarith),sub_sub_cancel]
  have h3 : dist (γ (t-2*u)) (γ t) = 2*(u*d) := by
    rw [LocalFlats.advance hγ ht₂ ht (by linarith),sub_sub_cancel,mul_assoc]
  have hu' : 2*(u*d) < r := by linarith
  have hm : A.metric.flip (γ (t-u)) (γ (t-2*u)) = γ t :=
    A.metric.reverse _ _ _ (by rw [h1];exact hu'.trans_le hR) (h2.trans h1.symm) (by rw [h1,h3])
  have h4 : dist (A.s x (γ (t-u))) (A.s x (γ (t-2*u))) < r := by
    rw [(A.s _).dist_eq,h1]
    linarith
  apply ((hd _ _ h4).comp (f := fun z => (A.s z (γ (t-u)),A.s z (γ (t-2*u)))) x
    (hb.prodMk ha)).congr_of_eventuallyEq
  filter_upwards with z
  rw [← hm,A.metric.equivariant A.joined]
  rfl

end Reflection

end
end PolarHeat.Riemann
