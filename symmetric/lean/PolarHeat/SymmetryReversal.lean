/-
Compact symmetric metrics have a common positive radius for the reversal identity.
-/
import PolarHeat.SymmetrySlope
import PolarHeat.ShortSegments
import PolarHeat.IntrinsicJoining
import PolarHeat.Symmetry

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

variable [CompactSpace X]

theorem uniform : ∃ r > 0, ShortUnique X r ∧
    ∀ (a b : X) (e : X ≃ᵢ X), AtPoint E a e → e b = b → dist a b < r → b = a := by
  choose W ho hw hd using fun x : X => Join.detect (E := E) x
  let V (x : X) := W x ∩ (chartAt E x).source
  have hv : ∀ x, IsOpen (V x) := fun x => (ho x).inter (chartAt E x).open_source
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hv
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hw x,mem_chart_source E x⟩)
  obtain ⟨s,hs,hu⟩ := short_unique (E := E) (X := X)
  refine ⟨min r s,lt_min hr hs,hu.shrink (min_le_right ..),?_⟩
  intro a b e he hb hab
  obtain ⟨i,hi⟩ := h a trivial
  have ha := hi (Metric.mem_ball_self hr)
  have hc := hi (Metric.mem_ball.mpr (by rw [dist_comm b]; exact hab.trans_le (min_le_left ..)))
  exact isolate (hd i) ha.1 hc.1 ha.2 he hb

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem stationary {r : ℝ} (hu : ShortUnique X r)
    (h : AtPoint E a e) (hb : 2 * dist a b < r) :
    ∃ m, e m = m ∧ dist a m ≤ 2 * dist a b ∧ dist b (e b) = 2 * dist b m := by
  obtain ⟨γ,hγ,h₀,h₁⟩ := segments E b (e b)
  let m := γ (1/2)
  have hm : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hl : dist b m = dist b (e b)/2 := by
    have hd := LocalFlats.advance hγ (s := 0) (by simp) hm (by norm_num)
    rw [h₀,h₁] at hd
    exact hd.trans (by ring)
  have hr : dist m (e b) = dist b (e b)/2 := by
    have hd := LocalFlats.advance hγ hm (t := 1) (by simp) (by norm_num)
    rw [h₀,h₁] at hd
    exact hd.trans (by ring)
  have ht := dist_triangle b a (e b)
  have he : dist a (e b) = dist a b := by
    simpa only [h.1] using e.dist_eq a b
  rw [he,dist_comm b a] at ht
  refine ⟨m,?_,by linarith [dist_triangle a b m],by linarith⟩
  have h1 : dist (e m) (e b) = dist b m := (e.dist_eq m b).trans (dist_comm ..)
  have h2 : dist b (e m) = dist m (e b) := by
    rw [dist_comm,← e.dist_eq (e m) b,h.2.1]
  exact hu.between b (e b) (e m) m (by linarith) (by linarith) (by linarith) (by linarith)

theorem opposite_radius : ∃ r > 0, ShortUnique X r ∧
    ∀ (a b : X) (e : X ≃ᵢ X), AtPoint E a e → dist a b < r → dist b (e b) = 2 * dist a b := by
  obtain ⟨r,hr,hu,hf⟩ := uniform (E := E) (X := X)
  refine ⟨r/2,half_pos hr,hu.shrink (half_le_self hr.le),?_⟩
  intro a b e he hb
  obtain ⟨m,hm,hl,hd⟩ := stationary hu he (by linarith : 2 * dist a b < r)
  rwa [hf a m e he hm (by linarith),dist_comm b a] at hd

end Reflection

end
end PolarHeat.Riemann
