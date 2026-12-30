/-
The heat response on a closed time slab is a bounded closed graph into continuous sections.
-/
import PolarHeat.ResidualNorm
import PolarHeat.GraphSmooth
import PolarHeat.ParametricDefect

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable {A B : ℝ → X → ℝ}

variable {z w : ℝ}

namespace Response

variable {D : C(Slab t X,ℝ)} {V : C(X,ℝ)}

def read (D : C(Slab t X,ℝ)) (s : ℝ) (y : X) :=
  if h : s ∈ Set.Icc 0 t then D (⟨s,h⟩,y) else 0

omit [CompactSpace X] [MeasurableSpace X] in
theorem inside (D : C(Slab t X,ℝ)) (hs : s ∈ Set.Ioo 0 t) (y : X) :
    read D s y = D (⟨s,Set.Ioo_subset_Icc_self hs⟩,y) :=
  dif_pos (Set.Ioo_subset_Icc_self hs)

variable (E μ K t) in
def Rel (D : C(Slab t X,ℝ)) (V : C(X,ℝ)) : Prop :=
  ∀ x, Residual E μ K t x (read D) (V x)

omit [MeasurableSpace X] in
theorem estimate (D : C(Slab t X,ℝ)) (hs : s ∈ Set.Ioo 0 t) (y : X) :
    |read D s y| ≤ ‖D‖ := by
  rw [inside _ hs,← Real.norm_eq_abs]
  exact D.norm_coe_le_norm _

theorem graph (k : HeatKernel E μ K) (ht : 0 < t) : Geometry.BoundedGraph (Rel E t μ K) t := by
  refine ⟨ht,?_,?_,?_,?_⟩
  · intro a b u v ha hb x
    exact ((ha x).sub (hb x) k).agree fun s hs y => by
      simp only [Pi.sub_apply,inside _ hs,ContinuousMap.sub_apply]
  · intro a u ha r x
    exact ((ha x).smul k r).agree fun s hs y => by
      simp only [inside _ hs,ContinuousMap.smul_apply,smul_eq_mul]
  · intro a u hu
    apply (ContinuousMap.norm_le _ (mul_nonneg ht.le (norm_nonneg _))).mpr
    intro y
    rw [Real.norm_eq_abs]
    exact (hu y).bound k ht (fun _ hs => estimate a hs)
  intro a u D V hr ha hu x
  apply Residual.closed
  intro ε hε
  obtain ⟨r,h₁,h₂,h₃⟩ := (hr.and ((ha.eventually (Metric.ball_mem_nhds _ hε)).and
    (hu.eventually (Metric.ball_mem_nhds _ hε)))).exists
  rw [dist_eq_norm] at h₂ h₃
  refine ⟨_,_,h₁ x,?_,fun s hs y => ?_⟩
  · simpa only [Real.norm_eq_abs,ContinuousMap.sub_apply] using
      ((u r - V).norm_coe_le_norm x).trans h₃.le
  simpa only [inside _ hs,ContinuousMap.sub_apply] using (estimate (a r - D) hs y).trans h₂.le
end Response
end
end PolarHeat.Riemann
