/-
Classical heat evolution determines a unique, nonnegative, conservative kernel.
-/
import PolarHeat.HeatComparison
import PolarHeat.HeatSupport
import PolarHeat.WalkSemigroup

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable [MeasurableSpace X] {μ : Measure X} {K F : ℝ → X → X → ℝ} {f : X → ℝ}
    {t u : ℝ} {x : X}

namespace HeatKernel

lemma row (k : HeatKernel E μ K) (ht : 0 < t) (x : X) :
    Continuous (K t x) := (k.continuous t ht).comp (continuous_const.prodMk continuous_id)

lemma column (k : HeatKernel E μ K) (ht : 0 < t) (y : X) :
    Continuous (fun x => K t x y) := (k.continuous t ht).comp (continuous_id.prodMk continuous_const)

variable [BorelSpace X] [CompactSpace X]

theorem test_ext (k : HeatKernel E μ K) {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u : X → ℝ, Continuous u → (∫ x, f x * u x ∂μ) = ∫ x, g x * u x ∂μ) :
    f = g := by
  haveI := k.volume.1
  let u := fun x => f x - g x
  have hu : Continuous u := hf.sub hg
  have h0 : ∫ x, u x * u x ∂μ = 0 := by
    have hh := sub_eq_zero.mpr (h u hu)
    rw [← integral_sub (f := fun x => f x * u x) (g := fun x => g x * u x)
      (Walk.int (hf.mul hu) μ) (Walk.int (hg.mul hu) μ)] at hh
    simpa only [← sub_mul] using! hh
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (u x))
    (Walk.int (hu.mul hu) μ)).mp h0
  have hv := k.vanishes (hu.mul hu) hz
  funext x
  have he : (f x - g x)*(f x - g x) = 0 := congrFun hv x
  exact sub_eq_zero.mp (mul_self_eq_zero.mp he)

omit [BorelSpace X] in
lemma unit (k : HeatKernel E μ K) (ht : 0 < t) (x : X) : (∫ y, K t x y ∂μ) = 1 := by
  have he := (k.solves _ (continuous_const (y := (1:ℝ)))).unique
    (constant 1) (fun y => by simp [action]) ht.le
  simpa [action,ht.ne'] using congrFun he x

omit [BorelSpace X] in
lemma integral_nonneg (k : HeatKernel E μ K) (ht : 0 < t) (x : X) (hf : Continuous f)
    (hp : ∀ y, 0 ≤ f y) : 0 ≤ ∫ y, K t x y * f y ∂μ := by
  have he := (constant (E := E) 0).compare (k.solves f hf)
    (fun y => by simpa [action] using hp y) ht.le x
  simpa [action,ht.ne'] using he

lemma nonneg (k : HeatKernel E μ K) (ht : 0 < t) (x y : X) : 0 ≤ K t x y := by
  haveI := k.volume.1
  let u (z) := max (-K t x z) 0
  have hu : Continuous u := (k.row ht x).neg.max continuous_const
  have h : 0 ≤ ∫ z, K t x z * u z ∂μ := k.integral_nonneg ht x hu (fun _ => le_max_right _ _)
  have h' : (fun z => -(K t x z * u z)) = fun z => u z * u z := by
    funext z
    unfold u
    rcases le_total (-K t x z) 0 with hz|hz
    · simp [max_eq_right hz]
    simp [max_eq_left hz]
  have hz : ∫ z, u z * u z ∂μ = 0 := by
    refine le_antisymm ?_ (MeasureTheory.integral_nonneg fun _ => mul_self_nonneg _)
    rw [← h',integral_neg]
    exact neg_nonpos.mpr h
  have he := k.vanishes (hu.mul hu) ((integral_eq_zero_iff_of_nonneg
    (fun z => mul_self_nonneg (u z)) (Walk.int (hu.mul hu) μ)).mp hz)
  have he' : u y = 0 := mul_self_eq_zero.mp (congrFun he y)
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq he')

theorem unique (k : HeatKernel E μ K) (l : HeatKernel E μ F) (ht : 0 < t) :
    K t = F t := by
  funext x
  apply k.test_ext (k.row ht x) (l.row ht x)
  intro f hf
  have he := (k.solves f hf).unique (l.solves f hf) (fun y => by simp [action]) ht.le
  simpa only [action,if_neg ht.ne'] using congrFun he x

end HeatKernel
end
end PolarHeat.Riemann
