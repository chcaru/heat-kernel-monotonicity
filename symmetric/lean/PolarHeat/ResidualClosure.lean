/-
Closure of point evaluation of a heat residual under uniform approximation of its forcing.
-/
import PolarHeat.InitialTrace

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

/-- Closure of evaluation of a heat error in the uniform norm on the
forcing. Only positive times up to the observation time are compared. -/
def Residual (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] (μ : Measure X) (K : ℝ → X → X → ℝ)
    (t : ℝ) (x : X) (f : ℝ → X → ℝ) (z : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ u g A, Trial E u g ∧ Initial μ K u A ∧
    |u t x - A t x - z| ≤ ε ∧ ∀ s ∈ Set.Ioo 0 t, ∀ y, |g s y - f s y| ≤ ε

namespace Residual

omit [CompactSpace X] in
lemma exact_eval (h : Trial E u f) (a : Initial μ K u A) (t : ℝ) (x : X) :
    Residual E μ K t x f (u t x - A t x) :=
  fun _ he => ⟨u,f,A,h,a,by simpa using he.le,fun _ _ _ => by simpa using he.le⟩

lemma sub (h : Residual E μ K t x f z) (j : Residual E μ K t x g w) (k : HeatKernel E μ K) :
    Residual E μ K t x (f-g) (z-w) := by
  intro ε he
  obtain ⟨u,r,A,hu,ha,hi,hr⟩ := h _ (half_pos he)
  obtain ⟨v,p,B,hv,hb,hj,hp⟩ := j _ (half_pos he)
  refine ⟨u-v,r-p,A-B,hu.sub hv,ha.sub hb hu hv k,?_,?_⟩
  · simp only [Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hi,abs_le.mp hj]
  intro s hs y
  simp only [Pi.sub_apply]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hr s hs y),abs_le.mp (hp s hs y)]

lemma smul (h : Residual E μ K t x f z) (k : HeatKernel E μ K) (c : ℝ) :
    Residual E μ K t x (fun s y => c * f s y) (c*z) := by
  intro ε he
  obtain ⟨u,r,A,hu,ha,hi,hr⟩ := h _ (div_pos he (by positivity : 0 < |c| + 1))
  have hl (a) (hh : |a| ≤ ε / (|c| + 1)) : |c*a| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg _)).trans ((le_div_iff₀' (by positivity : 0 < |c|+1)).mp hh)
  have h₁ := hu.multiply (fun t _ => hasDerivAt_const t c) continuousOn_const
  simp only [zero_mul,add_zero] at h₁
  exact ⟨_,_,_,h₁,ha.multiply hu k (tendsto_const_nhds (x := c)),
    by simpa [mul_sub] using hl _ hi,
    fun s hs y => by simpa [mul_sub] using hl _ (hr s hs y)⟩

omit [CompactSpace X] in
theorem closed (h : ∀ ε > (0:ℝ), ∃ r u, Residual E μ K t x r u ∧ |u-z| ≤ ε ∧
    ∀ s ∈ Set.Ioo 0 t, ∀ y, |r s y - f s y| ≤ ε) :
    Residual E μ K t x f z := by
  intro ε he
  obtain ⟨r,w,hr,hw,hf⟩ := h _ (half_pos he)
  obtain ⟨u,g,A,hu,ha,hi,hg⟩ := hr _ (half_pos he)
  refine ⟨u,g,A,hu,ha,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp hi,abs_le.mp hw]
  intro s hs y
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hg s hs y),abs_le.mp (hf s hs y)]

end Residual
end
end PolarHeat.Riemann
