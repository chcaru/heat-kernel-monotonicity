/-
Use a common ambient differential for stabilizer and translated geodesic variations.
-/
import PolarHeat.OrbitDifferential
import PolarHeat.SymmetricOrbit

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [CompactSpace X] {f : X → ℝ} {A : H →L[ℝ] H} {v w : T}

def centered (f : X → ℝ) (v w : T) := f (q.move (M.travel v) (q.exp w))

/-- Constant along infinitesimal stabilizer flows, locally differentiable in ambient coordinates. -/
structure Invariant (f : X → ℝ) : Prop where
  extend : ∀ x, ∃ J : H → ℝ, DifferentiableAt ℝ J (q.b x) ∧
    ∀ᶠ y in 𝓝 x, f y = J (q.b y)
  fixed : ∀ A ∈ M.k, ∀ t y, f (q.move (flow A t) y) = f y

variable {q}

theorem Invariant.variation (h : q.Invariant f) (x : X) :
    ∃ L : H →L[ℝ] ℝ, ∀ (c : ℝ → X) (z : H), c 0 = x →
      HasDerivAt (q.b ∘ c) z 0 → HasDerivAt (f ∘ c) (L z) 0 := by
  obtain ⟨J,hj,he⟩ := h.extend x
  refine ⟨fderiv ℝ J (q.b x),?_⟩
  intro c z h₀ hz
  have hc : Tendsto c (𝓝 0) (𝓝 x) := by
    rw [← h₀,(q.continuous.isClosedEmbedding q.inj).isEmbedding.tendsto_nhds_iff]
    exact hz.continuousAt
  exact (hj.hasFDerivAt.comp_hasDerivAt_of_eq 0 hz (by rw [Function.comp_apply,h₀])).congr_of_eventuallyEq
    (hc.eventually he)

theorem Invariant.angular (h : q.Invariant f) (ha : A ∈ M.k) (v w : T) :
    ∃ L : H →L[ℝ] ℝ, L (A (M.travel v (M.point w))) = 0 ∧
    ∀ z, HasDerivAt (fun t : ℝ => q.centered f v (w+t • z))
      (L (M.travel v (fderiv ℝ M.point w z))) 0 := by
  let x := q.move (M.travel v) (q.exp w)
  obtain ⟨L,hl⟩ := h.variation x
  have he : q.b x = M.travel v (M.point w) := by unfold x;rw [q.action (M.travel_mem v),q.image]
  refine ⟨L,?_,?_⟩
  · have hd := hl (fun t => q.move (flow A t) x) (A (q.b x)) (by rw [start,q.move_one])
      (by
        simp only [Function.comp_def,q.action (M.K_path ha _).1]
        simpa using! (init A).clm_apply (hasDerivAt_const (0:ℝ) (q.b x)))
    rw [← he]
    exact hd.unique ((hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => h.fixed _ ha t _))
  intro z
  refine hl (fun t => q.move (M.travel v) (q.exp (w + t • z))) _ (by simp [x]) ?_
  simp only [Function.comp_def,q.action (M.travel_mem v),q.image]
  exact (M.travel v).hasFDerivAt.comp_hasDerivAt _ (M.point_line w z)
end Orbit
end SymmetricPair
end
end PolarHeat
