/-
The probability heat kernel in the angular scale r, and its exact good-time comparison with the constructed cover.
-/
import PolarHeat.GrassmannSimilarity
import PolarHeat.GrassmannFrameProfile

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open Riemann MeasureTheory
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {Y Z : Type} [MetricSpace Y] [ChartedSpace (odd s) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)]

variable {W : Type} [MetricSpace W] {P : Ordered s → W}
    {G : ℝ → plane s → ℝ} {H : ℝ → W → W → ℝ}

theorem Occurs.angular [CompactSpace W] {r : ℝ} (h : Occurs s G)
    (a : Framed r P) (j : Canonical H) :
    (∀ t, 0 < t → ∀ x, H t (P (angles 0)) (P (angles x)) = G (8*r*t) x) ∧
      {t | Good H t}.Finite ∧ FixedRise H := by
  obtain ⟨Y,_,_,_,q,_,_,μ,K,m,_,_,_,o,k,f,z,rfl⟩ := h
  obtain ⟨Q,b,l⟩ := coordinates o
  haveI := m.compact
  obtain ⟨e,i,g⟩ := a.similarity b
  obtain ⟨u,v,_,w⟩ := i.compare j (m.canonical k)
  have p : √(r/(1/8)) ^ 2 = 8*r := by
    rw [Real.sq_sqrt (div_nonneg a.positive.le b.positive.le)]
    ring
  refine ⟨fun t ht x => ?_,?_,w.mpr z⟩
  · rw [u t ht,g,g,l,l,map_zero,p]
  have n : Function.Injective (fun t : ℝ => √(r/(1/8))^2*t) :=
    mul_right_injective₀ (pow_ne_zero _ i.pos.ne')
  exact (f.preimage n.injOn).subset (fun t ht => (v t ht.1).mp ht)

end Flat

end
end PolarHeat.ThreePlane
