/-
Identify the logarithmic derivative on an actual angular line with the quotient of the two flat values.
-/
import PolarHeat.GrassmannAllScales
import PolarHeat.FlatKernelFacts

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

theorem log_angular_line [CompactSpace W] {r : ℝ} (a : Framed r P) (j : Canonical H)
    (x d : plane s) {t : ℝ} (ht : 0 < t) (hs : 0 < s) :
    let U := fun w : plane s => H t (P (angles 0)) (P (angles w))
    deriv (fun u : ℝ => log (U (x+u • d))) 0 = fderiv ℝ U x d / U x := by
  intro U
  obtain ⟨G,h⟩ := occurs hs
  have e : U = G (8*r*t) := funext ((h.angular a j).1 t ht)
  obtain ⟨Y,_,_,_,q,_,_,μ,K,m,_,_,_,_,k,_,_,rfl⟩ := h
  have fact := q.flat_facts m k _ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) a.positive) ht)
  have hu : DifferentiableAt ℝ U x := by
    rw [e]
    exact fact.1.differentiable (by decide) x
  have hp : 0 < U x := by rw [e]; exact fact.2.2 x
  have hz : HasDerivAt (fun u : ℝ => x+u • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)
  have hv : HasDerivAt (fun u : ℝ => U (x+u • d)) (fderiv ℝ U x d) 0 := by
    have hd : DifferentiableAt ℝ U (x+(0:ℝ) • d) := by simpa using hu
    simpa using! hd.hasFDerivAt.comp_hasDerivAt 0 hz
  simpa using (hv.log (by simpa using hp.ne')).deriv

end Flat

end
end PolarHeat.ThreePlane
