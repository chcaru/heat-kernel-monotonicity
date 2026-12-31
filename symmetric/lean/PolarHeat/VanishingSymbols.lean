/-
Polarizing the first radial derivative yields the vanishing of the Christoffel symbols at the origin.
-/
import PolarHeat.MetricLineDerivatives

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H}

open Geometry

variable {g : T → Form T} (r : Radial M g)

include r

theorem first (u v w : T) : fderiv ℝ g 0 u v w = 0 := by
  have hd (v : T) : fderiv ℝ g 0 u v v = 0 := by
    simpa only [zero_smul] using (along g r.smooth u v v 0).unique (r.jet u v).2.1
  have he : fderiv ℝ g 0 u v w = fderiv ℝ g 0 u w v := by
    have ha := along g r.smooth u v w 0
    rw [show (fun s : ℝ => g (s • u) v w) = fun s : ℝ => g (s • u) w v from
      funext fun _ => r.symm _ _ _] at ha
    simpa only [zero_smul] using ha.unique (along g r.smooth u w v 0)
  have h := hd (v+w)
  simp only [map_add,_root_.add_apply,hd,he,zero_add,add_zero] at h
  linarith only [h,he]

theorem positive : Positive (g 0) := by
  rw [r.origin]
  exact ⟨fun u v => real_inner_comm v u,fun _ hv => real_inner_self_pos.mpr hv⟩

theorem symbols_zero [FiniteDimensional ℝ T] (v w : T) : Tensor.symbols g 0 v w = 0 := by
  apply (positive r).invertible.injective
  ext u
  rw [map_zero,Tensor.identity (positive r),first r,first r,first r]
  simp

end NormalCurvature
end
end PolarHeat
