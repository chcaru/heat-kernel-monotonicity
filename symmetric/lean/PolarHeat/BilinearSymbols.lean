/-
The Levi-Civita coefficients as a field of continuous bilinear maps.
-/
import PolarHeat.ChristoffelMap

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def coefficients (g : E → Form E) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (symbols g x)
      (by
        intro u v w
        unfold symbols
        rw [← map_add]
        congr 1
        ext z
        simp only [pairing,map_add,_root_.add_apply]
        ring)
      (by
        intro a u v
        unfold symbols
        rw [← map_smul]
        congr 1
        ext z
        simp only [pairing,map_smul,_root_.smul_apply,smul_eq_mul]
        ring)
      (by
        intro u v w
        unfold symbols
        rw [← map_add]
        congr 1
        ext z
        simp only [pairing,map_add,_root_.add_apply]
        ring)
      (by
        intro a u v
        unfold symbols
        rw [← map_smul]
        congr 1
        ext z
        simp only [pairing,map_smul,_root_.smul_apply,smul_eq_mul]
        ring)))

lemma coefficients_apply (g : E → Form E) (x u v : E) :
    coefficients g x u v = symbols g x u v := rfl

end Geometry.Tensor
end
end PolarHeat
