/-
The Levi-Civita connection in coordinates via the full polarized Koszul identity.
-/
import PolarHeat.KoszulChange

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

set_option synthInstance.maxHeartbeats 140000

def koszul (D : E →L[ℝ] Form E) (v w : E) : E →L[ℝ] ℝ :=
  (1/2:ℝ) • (D v w + D w v - (D.flip v).flip w)

def symbols (g : E → Form E) (x v w : E) :=
  (g x).inverse (koszul (fderiv ℝ g x) v w)

lemma pairing (D : E →L[ℝ] Form E) (v w u : E) :
    koszul D v w u = (D v w u + D w v u - D u v w)/2 := by
  simp only [koszul,_root_.smul_apply,_root_.sub_apply,_root_.add_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

lemma diagonal (v : E) : symbols g x v v = -acceleration g (x,v) := by
  rw [symbols,acceleration,← map_neg]
  congr 1
  ext u
  rw [pairing,correction,force]
  simp only [_root_.smul_apply,_root_.neg_apply,_root_.sub_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

theorem identity [FiniteDimensional ℝ E] (p : Positive (g x)) (v w u : E) :
    g x (symbols g x v w) u =
      (fderiv ℝ g x v w u + fderiv ℝ g x w v u - fderiv ℝ g x u v w)/2 := by
  rw [symbols,← pairing]
  exact DFunLike.congr_fun (DFunLike.congr_fun p.invertible.self_comp_inverse _) _

end Tensor
end
end PolarHeat.Geometry
