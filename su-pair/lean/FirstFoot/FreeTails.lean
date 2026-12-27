/-
The centered CDF is absolutely summable by the period law for the tilted mean.
-/
import FirstFoot.FreeMinor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pinning.Window

open IntegerLaw Laurent RayCount Contour Sampling

variable {m n r : ℕ} {T a b : ℝ} (w : Window m n r T)

variable (A : Deformation w.P) (hw : w.minor A.B b)

include hw

theorem by_site (j : ℤ) :
    HasSum (fun i => weight w.X w.c A.B i * tiltTerm w.Y (w.X i) j)
      ((stepOne j-w.pin A.B j)-w.eta (b/w.scale)*(stepOne j-w.vacant j)) := by
  have he := ((w.mass A hw).mul_right (stepOne j)).sub (w.cdf A hw j)
  rw [show (stepOne j-w.pin A.B j)-w.eta (b/w.scale)*(stepOne j-w.vacant j) =
    (1-w.eta (b/w.scale))*stepOne j-(w.pin A.B j-w.eta (b/w.scale)*w.vacant j) by ring]
  exact he.congr_fun fun i => by rw [← vacancy_eq,mul_sub]

theorem integrable_tilts :
    Summable fun i => weight w.X w.c A.B i * (w.hy.bits w.ht (w.X i)).mean := by
  refine Pinning.weighted w.hx w.ht w.hi (w.relation A hw).test (b := m) (fun i => ?_)
  rw [w.hx.shift]
  exact mean_period (w.hy.summable_odds w.ht) w.hy _

theorem integrable : Summable (CDF.residual (w.pin A.B)) := by
  have hs := tilt_family w.hy w.ht (w.mass A hw).summable (w.integrable_tilts A hw)
  unfold Laurent.Family at hs
  have hv := w.vacancy_sum.summable.mul_left (w.eta (b/w.scale))
  refine (hs.prod_symm.prod.add hv).congr fun j => ?_
  exact (congrArg (· + w.eta (b/w.scale)*(stepOne j-w.vacant j))
    (w.by_site A hw j).tsum_eq).trans (sub_add_cancel _ _)

end Pinning.Window

end
end HeatKernel.FirstFoot
