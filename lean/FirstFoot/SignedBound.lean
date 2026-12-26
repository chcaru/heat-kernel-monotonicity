/-
A time-slice derivative needs only a local majorant for the signed integral.
-/
import FirstFoot.OpenSign

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

variable {t : ℝ} {f g : ℝ → ℝ}

def BoundedAt (f : ℝ → ℝ) (t : ℝ) := ∃ C : ℝ, ∀ᶠ u in 𝓝 t, |f u| ≤ C

theorem bounded (hc : ContinuousAt f t) : BoundedAt f t := by
  refine ⟨|f t|+1,?_⟩
  filter_upwards [hc.abs.eventually (gt_mem_nhds (lt_add_one |f t|))] with u hu
  exact hu.le

theorem BoundedAt.mul (hf : BoundedAt f t) (hg : BoundedAt g t) :
    BoundedAt (fun u => f u * g u) t := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C*D,?_⟩
  filter_upwards [hC,hD] with u hu hv
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem BoundedAt.sub (hf : BoundedAt f t) (hg : BoundedAt g t) :
    BoundedAt (fun u => f u - g u) t := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with u hu hv
  exact (abs_sub _ _).trans (add_le_add hu hv)

theorem BoundedAt.congr (hf : BoundedAt f t) (h : ∀ᶠ u in 𝓝 t, g u = f u) :
    BoundedAt g t := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C,?_⟩
  filter_upwards [h,hC] with u hu hv
  rwa [hu]

end SignedChange

end
end HeatKernel.FirstFoot
