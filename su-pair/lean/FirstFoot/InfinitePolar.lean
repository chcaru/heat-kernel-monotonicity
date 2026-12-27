/-
Positive radius in an infinite product. No choice of logarithmic branch is needed.
-/
import FirstFoot.Polar
import FirstFoot.TransformLimit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {f : ℕ → IntegerLaw} {θ A : ℝ} {a r : ℕ → ℝ}

theorem partial_polar (h : ∀ i, (f i).Polar θ (r i) (a i)) (n : ℕ) :
    (partialLaw f n).Polar θ (∏ i ∈ range n, r i) (∑ i ∈ range n, a i) := by
  induction n with
  | zero => simpa [partialLaw] using Polar.point θ
  | succ n ih =>
    rw [prod_range_succ,sum_range_succ,partialLaw]
    exact ih.plus (h n)

theorem Active.faces (h : Active f) (hf : ∀ i, (f i).Faces θ (a i))
    (hs : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A)) : h.law.Faces θ A := by
  choose r hr using hf
  have hm : Summable (fun i => 1-r i) :=
    Summable.of_nonneg_of_le (fun i => sub_nonneg.mpr (hr i).radius_le)
      (fun i => (hr i).loss) (h.cost.mul_left 2)
  obtain ⟨R,hR,hp⟩ := positive_product (fun i => (hr i).pos) hm
  refine ⟨R,hR,?_,?_⟩
  · exact tendsto_nhds_unique (h.conv.cosine θ)
      ((hp.mul ((continuous_cos.tendsto A).comp hs)).congr fun n => (partial_polar hr n).re.symm)
  exact tendsto_nhds_unique (h.conv.sine θ)
    ((hp.mul ((continuous_sin.tendsto A).comp hs)).congr fun n => (partial_polar hr n).im.symm)

theorem Active.positive_transform (h : Active f)
    (he : ∀ i, (f i).Faces θ 0) : 0 < h.law.evenPart θ := by
  obtain ⟨r,hr⟩ := h.faces (a := fun _ => 0) (A := 0) he (by simp)
  rw [hr.re,cos_zero,mul_one]
  exact hr.pos

end IntegerLaw

end
end HeatKernel.FirstFoot
