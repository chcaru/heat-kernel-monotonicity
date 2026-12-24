/-
Pass both logarithmic identities through the bilateral product limit.
-/
import FirstFoot.JetLimit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

theorem window_tends {f : ℤ → ℝ} {a : ℝ} (h : HasSum f a) :
    Tendsto (window f) atTop (𝓝 a) :=
  (paired_series h).tendsto_sum_nat

theorem Limit.root {p : ℕ → ℤ → ℝ} {q : ℤ → ℝ} {u w : ℕ → ℝ} {a b : ℝ}
    (h : Limit p q) (hu : Tendsto u atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    (hr : ∀ᶠ n in atTop, (moments (p n)).Root (u n) (w n)) :
    (moments q).Root a b := by
  have h1 := h.diff.total_limit
  have h2 := h.diff.diff.total_limit
  have h3 := h.diff.diff.diff.total_limit
  have h4 := h.diff.diff.diff.diff.total_limit
  refine ⟨tendsto_nhds_unique_of_eventuallyEq h.total_limit tendsto_const_nhds ?_,
    tendsto_nhds_unique_of_eventuallyEq h2 ((hu.const_mul 2).mul h1) ?_,
    tendsto_nhds_unique_of_eventuallyEq h4 (((hu.const_mul 4).mul h3).sub
      ((((hu.pow 3).const_mul 8).add hw).mul h1)) ?_⟩
  · exact hr.mono fun _ hn => hn.1
  · exact hr.mono fun _ hn => hn.2.1
  · exact hr.mono fun _ hn => hn.2.2

theorem canonical_root {X g F : ℤ → ℝ} (h : Tails X) (hs : StrictMono X)
    (hg : Field signedBose X (correction g)) (hf : ForceLaw X F) (i : ℤ) :
    (alternating (h.law (X i))).Root (g i-1) (F i) :=
  (trunc_limit h (X i)).root (window_tends (value_sum hg i))
    (window_tends (f := weight X i) (hf i)) (trunc_root hs i)

end Jets

end
end HeatKernel.FirstFoot
