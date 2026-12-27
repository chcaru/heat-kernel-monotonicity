/-
Summing the individual estimates by layers yields the extended comparison.
-/
import FirstFoot.LayerPair

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open Layers BlockCost

variable {n h i k : ℕ} {edge : ℕ} (m : Motion n edge) {T x : ℝ} {g : ℤ → ℝ} {K : ℝ → ℝ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T)
variable (hg : Field signedBose (m.X T) (correction g)) (hq : RatioKernel T K)
    (hx : x ≤ m.X T h)
include hh ht hg hq hx

theorem layer_result
    (hR : m.X T (↑(n-1:ℕ))-x ≤ T) (hL : x-m.X T 0 ≤ T) :
    0 ≤ ∑ i ∈ range n, K (m.X T i-x)*m.residual T g i := by
  let X := m.X T
  let A := fun k : ℕ => K (X k-x)
  have hr := m.row T ht
  have hq' {i j : ℕ} (hi : h ≤ i) (hj : i ≤ j) (hn : j < n) : A j ≤ A i := by
    have hs : 0 ≤ X i-x := sub_nonneg.mpr (hx.trans (hr.strict.monotone (by omega)))
    have he : X i-x ≤ X j-x := sub_le_sub (hr.strict.monotone (by omega)) le_rfl
    have hu : X j-x ≤ T :=
      (sub_le_sub (hr.strict.monotone (show (j:ℤ) ≤ ↑(n-1:ℕ) by omega)) le_rfl).trans hR
    exact hq.decreasing ⟨hs,he.trans hu⟩ ⟨hs.trans he,hu⟩ he
  refine enough (A := A) m.degree hh (m.signs ht hg)
    (hq' (by unfold mirror; omega) (by unfold mirror; omega) (by have := m.degree; omega))
    (hq' le_rfl (by unfold mirror; omega) (by unfold mirror; omega))
    (m.residual_nonneg ht hg (by omega)) ?_
  refine redistribute (Z := z n X) (P := fun k => charge (nu n k) (z n X k))
    ?_ (fun k hk => m.layer_scalar hh ht hg hk) ?_
  · exact fun k hk => mul_nonneg (sub_nonneg.mpr (hq'
      (by unfold mirror; omega) (by unfold mirror; omega) (by unfold mirror; omega)))
      (m.layer_mass hh ht hg hk)
  intro i hi
  have hu := hr.strict.monotone (show (↑(mirror n i):ℤ) ≤ ↑(n-1:ℕ) by unfold mirror; omega)
  have hv := hr.strict.monotone (show 0 ≤ (i:ℤ) by omega)
  have hw := hr.strict.monotone (show (i:ℤ) ≤ ↑(n-1:ℕ) by omega)
  exact m.layer_pair hh ht hg hq hx hi ((sub_le_sub hu le_rfl).trans hR)
    (abs_le.mpr ⟨by linarith only [hR,hw],by linarith only [hv,hL]⟩)

end Motion

end
end HeatKernel.FirstFoot
