/-
Exact deficit formula with the nonnegative residual sum in its original indexing.
-/
import FirstFoot.SlidePositive

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open MeasureTheory
variable {n p : ℕ} (m : Motion n (p+1)) {T : ℝ} {g d h : ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}
    {L H V η : ℝ}

variable (ht : 0 < T) (hg : Field signedBose (m.localX T) (correction g))
    (hd : ∀ i, m.localV T i/2 = g i + m.turn.val - h i)
    (hmix : HasSum (fun i => d i * (h i-1)) (L-1-η*H))
    (hreg : HasSum (fun i => d i * (g i-1)) (-η/2 * (H+V)))
    (htot : HasSum d (1-η))
    (ha : ArcWeights (m.localX T) d μ x θ)
    (hx : ∀ᵐ z ∂μ, m.leftEnd T ≤ x z ∧ x z ≤ m.localX T 1)
include ht hg hd hmix hreg htot ha hx

theorem exact_split :
    ∃ c : ℝ, 0 ≤ c ∧ HasSum (fun i => d i * m.siteCost T g i) c ∧
      1-L = η/(2*n)*(((n:ℝ)-1)*V-((n:ℝ)+1)*H)+c+(1-η)*m.splitCost := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := m.degree; omega)
  obtain ⟨c,hc,hs⟩ := m.weighted_cost ht hg ha htot.summable hx
  have he := ((hreg.mul_left (((n:ℝ)-1)/n)).sub hs).sub (htot.mul_right m.splitCost)
  have hk := hmix.unique (he.congr_fun (fun i => by
    rw [m.local_adjacent ht hg hd i]
    ring))
  refine ⟨c,hc,hs,?_⟩
  have heq : ((n:ℝ)-1)/n * (-η/2*(H+V)) - c - (1-η)*m.splitCost =
      -η*H - (η/(2*n)*(((n:ℝ)-1)*V-((n:ℝ)+1)*H)+c+(1-η)*m.splitCost) := by
    field_simp
    ring
  linarith only [hk,heq]

theorem local_mean (hη : 0 < η) (hH : H < 0) (hV : 0 < V) : L < 1 := by
  obtain ⟨c,hc,_,he⟩ := m.exact_split ht hg hd hmix hreg htot ha hx
  have hn : (4:ℝ) ≤ n := by exact_mod_cast m.degree
  have hp : (0:ℝ) < n-1 := by linarith
  have hh := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < n+1) hH
  apply sub_pos.mp
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (by positivity)
      (sub_pos.mpr (hh.trans (mul_pos hp hV)))) hc)
    (mul_nonneg (htot.nonneg ha.nonneg) m.splitCost_nonneg)

end Motion

end
end HeatKernel.FirstFoot
