/-
Reversing the sign of a root gives the same internal sum read back from the other endpoint.
-/
import PolarHeat.StringDominance

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable {g : V → ℝ}

lemma reverse_row (ha : ∃ k : ℤ, height a v = k) :
    row (-a) v g = row a (reflect a v) g := by
  have he : height (-a) v = height a (reflect a v) := by
    rw [reflect_height,height_eq,height_eq,norm_neg,inner_neg_right]
    ring
  have hs : steps a (reflect a v) = steps (-a) v := by rw [steps,steps,he]
  let d := steps (-a) v
  rw [row,row,hs,← sum_range_reflect (fun j => g (step a (reflect a v) j))]
  refine sum_congr rfl fun j hj => congrArg g ?_
  have h : j < d := mem_range.mp hj
  have hp : 0 < height (-a) v := lt_trans (by positivity) (inside_height h)
  obtain ⟨k,hk⟩ := ha
  have hn : height (-a) v = ((-k : ℤ) : ℝ) := by rw [he,reflect_height,hk,Int.cast_neg]
  have hk' : 0 < -k := by exact_mod_cast hn ▸ hp
  have hd : height (-a) v = (d:ℝ)+1 := by
    have e : height (-a) v = (((-k-1).toNat:ℕ):ℝ)+1 := by
      rw [hn,← Int.cast_one (R := ℝ),← Int.cast_natCast,← Int.cast_add]
      congr 1
      omega
    exact e.trans (by rw [show d = _ from steps_of_height e])
  have ej : ((d-1-j:ℕ) : ℝ) + j + 1 = d := by
    exact_mod_cast (show d - 1 - j + j + 1 = d by omega)
  rw [he,reflect_height] at hd
  change step (-a) v j = step a (reflect a v) (d-1-j)
  rw [step,step,reflect_eq,smul_neg,sub_neg_eq_add,sub_sub,← add_smul,
    show height a v + (↑(d-1-j:ℕ)+1) = -((j:ℝ)+1) by linarith,neg_smul,sub_neg_eq_add]

lemma mapped_row (U : V ≃ₗᵢ[ℝ] V) (a v : V) (g : V → ℝ) :
    row a v (g ∘ U) = row (U a) (U v) g := by
  have he : height (U a) (U v) = height a v := by
    rw [height_eq,height_eq,U.inner_map_map,U.norm_map]
  simp only [row,steps,he,Function.comp_apply,step,map_sub,map_smul]

end
end PolarHeat.Harmonic
