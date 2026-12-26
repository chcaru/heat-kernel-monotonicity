/-
The unknown determinant factor cancels between any two interior turns.
-/
import FirstFoot.SliceProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j : ℕ} {a b t y : ℝ}

def normalize (d j : ℕ) (t : ℝ) := factor d j t *
  exp (t*j*tilt d j 0 t - t*j^2/((d+j:ℕ):ℝ))

theorem normalized (hm : 0 < d+j) (t y : ℝ) :
    normalize d j t * Mixed.indexedCorrected (d+j) j t y =
      term d j y t j / sin (π*y)^(d+j) := by
  rw [normalize,condensed j hm,term,Sharp.mass,Int.cast_natCast,← mul_div_assoc,
    ← mul_assoc,mul_assoc (factor _ _ _),← exp_add]
  rw [mul_assoc (factor d j t),show
    t*j*tilt d j 0 t-t*j^2/((d+j:ℕ):ℝ)+(t*y^2+t*j^2/((d+j:ℕ):ℝ)) =
      (y^2+(j:ℝ)*tilt d j 0 t)*t by ring]

theorem normalized_limit (hm : 0 < d+j) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => normalize d j t * Mixed.indexedCorrected (d+j) j t y)
      atTop (𝓝 (model (d+j) j y)) := by
  simp_rw [normalized hm]
  rw [model,Nat.add_sub_cancel]
  exact (term_limit hm hy hu).div_const _

theorem end_ratio (hm : 0 < m) (hj : j ≤ m) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun t => Mixed.indexedCorrected m j t b / Mixed.indexedCorrected m j t a)
      atTop (𝓝 (model m j b / model m j a)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have he := normalized_limit hm ha ha'
  have hn := (model_pos (d+j) j ha ha').ne'
  apply ((normalized_limit hm hb hb').div he hn).congr'
  filter_upwards [he.eventually_ne hn] with t ht
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul ht)

end SliceLimit

end
end HeatKernel.FirstFoot
