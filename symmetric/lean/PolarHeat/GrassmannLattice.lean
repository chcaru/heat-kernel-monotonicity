/-
The periods of the rotated oriented plane are exactly the even-sum lattice used for B3.
-/
import PolarHeat.GrassmannPeriods
import PolarHeat.SignedWeights
import PolarHeat.SignedDuality

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open ClassicalType PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Fin (2+1) → V} {r : ℝ} {v w : V}

theorem periods (h : Chart r f) :
    Same (axes (entry r f v)) (axes (entry r f w)) ↔ v - w ∈ even f := by
  rw [aligned_iff,h.even_iff]
  have he (i) : entry r f (v-w) i = entry r f v i - entry r f w i := inner_sub_right _ _ _
  simp_rw [he]
  apply and_congr_left'
  constructor
  · exact fun e => h.cube_of fun i => he i ▸ e.integer i
  intro hv i
  have hs : integerOn (cube f) (rescale r (f i)) := on_cube.mpr fun j => by
    rw [h.dual]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  obtain ⟨b,hb⟩ := hs _ hv
  change entry r f (v-w) i = _ at hb
  rw [← he,hb,mul_comm,Real.sin_int_mul_pi]

end
end PolarHeat.Grassmann
