/-
Poisson transformation of the full determinant with a strictly positive scalar.
-/
import FirstFoot.DualSites

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ} {t : ℝ} {f : Heat n} {a : Sites n}

def spectrum (a : Sites n) (t v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => dual n (a.r j) (consecutive n i) (a.y j) t v

theorem tri_column (n r : ℕ) (ht : 0 < t) (y v : ℝ) (i : Fin n) :
    ∑ j, tri n t v i j * (column n y t (2*t*v) r (consecutive n j):ℂ) =
      dual n r (consecutive n i) y t v := by
  let g (k : ℕ) := change t v (consecutive n i) k * column n y t (2*t*v) r k
  change ∑ j, g (consecutive n j) = _
  rw [reverse_sum_c,relation _ _ _ ht]
  symm
  apply sum_subset (range_mono (by unfold consecutive; omega))
  intro j _ hj
  rw [mem_range] at hj
  simp [change,Nat.choose_eq_zero_of_lt (show consecutive n i < j by omega)]

theorem determinant (hf : Fits f a) (ht : 0 < t) (v : ℝ) :
    (spectrum a t v).det = (scale n t v : ℂ) * (f.eval t (2*t*v):ℂ) := by
  let A := Matrix.of (f.p t (2*t*v) ∘ consecutive n)
  have he : spectrum a t v = tri n t v * Complex.ofRealHom.mapMatrix A := by
    ext i j
    rw [Matrix.mul_apply,spectrum,Matrix.of_apply]
    refine (tri_column n (a.r j) ht (a.y j) v i).symm.trans ?_
    apply sum_congr rfl
    intro k _
    change _ = _ * (f.p t (2*t*v) (consecutive n k) j:ℂ)
    rw [hf]
  rw [he,Matrix.det_mul,← RingHom.map_det,tri_det]
  rfl

end DualHeat

end
end HeatKernel.FirstFoot
