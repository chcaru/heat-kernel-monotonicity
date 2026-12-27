/-
The nonalternating determinant uses a centered frequency window with no tied endpoints.
-/
import FirstFoot.MixedProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {n : ℕ} {t : ℝ} {f : Heat n} {a : DualHeat.Sites n}

def Matches (f : Heat n) (a : DualHeat.Sites n) :=
  ∀ t x k j, f.p t x k j = column (n-1) (a.y j) t x (a.r j) k

def ordinary (a : DualHeat.Sites n) (t v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => dual (n-1) (a.r j) (consecutive n i) (a.y j) t v

theorem ordinary_column (n r : ℕ) (ht : 0 < t) (y v : ℝ) (i : Fin n) :
    ∑ j, tri n t v i j * (column (n-1) y t (2*t*v) r (consecutive n j):ℂ) =
      dual (n-1) r (consecutive n i) y t v := by
  let g (k : ℕ) := change t v (consecutive n i) k * column (n-1) y t (2*t*v) r k
  change ∑ j, g (consecutive n j) = _
  rw [reverse_sum_c,relation _ _ _ ht]
  symm
  apply sum_subset (range_mono (by unfold consecutive; omega))
  intro j _ hj
  rw [mem_range] at hj
  simp [change,Nat.choose_eq_zero_of_lt (show consecutive n i < j by omega)]

theorem ordinary_det (hf : Matches f a) (ht : 0 < t) (v : ℝ) :
    (ordinary a t v).det = (scale n t v : ℂ) * (f.eval t (2*t*v):ℂ) := by
  let A := Matrix.of (f.p t (2*t*v) ∘ consecutive n)
  have he : ordinary a t v = tri n t v * Complex.ofRealHom.mapMatrix A := by
    ext i j
    rw [Matrix.mul_apply,ordinary,Matrix.of_apply]
    refine (ordinary_column n (a.r j) ht (a.y j) v i).symm.trans ?_
    apply sum_congr rfl
    intro k _
    change _ = _ * (f.p t (2*t*v) (consecutive n k) j:ℂ)
    rw [hf]
  rw [he,Matrix.det_mul,← RingHom.map_det,tri_det]
  rfl

end SlopeLimit

end
end HeatKernel.FirstFoot
