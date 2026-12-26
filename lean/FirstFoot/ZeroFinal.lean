/-
Cyclic sign tests for three determinants suffice for the full law.
-/
import FirstFoot.ZeroLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {T : ℝ}

def Three (m : ℕ) :=
  ∀ r : ℕ, r ≤ 2 → Good m r (foot (m+1))

theorem products_at {edge : ℕ} (D : EdgeTurn (m+1) edge) (h : ∀ r : ℕ, r ≤ 2 → Good m r D.val)
    (hm : 3 ≤ m) :
    ∃ Y : Jets.Path m, ∃ X : Jets.Path (m+1), ∃ Z : Jets.Path (m+2),
    Product Y m 0 (m+1) D.val ∧
    Product X m 1 m D.val ∧
    Product Z m 2 (m+1) D.val := by
  have hp := D.pos
  have hd : |2*D.val| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact D.half (by omega)
  obtain ⟨Y,hy⟩ := (h 0 (by decide)).product (by omega) (positive_common _ _ _)
  obtain ⟨X,hx⟩ := (h 1 (by decide)).product (by omega) (positive_one _ _ hp hd)
  obtain ⟨Z,hz⟩ := (h 2 (by decide)).product (by omega) (positive_two _ _ hp hd)
  exact ⟨Y,X,Z,hy,product_drop hx,product_drop hz⟩

theorem Three.products (h : Three m) (hm : 3 ≤ m) :
    ∃ Y : Jets.Path m, ∃ X : Jets.Path (m+1), ∃ Z : Jets.Path (m+2),
    Product Y m 0 (m+1) (foot (m+1)) ∧
    Product X m 1 m (foot (m+1)) ∧
    Product Z m 2 (m+1) (foot (m+1)) :=
  products_at (.projection (by omega)) h hm

theorem lower_of_product {y : ℝ} (hm : 0 < m) (h : Good m 0 y)
    {Y : Jets.Path m} (hy : Product Y m 0 (m+1) y) (ht : 0 < T) :
    Lower m T (Y.X T) := by
  apply (lower_iff (ht := ht) h hm).mpr
  obtain ⟨b,hb,he⟩ := hy T ht
  exact ⟨Y.row T ht,b,hb.ne',he⟩

end ThetaRows

end
end HeatKernel.FirstFoot
