/-
Strip every cluster in increasing derivative order.
-/
import FirstFoot.LatStrip

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {r : Orders n} {u : Vec n}

def stripped (σ : ℕ) (r : Orders n) (u : Vec n) (t x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => pureColumn σ (u j) t x (r j) (consecutive n i)

theorem strip_all (σ : ℕ) (hc : Complete r u) (t x : ℝ) (S : Finset (Fin n)) :
    det (partialRows σ r u t x S) = (moments σ r u t x).det := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · subst S
      rw [← Matrix.det_transpose]
      have h : partialRows σ r u t x ∅ = Radial.swap (moments σ r u t x) := by
        funext i j
        simp [partialRows,Radial.swap,moments]
      rw [h]
      rfl
    obtain ⟨i,hi,hm⟩ := exists_min_image S r hs
    rw [strip_one σ hc t x S i hi hm,ih _ (erase_ssubset hi)]

theorem strip (σ : ℕ) (hc : Complete r u) (t x : ℝ) :
    (moments σ r u t x).det = (stripped σ r u t x).det := by
  have he : partialRows σ r u t x univ = Radial.swap (stripped σ r u t x) := by
    funext i j
    simp [partialRows,Radial.swap,stripped]
  rw [← strip_all σ hc t x univ,he,Radial.swap_det]
  rfl

end Lattice

end
end HeatKernel.FirstFoot
