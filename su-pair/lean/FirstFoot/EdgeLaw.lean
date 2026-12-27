/-
The law from Section 1 in the printed indices, for all admissible normalizations.
-/
import FirstFoot.EdgeScale

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t : ℝ} {A : ℝ → Coeff} {p : IntegerLaw}

def PaperLawAt (m : ℕ) (t D : ℝ) (A : ℝ → Coeff) (p : IntegerLaw) :=
  ∃ Y, Lower m t Y ∧ ∀ j, HasDerivAt (fun y => tail (A y) (Y j)) (-p.cdf j) D

variable {D : ℝ}

theorem paperLawAt_iff (hm : 3 ≤ m) (ht : 0 < t) (hD : D ∈ Set.Ioo (0:ℝ) 1)
    (ha : Represents m t A) :
    PaperLawAt m t D A p ↔ LawAt m ht D p := by
  simp only [PaperLawAt,LawAt,tail_derivative_at hm ht hD ha]

theorem PaperLawAt.cdf (hm : 3 ≤ m) (ht : 0 < t) {Y : ℤ → ℝ} (hY : Lower m t Y)
    (hp : PaperLawAt m t D A p) (j : ℤ) :
    HasDerivAt (fun y => tail (A y) (Y j)) (-p.cdf j) D := by
  obtain ⟨U,hu,h⟩ := hp
  rw [(lower_exists_unique (by omega : 0 < m) ht).unique hY hu]
  exact h j

theorem PaperLawAt.unique (hm : 3 ≤ m) (ht : 0 < t) {q : IntegerLaw}
    (hp : PaperLawAt m t D A p) (hq : PaperLawAt m t D A q) : p = q := by
  obtain ⟨U,hu,_⟩ := lower_exists_unique (by omega : 0 < m) ht
  exact cdf_ext fun i => neg_injective ((hp.cdf hm ht hu i).unique (hq.cdf hm ht hu i))

def Law (m : ℕ) (t : ℝ) (A : ℝ → Coeff) (p : IntegerLaw) :=
  PaperLawAt m t (1/(m:ℝ)) A p

theorem law_iff (hm : 3 ≤ m) (ht : 0 < t) (ha : Represents m t A) :
    Law m t A p ↔ FirstLaw m ht p := by
  rw [Law,← foot_eq]
  exact paperLawAt_iff hm ht (Terminal.foot_range hm) ha

theorem Law.cdf (hm : 3 ≤ m) (ht : 0 < t) {Y : ℤ → ℝ} (hY : Lower m t Y)
    (hp : Law m t A p) (j : ℤ) :
    HasDerivAt (fun y => tail (A y) (Y j)) (-p.cdf j) (1/(m:ℝ)) :=
  PaperLawAt.cdf hm ht hY hp j

theorem Law.unique (hm : 3 ≤ m) (ht : 0 < t) {q : IntegerLaw}
    (hp : Law m t A p) (hq : Law m t A q) : p = q :=
  PaperLawAt.unique hm ht hp hq

theorem Represents.of_expansion (hn : ∀ y, 0 < y → y < 1 → IsCoeff m t y (A y))
    (ht : 0 < t) : Represents m t A := by
  intro y hy hu
  exact ⟨1,one_ne_zero,((hn y hy hu).unique (coeff_spec m ht y)).trans (one_smul _ _).symm⟩

end Edge

end
end HeatKernel.FirstFoot
