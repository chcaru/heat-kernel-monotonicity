/-
The law defined by the differentiated Gaussian tail, with the original lower-row labels.
-/
import FirstFoot.IndexedCDF
import FirstFoot.ZeroFinal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian

variable {m p : ℕ} {D T : ℝ} {ht : 0 < T} {q : IntegerLaw}

/-- The coefficient exponent is p+1. The integer indexing the CDF is never recentered. -/
def LawFrom (m p : ℕ) (ht : 0 < T) (D : ℝ) (q : IntegerLaw) : Prop :=
  ∃ Y, Lower m T Y ∧ ∀ i, HasDerivAt (tailFrom m p ht D (Y i)) (-q.cdf i) 0

theorem lawFrom_first : LawFrom m 0 ht D q ↔ LawAt m ht D q := by
  simp only [LawFrom,LawAt,tailFrom_first]

theorem LawFrom.cdf (h : LawFrom m p ht D q) (hu : ∃! Y, Lower m T Y)
    {Y : ℤ → ℝ} (hy : Lower m T Y) (i : ℤ) :
    HasDerivAt (tailFrom m p ht D (Y i)) (-q.cdf i) 0 := by
  obtain ⟨X,hx,he⟩ := h
  rw [hu.unique hy hx]
  exact he i

theorem LawFrom.unique (h : LawFrom m p ht D q) (hu : ∃! Y, Lower m T Y)
    {r : IntegerLaw} (hr : LawFrom m p ht D r) : q = r := by
  obtain ⟨Y,hy,he⟩ := hr
  exact cdf_ext fun i => neg_injective ((h.cdf hu hy i).unique (he i))

theorem indexed_products (hm : 3 ≤ m) (d : EdgeTurn (m+1) (p+1)) (W : Trajectory (m+1))
    (hw : W.flatEnd) (h : ∀ r : ℕ, r ≤ 2 → Good m r d.val) (ht : 0 < T) :
    ∃ q : IntegerLaw, LawFrom m p ht d.val q ∧ q.Full ∧ q.mean < (p:ℝ)+1 := by
  obtain ⟨Y,X,Z,hy,hx,hz⟩ := products_at d h hm
  obtain ⟨q,hq,hf,he⟩ := (Terminal.data hm d hy hx hz).indexed_cdf W hw ht
  exact ⟨q,⟨Y.X T,lower_of_product (by omega) (h 0 (by decide)) hy ht,hq⟩,hf,he⟩

end ThetaRows

end
end HeatKernel.FirstFoot
