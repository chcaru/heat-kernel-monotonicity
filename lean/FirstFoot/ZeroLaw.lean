/-
The determinant prescription determines a unique probability law.
-/
import FirstFoot.ZeroLower

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {y T : ℝ} {ht : 0 < T} {p q : IntegerLaw}

/-- The pinned CDF at an arbitrary turn D on the first inner edge. -/
def LawAt (m : ℕ) (ht : 0 < T) (D : ℝ) (p : IntegerLaw) :=
  ∃ Y, Lower m T Y ∧ ∀ j, HasDerivAt (Gaussian.tauAt m ht D (Y j)) (-p.cdf j) 0

def FirstLaw (m : ℕ) (ht : 0 < T) (p : IntegerLaw) :=
  LawAt m ht (foot (m+1)) p

theorem cdf_diff (p : IntegerLaw) (i : ℤ) : p.cdf i - p.cdf (i-1) = p.mass i := by
  have hs (k : ℤ) : HasSum (fun j => if j ≤ k then p.mass j else 0) (p.cdf k) := by
    apply Summable.hasSum
    exact (p.probability.summable.indicator (Set.Iic k)).congr fun j => by
      simp [Set.indicator,Set.mem_Iic]
  apply ((hs i).sub (hs (i-1))).unique
  refine (hasSum_ite_eq i (p.mass i)).congr_fun fun j => ?_
  split_ifs <;> first | omega | simp_all only [sub_zero,sub_self]

theorem cdf_ext (h : ∀ j, p.cdf j = q.cdf j) : p = q := by
  have he : p.mass = q.mass := by
    funext i
    rw [← cdf_diff,← cdf_diff,h,h]
  cases p
  cases q
  congr

theorem LawAt.unique {D : ℝ} (h : Good m 0 y) (hm : 0 < m)
    (hp : LawAt m ht D p) (hq : LawAt m ht D q) : p = q := by
  obtain ⟨X,hx,hp⟩ := hp
  obtain ⟨Y,hy,hq⟩ := hq
  have he := ((lower_iff (ht := ht) h hm).mp hx).unique ((lower_iff h hm).mp hy)
  subst Y
  exact cdf_ext fun i => neg_injective ((hp i).unique (hq i))

theorem FirstLaw.unique (h : Good m 0 y) (hm : 0 < m)
    (hp : FirstLaw m ht p) (hq : FirstLaw m ht q) : p = q :=
  LawAt.unique h hm hp hq

end ThetaRows

end
end HeatKernel.FirstFoot
