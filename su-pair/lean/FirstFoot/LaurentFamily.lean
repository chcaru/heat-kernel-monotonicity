/-
Absolute convergence for a family of constant-term tests.
-/
import FirstFoot.LaurentSites

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def Family (F : ℤ → ℤ → ℝ) := Summable fun z : ℤ × ℤ => F z.1 z.2

variable {F G : ℤ → ℤ → ℝ} {f g : ℤ → ℝ}

theorem Family.at_label (h : Family F) (i : ℤ) : Summable (F i) :=
  (show Summable _ from h).prod_factor i

theorem Family.at_index (h : Family F) (k : ℤ) : Summable fun i => F i k :=
  (show Summable _ from h).prod_symm.prod_factor k

theorem Family.right (h : Family F) (hg : Summable g) :
    Family (fun i => conv (F i) g) := by
  have hi : Function.Injective
      (fun z : (ℤ × ℤ) × ℤ => ((z.1.1,z.2),z.1.2-z.2)) := by
    rintro ⟨⟨i,j⟩,k⟩ ⟨⟨i',j'⟩,k'⟩ he
    simp at he
    obtain ⟨⟨rfl,rfl⟩,h⟩ := he
    simp only [Prod.mk.injEq,and_true,true_and]
    omega
  unfold Family at h
  exact ((sum_prod_abs h hg).comp_injective hi).prod

theorem Family.test (h : Family F) (hg : Summable g) : Summable fun i => ct (F i) g :=
  (h.right hg).at_index 0

theorem Family.test_pair (h : Family F) (h' : Family G) :
    Summable fun z : ℤ × ℤ => ct (F z.1) (G z.2) := by
  have hi : Function.Injective
      (fun z : (ℤ × ℤ) × ℤ => ((z.1.1,z.2),(z.1.2,0-z.2))) := by
    rintro ⟨⟨i,j⟩,k⟩ ⟨⟨i',j'⟩,k'⟩ he
    simp at he
    simp [he.1.1,he.1.2,he.2.1]
  unfold Family at h h'
  exact ((sum_prod_abs h h').comp_injective hi).prod

theorem Family.test_sum (h : Family F) (hf : Summable f)
    (hg : ∀ k, HasSum (fun j => F j k) (g k)) :
    HasSum (fun j => ct f (F j)) (ct f g) := by
  have hi : Function.Injective
      (fun z : ℤ × ℤ => (z.2,(z.1,0-z.2))) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    simp at he
    simp [he.1,he.2.1]
  unfold Family at h
  have hs := (sum_prod_abs hf h).comp_injective hi
  have he : ∑' j, ct f (F j) = ct f g := by
    rw [← show ∑' z : ℤ × ℤ, f z.2*F z.1 (0-z.2) = ∑' j, ct f (F j)
      from hs.tsum_prod]
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
    refine hs.prod_symm.tsum_prod.trans ?_
    exact tsum_congr fun k => ((hg (0-k)).mul_left (f k)).tsum_eq
  rw [← he]
  exact hs.prod.hasSum
end Laurent

end
end HeatKernel.FirstFoot
