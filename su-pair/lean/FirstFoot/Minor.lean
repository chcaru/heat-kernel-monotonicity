/-
The two-column Cauchy–Binet inequality for bilateral sequences.
Sum over both orders of each pair, so no indexing convention at
the diagonal or limiting argument for finite matrices is needed.
-/
import FirstFoot.Convolution

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


/-- Weak likelihood-ratio ordering, written without quotients. -/
def Below (a b : ℤ → ℝ) := ∀ i j : ℤ, i < j → a i * b j ≥ a j * b i

def PF (p : IntegerLaw) := ∀ k l : ℤ, k < l →
  Below (fun i => p.mass (i-k)) (fun i => p.mass (i-l))

variable {a b c d e : ℤ → ℝ} {p q : IntegerLaw}

theorem Below.minor (h : Below a b) (g : Below c d) (i j : ℤ) :
    0 ≤ (a i*b j-a j*b i)*(c i*d j-c j*d i) := by
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact mul_nonneg (sub_nonneg.mpr (h _ _ hlt)) (sub_nonneg.mpr (g _ _ hlt))
  · simp [heq]
  exact mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (h _ _ hgt)) (sub_nonpos.mpr (g _ _ hgt))

theorem Below.compose (h : Below a b) (hp : PF p)
    (hc : ∀ i, HasSum (fun k => a k*p.mass (i-k)) (c i))
    (hd : ∀ i, HasSum (fun k => b k*p.mass (i-k)) (d i)) : Below c d := by
  intro i j hij
  have hg : Below (fun k => p.mass (i-k)) (fun k => p.mass (j-k)) := by
    intro k l hkl
    simpa only [mul_comm] using hp _ _ hkl _ _ hij
  have h1 := (sum_prod_real (hc i) (hd j)).sub (sum_prod_real (hc j) (hd i))
  have h2 := (sum_prod_real (hd j) (hc i)).sub (sum_prod_real (hd i) (hc j))
  suffices 0 ≤ (c i*d j-c j*d i)+(d j*c i-d i*c j) by linarith only [this]
  apply (h1.add h2).nonneg
  rintro ⟨k,l⟩
  exact (h.minor hg k l).trans_eq (by ring)

theorem Below.plus (h : Below p.mass q.mass) {r : IntegerLaw} (hr : PF r) :
    Below (p.plus r).mass (q.plus r).mass :=
  h.compose hr (p.plus_sum r) (q.plus_sum r)

theorem PF.plus (hp : PF p) (hq : PF q) : PF (p.plus q) := by
  intro k l hkl
  have he (a i : ℤ) : HasSum (fun j => p.mass (j-a)*q.mass (i-j)) ((p.plus q).mass (i-a)) := by
    refine ((Equiv.subRight a).hasSum_iff.mpr (p.plus_sum q (i-a))).congr_fun fun j => ?_
    simp only [Function.comp_apply,Equiv.subRight_apply,show i-a-(j-a) = i-j by ring]
  exact (hp k l hkl).compose hq (he k) (he l)

theorem PF.flip (hp : PF p) : PF p.flip := by
  intro k l hkl i j hij
  change p.mass (-(i-k)) * p.mass (-(j-l)) ≥ p.mass (-(j-k)) * p.mass (-(i-l))
  simp only [neg_sub]
  simpa only [mul_comm] using hp _ _ hij _ _ hkl

theorem PF.point : PF IntegerLaw.point := by
  intro k l hkl i j hij
  simp only [IntegerLaw.point]
  split_ifs <;> first | omega | norm_num

end
end HeatKernel.FirstFoot
