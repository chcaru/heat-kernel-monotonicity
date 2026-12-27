/-
Perturb each point in a cluster by its collision order times e.
A common shift keeps the sum of the turns zero. The phase of that
shift only depends on the total frequency.
-/
import FirstFoot.WeylDifference
import FirstFoot.WeylQuotient

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def totalOrder (u : Vec n) := ∑ j, orders u j

def perturb (u : Vec n) (e : ℝ) : Vec n := fun j => u j + orders u j * e

def offset (u : Vec n) (e : ℝ) := totalOrder u * e / n

def slide (u : Vec n) (e : ℝ) : Vec n := fun j => perturb u e j - offset u e

theorem slide_sum (hn : 0 < n) (hu : ∑ i, u i = 0) (e : ℝ) :
    ∑ j, slide u e j = 0 := by
  simp only [slide,perturb,offset,totalOrder,sum_sub_distrib,sum_add_distrib,
    hu,zero_add,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum]
  have hh : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hh]
  ring

theorem slide_limit (u : Vec n) : Tendsto (slide u) (𝓝[≠] 0) (𝓝 u) := by
  have he : slide u 0 = u := by funext j; simp [slide,perturb,offset]
  have hc : Continuous (slide u) := by unfold slide perturb offset; fun_prop
  have ht := hc.tendsto 0
  rw [he] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem osc_perturb (k : ℤ) (x e : ℝ) (r : ℕ) :
    oscillation k (x+r*e) = oscillation k x * (oscillation k e)^r := by
  simp only [oscillation,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem perturb_det (u : Vec n) (e : ℝ) (m : Fin n → ℤ) :
    alternant m (perturb u e) = (e:ℂ)^totalOrder u * (separated e u m).det := by
  have he : alternant m (perturb u e) = (cluster m u e ∅).det := by
    rw [alternant,← Matrix.det_transpose]
    congr 1
    ext i j
    simp [cluster,sample,perturb,osc_perturb]
  rw [he,← cluster_det _ _ _ univ,← Matrix.det_transpose (separated e u m),totalOrder,
    ← prod_pow_eq_pow_sum,← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [cluster,Matrix.of_apply,mem_univ,if_true,difference,
    Matrix.transpose_apply,separated,← mul_assoc,← mul_pow,quotient_mul]
  ring

theorem slide_det (u : Vec n) (e : ℝ) (m : Fin n → ℤ) :
    alternant m (slide u e) = (e:ℂ)^totalOrder u *
      (oscillation (-(∑ j, m j)) (offset u e) * (separated e u m).det) := by
  rw [← mul_left_comm,← perturb_det,← osc_sum]
  unfold alternant
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply,slide,osc_sub,mul_comm]

end
end HeatKernel.FirstFoot.Weyl
