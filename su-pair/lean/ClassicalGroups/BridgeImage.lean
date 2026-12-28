/-
Formulas for each image and its dependence on the center of mass.
-/
import ClassicalGroups.BridgeMaximum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


def D (x : Vec n) : ℝ := det fun i j => x i^consecutive n j

theorem D_translate (x : Vec n) (s : ℝ) : D (fun i => x i - s) = D x := by
  have h (x : Vec n) :
      D x = ((Equiv.Perm.sign (Fin.revPerm (n := n)):ℤ):ℝ) *
        ∏ i, ∏ j ∈ Ioi i, (x j - x i) := by
    rw [← Matrix.det_vandermonde,← Matrix.det_permute',D,det]
    congr 1
    ext i j
    simp [ShortTime.index_rev]
  simp only [h,sub_sub_sub_cancel_right]

theorem D_scale (x : Vec n) (s : ℝ) : D (fun i => s*x i) = s^Weyl.degree n*D x := by
  rw [D,D,det,det,← Weyl.degree_sum,← prod_pow_eq_pow_sum,
    ← Matrix.det_mul_row (fun i => s^consecutive n i)]
  congr 1
  ext i j
  simp [mul_pow]

def location (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) : Vec n :=
  fun i => shift a c t (v i) (x i)
def energy (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) : ℝ :=
  ∑ i, (a*c*(v i:ℝ)^2 - (x i+a*v i)^2/t)

theorem image_formula (a c : ℝ) (v : Fin n → ℤ) (t : ℝ) (x : Vec n) :
    image a c v t x = exp (energy a c t v x) * D (location a c t v x) := by
  rw [D,det,energy,exp_sum,← Matrix.det_mul_column,
    image,det]
  congr 1
  ext i j
  simp [table,f,location,factor]; ring

def mean (x : Vec n) := (∑ i, x i)/n
def scale (t : ℝ) (x : Vec n) := exp (-(n:ℝ)*(mean x)^2/t)

theorem image_centered (a c : ℝ) (v : Fiber n 0) (t : ℝ) (x : Vec n) :
    image a c v.val t x = scale t x * image a c v.val t (centered x) := by
  have he : ∑ i, (x i + a*v.val i) = n*mean x := by
    have hn : (n:ℝ)*mean x = ∑ i, x i := by
      rcases n.eq_zero_or_pos with rfl|h
      · simp
      rw [mean,mul_div_cancel₀ _ (by positivity)]
    rw [sum_add_distrib,← mul_sum,← Int.cast_sum,v.property,Int.cast_zero,mul_zero,add_zero,hn]
  have h : energy a c t v.val (centered x) = energy a c t v.val x +
      (n:ℝ)*mean x^2/t := by
    conv_lhs =>
      rw [energy]
      enter [2,i]
      rw [show centered x i = x i-mean x by rfl,
        show a*c*(v.val i:ℝ)^2-(x i-mean x+a*v.val i)^2/t =
          (a*c*(v.val i:ℝ)^2-(x i+a*v.val i)^2/t) +
          (2*mean x/t)*(x i+a*v.val i) - mean x^2/t by ring]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,he,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,energy];ring
  have hl : location a c t v.val (centered x) =
      fun i => location a c t v.val x i - mean x := by
    ext;simp only [location,shift,centered,mean];ring
  rw [image_formula,image_formula,hl,D_translate,scale,← mul_assoc,← exp_add,h]
  ring_nf
end
end HeatKernel.FirstFoot.Bridge
