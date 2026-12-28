/-
After multiplication by the denominator, the actual SU(3) heat kernel has free heat evolution, also after one spatial derivative.
-/
import ClassicalGroups.Superpose
import FirstFoot.WeylExpansionPlain
import SmallRanks.Chamber

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open Lattice (Fiber)

variable {n : ℕ} {X : Slice n}

def kernel (h : Reduction X E) : Scalar := fun t x y => density t (h.group x y)

abbrev Freqs (n : ℕ) := Σ j : Fin n, Fiber n j.val

theorem by_sector {f : Freqs n → ℂ} (hf : ∀ j, Summable fun m => f ⟨j,m⟩) :
    Summable f := by
  apply Summable.of_norm
  rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
  exact ⟨fun j => (hf j).norm,Summable.of_finite⟩

theorem sector_all (ht : 0 < t) {u : Vec n} (hu : ∑ i, u i = 0) :
    HasSum (fun p : Freqs n => weight t p.2.val * Weyl.wave p.2.val u)
      (Weyl.kernel t u * delta u) := by
  rw [kernel_clear ht hu]
  exact HasSum.sigma_of_hasSum (hasSum_fintype (fun j : Fin n => Weyl.series t u j.val))
    (fun j => series_sum ht u j.val) (by_sector fun j => (series_sum ht u j.val).summable)

theorem fast_weight (d : ℂ) (u v : Freqs n → ℝ)
    (h : ∀ p, casimir p.2.val + rhoSq n = SmallRanks.freq (u p) (v p)) :
    Fast (fun p => d * dimension p.2.val) u v := by
  intro s hs
  have hw : Summable (fun p : Freqs n => weight s p.2.val) :=
    by_sector fun j => weight_sum hs _
  refine ((hw.norm.mul_left ‖d‖).mul_right (exp (-s * rhoSq n))).congr fun p => ?_
  rw [← h p,weight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_add,exp_add]
  ring

theorem free_product (hn : 0 < n) (h : Reduction X E) :
    Free (fun t x y => kernel h t x y * E t x y) := by
  obtain ⟨d,hd⟩ := h.clear
  choose u v hq hw using (fun p : Freqs n => h.separate p.2.val)
  refine (fast_weight d u v hq).free.transfer fun t ht => ?_
  ext x y
  have he : Weyl.kernel t (X x y) = (kernel h t x y:ℂ) :=
    density_spec hn ht _ ⟨h.zero x y,1,by simp [Reduction.group,MatrixHeat.diag]⟩
  have hh := (sector_all ht (h.zero x y)).mul_left (d * (exp (-t*rhoSq n):ℂ))
  rw [he,mul_left_comm,← hd,← Complex.ofReal_mul] at hh
  rw [modes,← Complex.ofReal_re (kernel h t x y * E t x y),← hh.tsum_eq,
    Complex.re_tsum hh.summable]
  apply tsum_congr
  intro p
  rw [tone,← hq,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.exp_add,
    ← Complex.ofReal_exp,← hw,weight]
  rw [mul_add (-t),exp_add,Complex.ofReal_mul]
  congr 1
  ring

def heat := kernel triple_reduction

def reduced : Scalar := fun t x y => heat t x y * three t x y

theorem heat_free : Free reduced := free_product (by decide) triple_reduction
end
end HeatKernel.FirstFoot.Triangle
