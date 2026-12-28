/-
Smooth factorization at a simple or quadratic crossing. The first coordinate is logarithmic time.
-/
import ClassicalGroups.EqualBlocks

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


abbrev Plane := ℝ × ℝ

def baseT : Plane := (1,0)
def baseR : Plane := (0,1)

def path (S : Finset (Fin n)) (p : Plane) := atBlock S p.1 p.2
def slice (F : Family n) (S : Finset (Fin n)) (i j : Fin n) : Plane → ℝ :=
  F.A i j ∘ path S

theorem path_smooth (S : Finset (Fin n)) : ContDiff ℝ ∞ (path S) := block_smooth S

theorem slice_smooth (F : Family n) (S : Finset (Fin n)) (i j : Fin n) :
    ContDiff ℝ ∞ (slice F S i j) := (F.A_smooth _ _).comp (path_smooth S)

theorem path_T (S : Finset (Fin n)) (p : Plane) (x : ℝ) :
    path S (p+x • baseT) = path S p+x • clock n := by
  ext <;> simp [path,atBlock,origin,baseT,clock]

theorem path_R (S : Finset (Fin n)) (p : Plane) (x : ℝ) :
    path S (p+x • baseR) = path S p+x • step S := by
  simp [path,atBlock,baseR,add_smul,add_assoc]

theorem D_path {f : Plane → ℝ} {g : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {z v : Plane} {w u : E n} (h : ∀ x : ℝ, f (z + x • v) = g (w + x • u)) :
    D v f z = D u g w := by
  have hd := D_line hf z v
  simp_rw [h] at hd
  exact hd.unique (D_line hg w u)

theorem slice_T (F : Family n) (S : Finset (Fin n)) (i j : Fin n) :
    D baseT (slice F S i j) 0 = D (clock n) (F.A i j) 0 := by
  apply D_path (slice_smooth F _ _ _) (F.A_smooth _ _)
  intro x
  rw [slice,Function.comp_apply,path_T,show path S 0 = 0 by simp [path]]

theorem slice_R (F : Family n) (S : Finset (Fin n)) (i j : Fin n) (p : Plane) :
    D baseR (slice F S i j) p = D (step S) (F.A i j) (path S p) := by
  apply D_path (slice_smooth F _ _ _) (F.A_smooth _ _)
  intro x
  rw [slice,Function.comp_apply,path_R]

theorem slice_RR (F : Family n) (S : Finset (Fin n)) (i j : Fin n) :
    D baseR (D baseR (slice F S i j)) 0 = D (step S) (D (step S) (F.A i j)) 0 := by
  apply D_path (smooth_D (slice_smooth F _ _ _) _) (smooth_D (F.A_smooth _ _) _)
  intro x
  rw [slice_R,path_R,show path S 0 = 0 by simp [path]]

def U (f : Plane → ℝ) := -quotient baseT Prod.fst f
def row (f : Plane → ℝ) (x : ℝ) := f (0,x)
def drop (g : ℝ → ℝ) := quotient 1 id g

theorem separate {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (s r : ℝ) :
    f (s,r) = row f r - s * U f (s,r) := by
  have he := quotient_rule baseT Prod.fst hf (s,r)
  rw [show (s,r) - (s,r).1 • baseT = (0,r) by ext <;> simp [baseT]] at he
  rw [U,Pi.neg_apply,mul_neg,he,row]
  ring

theorem row_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (row f) :=
  hf.comp (by fun_prop)

theorem row_first {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : deriv (row f) 0 = D baseR f 0 := by
  simpa [row,baseR] using! (D_line hf 0 baseR).deriv

theorem row_second {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv 2 (row f) 0 = D baseR (D baseR f) 0 := by
  have he : deriv (row f) = fun x => D baseR f (0,x) := by
    funext r
    simpa only [row,baseR,zero_add,Prod.smul_mk,smul_eq_mul,mul_zero,mul_one] using!
      (d_line (diff hf) 0 baseR r).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  exact row_first (smooth_D hf baseR)
end
end HeatKernel.FirstFoot.Branches
