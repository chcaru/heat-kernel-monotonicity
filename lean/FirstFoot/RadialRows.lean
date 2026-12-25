/-
Moment arrays and Laplace expansion in the first turn.
-/
import FirstFoot.RadialChain

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

abbrev Rows (n : ℕ) := Fin n → ℕ → ℝ

variable {n d : ℕ}

def join (a : ℕ → ℝ) (p : Rows n) : Rows (n+1) := Fin.cons a p

def sample (w : Orders n) (p : Rows n) := det (fun j => p j ∘ w)

theorem join_det (w : Orders (n+1)) (a : ℕ → ℝ) (p : Rows n) :
    sample w (join a p) = det (head (a ∘ w) (fun j => p j ∘ w)) := by
  unfold sample
  congr 1
  funext j
  cases j using Fin.cases <;> simp [join]

theorem split (w : Orders (n+1)) (a : ℕ → ℝ) (p : Rows n) :
    sample w (join a p) =
      ∑ j, (-1:ℝ)^j.val * a (w j) * sample (w ∘ j.succAbove) p := by
  rw [join_det,det,Matrix.det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,first]
  rfl

def core (d σ : ℕ) (t x : ℝ) : Rows d :=
  fun j => pureColumn σ 0 t x (consecutive d j)

theorem core_more (d σ : ℕ) (t x : ℝ) :
    core (d+1) σ t x = join (pureColumn σ 0 t x d) (core d σ t x) := by
  funext i
  cases i using Fin.cases <;> simp only [core,join,Fin.cons_zero,Fin.cons_succ,
    cons_top,top_zero,top_succ]

theorem core_matches (w : Orders d) (σ : ℕ) (t x : ℝ) :
    sample w (core d σ t x) = minorAt w (common d σ) t x := by
  induction d with
  | zero => simp only [sample,minorAt,det,Matrix.det_isEmpty]
  | succ d ih =>
    rw [core_more,split,extend_common,Gaussian.expand w (common_lower d σ)]
    simp only [ih]

def pairRows (d σ : ℕ) (t x v z : ℝ) (r k : ℕ) : Rows (d+2) :=
  join (pureColumn σ z t x k) (join (pureColumn σ v t x r) (core d σ t x))

def pairDet (d σ : ℕ) (t x v z : ℝ) (r k : ℕ) :=
  sample (consecutive (d+2)) (pairRows d σ t x v z r k)

end Radial

end
end HeatKernel.FirstFoot
