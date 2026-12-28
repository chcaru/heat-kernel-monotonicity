/-
The radial heat kernel and each polynomial eigenmode have smooth
profiles in the power sums. This proves smoothness at all eigenvalue collisions.
-/
import ClassicalGroups.MatrixSeries

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

variable [NeZero r] (G : Family) {t : ℝ}

def polynomialOp (k : ℕ) (A : AlgebraOp r) :=
  ∑ j ∈ range (k+1), (G.coeff k j * G.scale j) • A^j

omit [NeZero r] in
theorem polynomial_eval (k : ℕ) (x : Coord r) (i : Fin r) :
    polynomialOp G k (companion (sums r x)) (monomials r (x i)) =
      G.mode k (x i) • monomials r (x i) := by
  simp only [polynomialOp,_root_.sum_apply,_root_.smul_apply,companion_pow,
    smul_smul,mode,expand,q,sum_smul,mul_assoc]

theorem character_profile (K : Fin r → ℕ) : Profile (G.character K) := by
  refine collect_profile (G.character_cont K)
    (fun y i => polynomialOp G (K i) (companion y)) ?_ 1
    (fun x => Matrix.of fun i j => G.mode (K i) (x j)) ?_ (fun x i j => polynomial_eval ..)
  · apply contDiff_pi.mpr
    intro i
    exact ContDiff.sum (fun j _ => (contDiff_const (c := G.coeff (K i) j * G.scale j)).smul
      ((companion_smooth (r := r)).pow j))
  · intro x
    rw [one_mul,mul_comm,G.character_delta]
    rfl

def liveCoeff (i : ℕ) (t : ℝ) (k : ℕ) := G.scale k * G.amplitude i k t

def live (i : ℕ) (t : ℝ) (y : Coord r) := seriesOp (liveCoeff G i t) (companion y)

def array (t : ℝ) (y : Coord r) (i : Fin r) := live G i.rev t y

def lifted (t : ℝ) (y : Coord r) := G.factor r t * collect (array G t y)

omit [NeZero r] in
theorem array_all (ht : 0 < t) : ContDiff ℝ ⊤ (array (r := r) G t) := by
  apply contDiff_pi.mpr
  intro i
  exact (series_all (G.scalar_rapid i.rev ht)).comp companion_all

omit [NeZero r] in
theorem array_smooth (ht : 0 < t) : ContDiff ℝ 2 (array (r := r) G t) :=
  (array_all G ht).of_le le_top

theorem lifted_eq (ht : 0 < t) (x : Coord r) : lifted G t (sums r x) = G.radial t x :=
  collect_eq (G.radial_continuous r ht) (array G t) (array_smooth G ht).continuous (G.factor r t)
    (fun x => Matrix.of fun i j => G.scalar i.rev t (x j)) (G.radial_alternant ht)
    (fun x i j => series_eval (G.scalar_rapid i.rev ht) x j) x

theorem radial_profile (ht : 0 < t) : Profile (G.radial (r := r) t) :=
  ⟨r,lifted G t,contDiff_const.mul (collect_smooth.comp (array_smooth G ht)),lifted_eq G ht⟩
end Polar
end
end HeatKernel.ClassicalGroups
