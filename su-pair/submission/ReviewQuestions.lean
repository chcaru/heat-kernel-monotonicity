/-
Independent statements of the two main questions. This file imports only
mathlib. It contains no hypotheses from the proof libraries. The next
file proves both propositions with no arguments.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Finset MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace Review
noncomputable section

/- First question. Use inverse time T. We keep the unnormalized
confluent determinants since the CDF uses coefficient ratios. -/
namespace Winding

def term (m k : ℕ) (T x y : ℝ) (j : ℤ) : ℝ :=
  (-1 : ℝ)^(m*j.natAbs) * (j+y)^k * Real.exp (-T*(j+y)^2 + (j+y)*x)

def moment (m k : ℕ) (T x y : ℝ) := ∑' j, term m k T x y j

/-- H at the negative argument -exp(x). Descending row and column
orders. Confluence uses ordinary derivatives in the turn y at 0. -/
def lower (m : ℕ) (T x : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin m =>
    iteratedDeriv (m-1-j.val) (moment m (m-1-i.val) T x) 0).det

/-- Add the separate column at turn y. This determinant still includes
the factor exp(y*x), which accounts for the shift in the expansion. -/
def middle (m : ℕ) (T x y : ℝ) : ℝ :=
  (Matrix.of fun i : Fin (m+1) =>
    Fin.cons (moment m (m-i.val) T x y) fun j : Fin m =>
      iteratedDeriv (m-1-j.val) (moment m (m-i.val) T x) 0).det

def roots (m : ℕ) (T : ℝ) (Y : ℤ → ℝ) :=
  StrictMono Y ∧ (∀ i : ℤ, Y (i+m) = Y i + 2*T) ∧
    (∑ i ∈ range m, Y i) = m*T ∧ ∀ i, lower m T (Y i) = 0

def expansion (m : ℕ) (T : ℝ) (A : ℝ → ℤ → ℝ) :=
  ∀ y x : ℝ, HasSum (fun k : ℤ => Real.exp ((k+y)*x) * A y k) (middle m T x y)

def value (a : ℤ → ℝ) (x : ℝ) := ∑' k : ℤ, Real.exp (k*x) * a k

def part (a : ℤ → ℝ) (x : ℝ) (k : ℤ) :=
  if k ≤ 1 then (deriv (fun u => Real.log (value a u)) x - k) *
    (a k / a 1) * Real.exp ((k-1:ℝ)*x) else 0

/-- The CDF rule specifies the mass function. We assume neither a sign
nor a finite first moment here. -/
def prescribed (m : ℕ) (Y : ℤ → ℝ) (A : ℝ → ℤ → ℝ) (p : ℤ → ℝ) :=
  HasSum p 1 ∧ ∀ i, HasDerivAt (fun y => ∑' k, part (A y) (Y i) k)
    (-(∑' j : ℤ, if j ≤ i then p j else 0)) (1/(m:ℝ))

def question : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ T : ℝ, 0 < T →
    let m := n-1
    (∀ k x y, Summable (term m k T x y)) ∧
    (∃! Y, roots m T Y) ∧ (∃! A, expansion m T A) ∧
    ∀ Y A, roots m T Y → expansion m T A →
      (∀ y : ℝ, 0 < y → y < 1 → (∀ k, 0 < A y k) ∧
        ∀ x, 0 < value (A y) x ∧ DifferentiableAt ℝ (fun u => Real.log (value (A y) u)) x ∧
          Summable (part (A y) x)) ∧
      (∃! p, prescribed m Y A p) ∧
      ∀ p, prescribed m Y A p →
        (∀ j, 0 < p j) ∧ Summable (fun j : ℤ => |(j:ℝ)*p j|) ∧ (∑' j : ℤ, (j:ℝ)*p j) < 1

end Winding

/- Second question. Use physical heat time t. The sole metric input is
the ambient Frobenius speed. Use the real trace inner product and no
factor of 1/2 in the generator. -/
namespace Geodesic

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev G (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)

variable {n : ℕ}

local instance : MeasurableSpace (G n) := borel _

def lengths (a b : G n) : Set ℝ :=
  {L | ∃ g : ℝ → M n, g 0 = a.val ∧ g 1 = b.val ∧
    (∀ r ∈ Set.Icc (0:ℝ) 1, g r ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) ∧
    ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
    L = ∫ s in (0:ℝ)..1, Real.sqrt (∑ j, ∑ i,
      Complex.normSq ((derivWithin g (Set.Icc 0 1) s) i j))}

def distance (a b : G n) : ℝ := sInf (lengths a b)

def segment (a : G n) (γ : ℝ → G n) (R : ℝ) :=
  γ 0 = a ∧ ∀ r s, 0 ≤ r → r ≤ s → s ≤ R → distance (γ r) (γ s) = s-r

def tangent (X : M n) := star X = -X ∧ X.trace = 0

def basis (B : Fin (n^2-1) → M n) :=
  (∀ i, tangent (B i)) ∧
  (∀ i j, (-(B i * B j).trace).re = if i = j then 1 else 0) ∧
  (∀ X, tangent X → (∑ i, (-(X * B i).trace).re • B i) = X)

def groupExp (X : M n) :=
  ∀ s : ℝ, NormedSpace.exp (s • X) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ

def line (X : M n) (h : groupExp X) (r : ℝ) : G n := ⟨NormedSpace.exp (r • X), h r⟩

def laplace (B : Fin (n^2-1) → M n) (h : ∀ i, groupExp (B i)) (f : G n → ℝ) (g : G n) :=
  ∑ i, iteratedDeriv 2 (fun r => f (g * line (B i) (h i) r)) 0

def solution (μ : Measure (G n)) (B : Fin (n^2-1) → M n) (h : ∀ i, groupExp (B i))
    (a : G n) (K : ℝ → G n → ℝ) :=
  (∀ t, 0 < t → ∃ F : M n → ℝ, ContDiff ℝ 2 F ∧ ∀ g : G n, F g.val = K t g) ∧
  ContinuousOn (Function.uncurry K) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × G n => laplace B h (K p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  (∀ t, 0 < t → ∀ g, HasDerivAt (fun s => K s g) (laplace B h (K t) g) t) ∧
  ∀ f : G n → ℝ, Continuous f →
    Tendsto (fun t => ∫ g, K t g * f g ∂μ) (𝓝[>] 0) (𝓝 (f a))

def classification (K : ℝ → G n → G n → ℝ) :=
  ∀ a t, 0 < t →
    ((∀ R, 0 < R → ∀ γ, segment a γ R →
      AntitoneOn (fun r => K t a (γ r)) (Set.Icc 0 R)) ↔ n ≤ 3) ∧
    ((∀ R, 0 < R → ∀ γ, segment a γ R →
      StrictAntiOn (fun r => K t a (γ r)) (Set.Icc 0 R)) ↔ n ≤ 3)

def commonRise (K : ℝ → G n → G n → ℝ) :=
  ∀ τ : ℝ, 0 < τ → ∃ (X : M n) (h : groupExp X) (R b : ℝ),
    tangent X ∧ 0 < b ∧ b < R ∧ ∀ a : G n,
      let γ := fun s => a * line X h (s/R)
      segment a γ R ∧ ∀ t, τ ≤ t →
        (∀ r ∈ Set.Icc b R, 0 < deriv (fun s => K t a (γ s)) r) ∧
        StrictMonoOn (fun s => K t a (γ s)) (Set.Icc b R)

def question : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ a b : G n, IsLeast (lengths a b) (distance a b)) ∧
    (∃ B : Fin (n^2-1) → M n, basis B) ∧
    ∃ (μ : Measure (G n)) (K : ℝ → G n → G n → ℝ),
      Measure.IsHaarMeasure μ ∧ IsProbabilityMeasure μ ∧
      (∀ ν : Measure (G n), Measure.IsHaarMeasure ν → IsProbabilityMeasure ν → ν = μ) ∧
      (∀ B : Fin (n^2-1) → M n, basis B → ∃ h : ∀ i, groupExp (B i),
        ∀ a, solution μ B h a (fun t => K t a) ∧
          ∀ H, solution μ B h a H → ∀ t, 0 < t → H t = K t a) ∧
      (∀ t, 0 < t → ∀ a, (∫ x, K t a x ∂μ) = 1 ∧ ∀ x, 0 < K t a x) ∧
      (∀ a x, Tendsto (fun t => -4*t * Real.log (K t a x)) (𝓝[>] 0)
        (𝓝 ((distance a x)^2))) ∧
      classification K ∧ (4 ≤ n → commonRise K)


/-- The link between the two questions, in physical heat time.
The first coordinate is distinguished. The real number y is the
turn along the edge, and y = 1/m is the first projection. -/
def projection : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    ∃ e : ℝ → G (m+1),
      (∀ y : ℝ, let u := (1+y)/(m+1)
                let z := fun x : ℝ => Complex.exp (x * (2 * Real.pi * Complex.I : ℂ))
                (e y).val = Matrix.diagonal (Fin.cons (z (u-y)) fun _ : Fin m => z u)) ∧
      ∀ μ : Measure (G (m+1)), Measure.IsHaarMeasure μ → IsProbabilityMeasure μ →
      ∀ B : Fin ((m+1)^2-1) → M (m+1), basis B → ∀ h, ∀ K, solution μ B h 1 K →
      ∀ t : ℝ, 0 < t →
        let T := Real.pi^2/t
        let D := 1/(m:ℝ)
        let F := fun s y => Real.log (K s (e y))
        let S := fun s => deriv (F s) D
        ∀ Y A p, Winding.roots m T Y → Winding.expansion m T A → Winding.prescribed m Y A p →
          HasDerivAt (F t) (S t) D ∧ S t < 0 ∧
          HasDerivAt S (2*Real.pi^2/t^2 * (1 - ∑' j : ℤ, (j:ℝ)*p j)) t ∧ 0 < deriv S t

end Geodesic

end
end Review
