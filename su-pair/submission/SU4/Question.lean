/-
The explicit example, stated before loading any project results.
The first conjunct supplies existence and uniqueness for the same
length, Haar probability and point-source heat equation.
-/
import ReviewQuestions
import Mathlib.Analysis.Convex.Function

open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator

namespace Review.Four
noncomputable section

open Geodesic

local instance : MeasurableSpace (G 4) := borel _

/-- The real trace of the diagonal curve. -/
def traceTerm (s : ℝ) :=
  Real.cos (Real.pi*s/8) + Real.cos (11*Real.pi*s/8) + 2*Real.cos (5*Real.pi*s/8)

def explicitRay (γ : ℝ → G 4) :=
  γ 0 = 1 ∧
  (∀ s, let u : Fin 4 → ℝ := ![-1,11,-5,-5]
        (γ s).val = Matrix.diagonal fun j =>
          Complex.exp ((s*u j/16:ℝ) * (2*Real.pi*Complex.I : ℂ))) ∧
  ∀ a : G 4, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    distance (a * γ x) (a * γ y) = (y-x) * (2*Real.pi*Real.sqrt (43/64))

def moving (r : ℝ → ℝ) :=
  99/100 < r (3/2) ∧
  StrictAntiOn r (Set.Ici (3/2)) ∧
  (∀ t, 3/2 ≤ t → r t ∈ Set.Ioo (39/40) (199/200) ∧
    HasDerivAt r (deriv r t) t ∧ deriv r t < 0) ∧
  ∃ l ∈ Set.Ioo (39/40) (199/200), Tendsto r atTop (𝓝 l) ∧
    ∀ s ∈ Set.Icc (39/40) 1, deriv traceTerm s = 0 ↔ s = l

def profileBounds (k : ℝ → ℝ) (r t : ℝ) :=
  let c := Real.exp (-15*(t-3/2)/4)
  let J := Set.Icc (39/40:ℝ) 1
  StrictConvexOn ℝ J k ∧
  (∀ s ∈ J, c/6 < deriv (deriv k) s) ∧
  (∀ s ∈ J, deriv k s = 0 ↔ s = r) ∧
  (∀ s ∈ J, s ≠ r → k r < k s) ∧
  (∀ s ∈ Set.Icc (199/200) 1, c/2000 < deriv k s) ∧
  (∀ x y, 199/200 ≤ x → x < y → y ≤ 1 → c/2000*(y-x) < k y - k x) ∧
  c/500000 < k (999/1000) - k (199/200)

def question : Prop :=
  Geodesic.question ∧
  ∃ (γ : ℝ → G 4) (r : ℝ → ℝ), explicitRay γ ∧ moving r ∧
    ∀ μ : Measure (G 4), Measure.IsHaarMeasure μ → IsProbabilityMeasure μ →
    ∀ B : Fin (4^2-1) → M 4, basis B → ∀ h, ∀ a K, solution μ B h a K →
    ∀ t, 3/2 ≤ t → profileBounds (fun s => K t (a * γ s)) (r t) t

end
end Review.Four
