/-
Group-level reader statements. The class function is the traceless
Gaussian sum divided by the explicit Poisson scalar, evaluated at T=π²/t.
The length comparison uses Frobenius speed directly. SpectralStatement proves
the Poisson identity. The manuscript uses the Peter--Weyl heat expansion.
-/
import FirstFoot

open Matrix Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns

namespace MatrixStatement

variable {n : ℕ} {t : ℝ}

/-- In any diagonalization with a traceless list of turns, the matrix
function takes exactly the same value. Such a list always exists. -/
theorem angles (g : SU n) (T : ℝ) :
    (∃ u : Fin n → ℝ, (∑ i, u i) = 0 ∧ ∃ U : unitary (Mat n),
      g.val * (U : Mat n) = (U : Mat n) * point u) ∧
    ∀ u : Fin n → ℝ, (∑ i, u i) = 0 → ∀ U : unitary (Mat n),
      g.val * (U : Mat n) = (U : Mat n) * point u →
      value T g = Lattice.wrap T u /
        (((∏ i : Fin n, (i.val.factorial:ℝ)) / Real.sqrt n) *
          (Real.sqrt (π/T))^(n-1) * (2*π/T)^(n*(n-1)/2) *
          Real.exp (-π^2*n*((n:ℝ)^2-1)/(12*T))) :=
  ⟨coordinates g.property,fun _ hu U h => value_eq T g ⟨hu,U,h⟩⟩

/-- Compare with every traceless skew-Hermitian logarithm and with
curves on every subsegment. HasLength uses a continuous primitive of
Frobenius speed with finitely many possible corners. -/
theorem interval (hn : 4 ≤ n) (ht : 0 < t) :
    ∃ (X : Matrix (Fin n) (Fin n) ℂ)
      (h : ∀ s : ℝ, NormedSpace.exp (s • X) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ),
      let γ := fun s : ℝ => (⟨NormedSpace.exp (s • X), h s⟩ : SU n)
      let c := fun Y : Mat n => (-(Y * Y).trace).re
      let k := fun s => value (π^2/t) (γ s)
      star X = -X ∧ X.trace = 0 ∧ (γ 0).val = 1 ∧
      (∀ s r, (γ (s+r)).val = (γ s).val * (γ r).val) ∧
      (∀ s, HasDerivAt (fun r => (γ r).val) ((γ s).val * X) s) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ Y : Mat n, star Y = -Y → Y.trace = 0 →
        NormedSpace.exp Y = (γ s).val →
        c (s • X) ≤ c Y ∧ (s < 1 → c Y = c (s • X) → Y = s • X)) ∧
      0 < c X ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        let len := (b-a) * √(c X)
        HasLength (fun r => (γ (a+(b-a)*r)).val) len ∧
        ∀ g L, HasLength g L → g 0 = (γ a).val → g 1 = (γ b).val → len ≤ L) ∧
      ∃ b ∈ Set.Ioo (0:ℝ) 1,
        (∀ s ∈ Set.Ioo b 1, 0 < deriv k s) ∧ StrictMonoOn k (Set.Ioo b 1) :=
  matrix_rise hn ht

/-- In particular the length comparison includes ordinary integrals
of the speed of piecewise C¹ special unitary matrix paths. -/
theorem integral (X : Mat n) (hx : Minimizing X)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (g V : ℝ → Mat n)
    (hg : ∀ r ∈ Set.Icc (0:ℝ) 1, g r ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hc : ∀ i j, ContinuousOn (fun r => g r i j) (Set.Icc 0 1))
    (h0 : g 0 = NormedSpace.exp (a • X)) (h1 : g 1 = NormedSpace.exp (b • X))
    (S : Finset ℝ)
    (hi : IntegrableOn (fun r => √(speedSq (V r))) (Set.Icc (0:ℝ) 1))
    (hv : ∀ s ∈ Set.Ioo (0:ℝ) 1, s ∉ S →
      (∀ i j, HasDerivAt (fun r => g r i j) (V s i j) s) ∧
        ContinuousAt (fun r => √(speedSq (V r))) s) :
    (b-a)*√((-(X*X).trace).re) ≤
      ∫ r in (0:ℝ)..1, √(∑ j, ∑ i, Complex.normSq (V r i j)) :=
  hx.integral ha hab hb hg hc h0 h1 S hi hv

#print axioms angles
#print axioms interval
#print axioms integral

end MatrixStatement
