/-
Reader statements for the SU(n) heat kernel in the Weyl spectral
normalization. Frequencies are integer lists modulo simultaneous integer
translation. Each list is represented by 0 ≤ sum m < n. Summing over
all orders and dividing by n! is equivalent to taking one dominant
representative, since the two determinant signs cancel. A repeated
frequency contributes zero. Repeated eigenangles use confluent columns.

These are theorems about the explicit spectral series. Its identification
with the fundamental solution by classical representation theory is in
the manuscript. All transfers between this series, the lattice formula
and the increasing interval are internal to Lean.
-/
import FirstFoot

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns Matrix Real Finset
open scoped Matrix.Norms.L2Operator
open Complex (I)

namespace SpectralStatement
noncomputable section

variable {n : ℕ} {t : ℝ} {u : Fin n → ℝ}

def jetMatrix (u : Fin n → ℝ) (m : Fin n → ℤ) : Mat n :=
  Matrix.of fun i j =>
    (2*π*I*m i)^(Lattice.orders u j) * Complex.exp (2*π*I*m i*u j)

def stair (n : ℕ) : Fin n → ℤ := fun i => ((n-1-i.val:ℕ):ℤ)

def term (t : ℝ) (u : Fin n → ℝ) (m : Fin n → ℤ) : ℂ :=
  let d := (∏ i, ∏ j ∈ Ioi i, ((m i:ℂ)-m j)) / ∏ i : Fin n, (i.val.factorial:ℂ)
  let χ := (jetMatrix u m).det / (jetMatrix u (stair n)).det
  let C := (∑ i, (m i:ℝ)^2) - ((∑ i, m i:ℤ):ℝ)^2/n - n*((n:ℝ)^2-1)/12
  d * χ * (Real.exp (-t*C):ℂ)

theorem term_eq (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    term t u m = Weyl.summand t u m := by
  rw [Weyl.summand,Weyl.dimension,Weyl.vandermonde_product,Weyl.factorials,
    Complex.ofReal_prod,Weyl.character_ratio hu]
  simp only [Complex.ofReal_natCast]
  rfl

theorem characters (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    (jetMatrix u (stair n)).det ≠ 0 ∧
    Weyl.character u m = (jetMatrix u m).det / (jetMatrix u (stair n)).det ∧
    Weyl.character 0 m = Weyl.dimension m :=
  ⟨Weyl.denominator_ne hu,Weyl.character_ratio hu m,Weyl.character_origin m⟩

theorem ordering (ht : 0 < t) (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    (¬Function.Injective m → term t u m = 0) ∧
    ∀ p : Equiv.Perm (Fin n), term t u (m ∘ p) = term t u m := by
  simp only [term_eq hu]
  exact ⟨Weyl.singular _ _,Weyl.permute_summand ht u m⟩

/-- Every choice of traceless turns gives an absolutely convergent,
real-valued sum, equal to the same function on the matrix group. -/
theorem spectral (hn : 0 < n) (ht : 0 < t) (g : SU n)
    (hu : ∑ i, u i = 0) (U : unitary (Mat n))
    (he : g.val * (U : Mat n) = (U : Mat n) * point u) :
    (∀ h : ℤ, Summable (fun m : {m : Fin n → ℤ // ∑ i, m i = h} => term t u m.val)) ∧
    (∑ h : Fin n, ∑' m : {m : Fin n → ℤ // ∑ i, m i = (h.val:ℤ)}, term t u m.val) /
      (n.factorial:ℂ) = (Weyl.density t g:ℂ) := by
  simp only [term_eq hu]
  exact ⟨Weyl.summable ht u,Weyl.density_spec hn ht g ⟨hu,U,he⟩⟩

theorem poisson (hn : 0 < n) (ht : 0 < t) :
    (Weyl.density t : SU n → ℝ) = value (π^2/t) :=
  Weyl.density_eq hn ht

/-- The rise is strictly before radius one. For the length comparison
against ordinary integrated velocities see MatrixStatement.integral. -/
theorem main (hn : 4 ≤ n) (ht : 0 < t) :
    ∃ (X : Matrix (Fin n) (Fin n) ℂ)
      (h : ∀ s : ℝ, NormedSpace.exp (s • X) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ),
      let γ := fun s : ℝ => (⟨NormedSpace.exp (s • X), h s⟩ : SU n)
      let k := fun s => Weyl.density t (γ s)
      star X = -X ∧ X.trace = 0 ∧ (γ 0).val = 1 ∧
      (∀ s r, (γ (s+r)).val = (γ s).val * (γ r).val) ∧
      (∀ s, HasDerivAt (fun r => (γ r).val) ((γ s).val * X) s) ∧
      Shortest X ∧ 0 < (-(X*X).trace).re ∧ Minimizing X ∧
      ∃ b ∈ Set.Ioo (0:ℝ) 1, (∀ s ∈ Set.Ioo b 1, 0 < deriv k s) ∧
        StrictMonoOn k (Set.Ioo b 1) :=
  spectral_rise hn ht

#print axioms term_eq
#print axioms characters
#print axioms ordering
#print axioms spectral
#print axioms poisson
#print axioms main

end
end SpectralStatement
