/-
Heat equations tested on every character, in determinant-one
torus coordinates. No series representation is assumed for K.
Classical inputs for the geometric heat kernel are the Weyl integration
formula and the character eigenvalue formula. All uses of moments,
Fourier uniqueness, repeated eigenvalues and the length comparison
after that point are formalized.
-/
import FirstFoot

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns Matrix Real Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate

namespace HeatStatement
noncomputable section

variable {n : ℕ} {s t : ℝ} {K : ℝ → SU n → ℝ}

def average (b : Fin n) (p : Fin n → ℤ) (K : ℝ → SU n → ℝ) (t : ℝ) : ℂ :=
  (∫ x, (K t (Weyl.groupPoint b x):ℂ) * conj (Weyl.character (Weyl.chart b x) p) *
    (‖Weyl.delta (Weyl.chart b x)‖^2:ℝ) ∂Weyl.cube n) / (n.factorial:ℂ)

theorem torus (b : Fin n) :
    Weyl.cube n = Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc (0:ℝ) 1)) ∧
    ∀ x : Fin n → ℝ, Weyl.chart b x = (fun i => x i - if i = b then ∑ j, x j else 0) ∧
      ∑ i, Weyl.chart b x i = 0 ∧ (Weyl.groupPoint b x).val =
        Matrix.diagonal (Turns.phase ∘ Weyl.chart b x) :=
  ⟨rfl, fun x => ⟨rfl, Weyl.chart_sum b x, rfl⟩⟩

theorem mass (b : Fin n) (ht : 0 < t) :
    (∫ x, Weyl.density t (Weyl.groupPoint b x) * ‖Weyl.delta (Weyl.chart b x)‖^2
      ∂Weyl.cube n) / (n.factorial:ℝ) = 1 :=
  Weyl.mass b ht

theorem eigenvalue (b : Fin n) (p : Fin n → ℤ) (ht : 0 < t) :
    average b p Weyl.density t =
      Weyl.dimension p * (Real.exp (-t * ((∑ i, (p i:ℝ)^2) -
        ((∑ i, p i:ℤ):ℝ)^2/n - n*((n:ℝ)^2-1)/12)):ℂ) :=
  Weyl.moment_eq b ht p

theorem evolution (b : Fin n) (p : Fin n → ℤ) :
    Tendsto (average b p Weyl.density) (𝓝[>] 0) (𝓝 (Weyl.character 0 p)) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt (average b p Weyl.density)
      (-(Weyl.casimir p:ℂ) * average b p Weyl.density t) t) :=
  Weyl.density_tests b p

theorem semigroup (b : Fin n) (p : Fin n → ℤ) (hs : 0 < s) (ht : 0 < t) :
    Weyl.dimension p * average b p Weyl.density (s+t) =
      average b p Weyl.density s * average b p Weyl.density t :=
  Weyl.moment_semigroup b ht hs p

theorem exists_solution (b : Fin n) :
    Weyl.HeatTests b Weyl.density ∧
    (∀ r : ℝ, 0 < r → Continuous (Weyl.density (n := n) r) ∧
      Weyl.ClassFunction (Weyl.density (n := n) r)) ∧
    ∀ L : ℝ → SU n → ℝ, Weyl.Solution b L →
      ∀ r : ℝ, 0 < r → L r = Weyl.density r := by
  have hs := Weyl.solution b
  exact ⟨hs.1,hs.2,fun _ h _ hr => Weyl.solution_unique b h hs hr⟩

theorem unique (b : Fin n) (ht : 0 < t) (hc : Continuous (K t))
    (hf : ∀ g h : SU n, ∀ U : unitary (Mat n),
      g.val * (U : Mat n) = (U : Mat n) * h.val → K t g = K t h)
    (h : ∀ p : Fin n → ℤ,
      Tendsto (average b p K) (𝓝[>] 0) (𝓝 (Weyl.character 0 p)) ∧
      ∀ r : ℝ, 0 < r → HasDerivAt (average b p K)
        (-(Weyl.casimir p:ℂ) * average b p K r) r) :
    K t = Weyl.density t :=
  Weyl.heat_unique b ht hc hf h

theorem main (hn : 4 ≤ n) (b : Fin n) (ht : 0 < t) (hc : Continuous (K t))
    (hf : ∀ g h : SU n, ∀ U : unitary (Mat n),
      g.val * (U : Mat n) = (U : Mat n) * h.val → K t g = K t h)
    (h : ∀ p : Fin n → ℤ,
      Tendsto (average b p K) (𝓝[>] 0) (𝓝 (Weyl.character 0 p)) ∧
      ∀ r : ℝ, 0 < r → HasDerivAt (average b p K)
        (-(Weyl.casimir p:ℂ) * average b p K r) r) :
    ∃ (X : Matrix (Fin n) (Fin n) ℂ)
      (hX : ∀ r : ℝ, NormedSpace.exp (r • X) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ),
      let γ := fun r : ℝ => (⟨NormedSpace.exp (r • X), hX r⟩ : SU n)
      let k := fun r => K t (γ r)
      star X = -X ∧ X.trace = 0 ∧ (γ 0).val = 1 ∧
      (∀ r q, (γ (r+q)).val = (γ r).val * (γ q).val) ∧
      (∀ r, HasDerivAt (fun q => (γ q).val) ((γ r).val * X) r) ∧
      Shortest X ∧ 0 < (-(X*X).trace).re ∧ Minimizing X ∧
      ∃ a ∈ Set.Ioo (0:ℝ) 1, (∀ r ∈ Set.Ioo a 1, 0 < deriv k r) ∧
        StrictMonoOn k (Set.Ioo a 1) :=
  heat_obstruction hn ht b hc hf h

#print axioms torus
#print axioms mass
#print axioms eigenvalue
#print axioms evolution
#print axioms semigroup
#print axioms exists_solution
#print axioms unique
#print axioms main

end
end HeatStatement
