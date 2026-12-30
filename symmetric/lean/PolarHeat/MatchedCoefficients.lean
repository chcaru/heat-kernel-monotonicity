/-
Pull back the complete differentiated interior expansion under a signed root matching.
-/
import PolarHeat.InteriorCoefficients
import PolarHeat.MatchedOffCut

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable [FiniteDimensional ℝ V] {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {κ : Type} [Fintype κ] {Q : κ → Factor W} {A : V ≃ₗᵢ[ℝ] W}
    [FiniteDimensional ℝ W] {H Z : ℝ → W → ℝ}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem exponent_match (r : JacobiFrame.RootMatch R Q A) :
    exponent R = exponent Q := by
  unfold exponent
  rw [A.toLinearEquiv.finrank_eq,Fintype.sum_equiv r.index (fun i => (R i).m)
    (fun j => (Q j).m) r.mult]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
lemma AtJets.pre (a : AtJets (A x) (pulse n) Z b) :
    AtJets x (pulse n) (fun t => Z t ∘ A) b := by
  have ht : Tendsto (fun p : ℝ × V => (p.1,A p.2)) (atStart x) (atStart (A x)) :=
    tendsto_fst.prodMk ((A.continuous.tendsto _).comp tendsto_snd)
  have hp (s : ℝ) (z : V) : pulse n s (A z) = pulse n s z := by
    simp [pulse,heatPhase_eq]
  refine ⟨fun t ht => (a.twice t ht).comp A.contDiff,?_,?_,?_⟩
  · simpa only [Function.comp_apply,hp] using! ht.eventually a.value
  · intro u
    filter_upwards [ht.eventually (a.first (A u)),atStart_pos] with p h h'
    rw [pull_gradient A ((a.twice _ h').differentiable (by decide))]
    simpa only [hp] using h
  intro u v
  filter_upwards [ht.eventually (a.mixed (A u) (A v)),atStart_pos] with p h h'
  rw [pull_hessian A (a.twice _ h')]
  simpa only [hp] using h

def ExpansionAt.pre (a : ExpansionAt (A x) H n Z b) :
    ExpansionAt x (fun t => H t ∘ A) n (fun t => Z t ∘ A) b where
  mass := a.mass
  positive := a.positive
  diagonal := by simpa only [Function.comp_apply,map_zero] using a.diagonal
  smooth := a.smooth.comp (contDiff_fst.prodMk (A.contDiff.comp contDiff_snd))
  V := fun t => a.V t ∘ A
  error := a.error.pre
  formula := by
    filter_upwards [(A.continuous.tendsto _).eventually a.formula] with y hy
    intro t ht
    simpa [pulse,heatPhase_eq] using hy t ht

def InteriorAt.pre (r : JacobiFrame.RootMatch R Q A) (a : InteriorAt Q (A x) H) :
    InteriorAt R x (fun t => H t ∘ A) where
  F := fun t => a.F t ∘ A
  b := a.b
  order := a.order
  package := by rw [exponent_match r];exact a.package.pre
  poly := a.poly.pre A.toLinearIsometry
  base := by
    filter_upwards [(A.continuous.tendsto _).eventually a.base] with y hy
    exact hy.trans (r.amplitude y)
end
end PolarHeat.Riemann
