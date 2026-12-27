/-
The classical kernel theorem, with no assumed sign or symmetry. Read
characterization to expand the equation and the weak initial condition.
In main the only hypotheses are the degree bound and positive physical
time. The speed and competitor convention are in GeometricStatement.speed
and MatrixStatement.integral. The trace metric uses no factor of one half.
-/
import MatrixHeat

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.Geometric
open HeatKernel.FirstFoot.MatrixHeat
open MeasureTheory MeasureTheory.Measure Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace KernelStatement
noncomputable section

variable {n : ℕ} {s t : ℝ}

theorem measure (hn : 0 < n) :
    IsHaarMeasure (haar hn) ∧ IsMulRightInvariant (haar hn) ∧ IsProbabilityMeasure (haar hn) :=
  ⟨haar_haar hn,haar_right hn,haar_probability hn⟩

theorem integration (hn : 0 < n) (b : Fin n) {f : SU n → ℝ}
    (hf : Continuous f) (hi : ∀ g h : SU n, ∀ U : unitary (Mat n),
      g.val * (U : Mat n) = (U : Mat n) * h.val → f g = f h) :
    (∫ g, f g ∂haar hn) =
      ∫ x, (‖Weyl.delta (Weyl.chart b x)‖^2 / n.factorial) * f (Weyl.groupPoint b x)
        ∂Weyl.cube n :=
  weyl_real hn b hf hi

theorem smooth (hn : 0 < n) :
    ∃ G : ℝ × Mat n × Mat n → ℝ,
      (∀ p, 0 < p.1 → ContDiffAt ℝ ∞ G p) ∧
      ∀ s, 0 < s → ∀ a x : SU n, G (s,a.val,x.val) = heat s a x :=
  ⟨spaceTime hn,spaceTime_smooth hn,fun _ ht => spaceTime_value hn ht⟩

variable {ι : Type} [Fintype ι] {B : ι → Mat n}

theorem characterization (hn : 0 < n) (h : Frame B) (a : SU n) (K : ℝ → SU n → ℝ) :
    let Δ := fun t g => (∑ i, iteratedDeriv 2 (fun r : ℝ =>
      (K t (g * ray (B i) (h.tangent i).path r):ℂ)) 0).re
    From hn h a K ↔
    (∀ t, 0 < t → ∃ G : Mat n → ℂ, ContDiff ℝ 2 G ∧ ∀ x : SU n, G x.val = (K t x:ℂ)) ∧
    ContinuousOn (Function.uncurry K) (Set.Ioi 0 ×ˢ Set.univ) ∧
    ContinuousOn (Function.uncurry Δ) (Set.Ioi 0 ×ˢ Set.univ) ∧
    (∀ t, 0 < t → ∀ x, HasDerivAt (fun r => K r x) (Δ t x) t) ∧
    ∀ f : SU n → ℝ, Continuous f →
      Tendsto (fun t => ∫ x, K t x * f x ∂haar hn) (𝓝[>] 0) (𝓝 (f a)) := by
  exact ⟨fun hk => ⟨hk.regular,hk.joint,hk.operator,hk.heat,hk.source⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨⟨h1,h2,h3,h4⟩,h5⟩⟩

theorem existence (hn : 0 < n) (h : Frame B) (a : SU n) :
    From hn h a (fun t => heat t a) :=
  heat_from hn h a

theorem uniqueness (hn : 0 < n) (h : Frame B) (a : SU n) {K : ℝ → SU n → ℝ}
    (hk : From hn h a K) (ht : 0 < t) : K t = heat t a :=
  hk.unique ht

theorem probability (hn : 0 < n) (ht : 0 < t) (a : SU n) :
    (∫ x, heat t a x ∂haar hn) = 1 ∧ ∀ x, 0 < heat t a x ∧ heat t a x = heat t x a :=
  ⟨heat_mass hn ht a,fun x => ⟨heat_pos hn ht a x,heat_symm hn ht a x⟩⟩

theorem convolution (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (a b : SU n) :
    (∫ x, heat s a x * heat t x b ∂haar hn) = heat (s+t) a b :=
  heat_convolution hn hs ht a b

theorem diagonal (hn : 0 < n) (a : SU n) :
    Tendsto (fun t => (√t)^(n^2-1) * heat t a a) (𝓝[>] 0)
      (𝓝 (√n * (√π)^(n-1) / ((∏ i : Fin n, (i.val.factorial:ℝ)) * 2^(n*(n-1)/2)))) := by
  simp only [heat,inv_mul_cancel]
  exact diagonal_limit hn

theorem gaussian (hn : 0 < n) (ht : 0 < t) (a x : SU n) :
    let D := frameCost n
    0 < D ∧ heat t a x ≤ heat (t/2) a a *
      exp (D*(t/2) - ((n:ℝ) - (a⁻¹*x).val.trace.re) / (4*D*t)) := by
  simp only [heat,inv_mul_cancel]
  exact ⟨frameCost_pos n,gaussian_time hn ht _⟩

theorem decay (hn : 0 < n) (k : ℕ) (a x : SU n) (hx : a ≠ x) :
    Tendsto (fun p : ℝ × SU n × SU n => heat p.1 p.2.1 p.2.2 / p.1^k)
      ((𝓝[>] 0) ×ˢ 𝓝 (a,x)) (𝓝 0) :=
  off_diagonal hn k a x hx

theorem formulas (hn : 0 < n) (ht : 0 < t) (a x : SU n)
    {u : Fin n → ℝ} (hu : Coordinates (a⁻¹*x).val u) :
    Weyl.kernel t u = (heat t a x:ℂ) ∧
    heat t a x = Lattice.wrap (π^2/t) u / Turns.scale n (π^2/t) := by
  refine ⟨Weyl.density_spec hn ht _ hu,?_⟩
  rw [heat,Weyl.density_eq hn ht,Turns.value_eq _ _ hu]

theorem any_solution (hn : 4 ≤ n) (ht : 0 < t) (h : Frame B)
    {K : ℝ → SU n → SU n → ℝ}
    (hk : ∀ a, From (by omega : 0 < n) h a (fun s => K s a)) : Rise (K t) :=
  obstruction hn ht hk

/-- Existence, uniqueness and the rising interval in arclength.
For each subsegment the displayed distance is the infimum over all
admissible lengths and the exponential attains that infimum. -/
theorem main (hn : 4 ≤ n) (ht : 0 < t) :
    let hn' : 0 < n := by omega
    let h := canonical_frame (⟨0,hn'⟩ : Fin n)
    (∀ a, From hn' h a (fun s => heat s a) ∧
      ∀ K, From hn' h a K → ∀ s, 0 < s → K s = heat s a) ∧
    ∃ (X : Mat n) (hX : PathInGroup X),
      let R := √((-(X*X).trace).re)
      star X = -X ∧ X.trace = 0 ∧ 0 < R ∧ Shortest X ∧ Minimizing X ∧
      ∃ b ∈ Set.Ioo (0:ℝ) R, ∀ a : SU n,
        let γ := fun s => a * ray X hX (s/R)
        let k := fun s => heat t a (γ s)
        γ 0 = a ∧
        (∀ r s, 0 ≤ r → r ≤ s → s ≤ R →
          sInf {L | ∃ g, HasLength g L ∧ g 0 = (γ r).val ∧ g 1 = (γ s).val} = s-r) ∧
        (∀ s ∈ Set.Ioo b R, 0 < deriv k s) ∧ StrictMonoOn k (Set.Ioo b R) := by
  have hn' : 0 < n := by omega
  let h := canonical_frame (⟨0,hn'⟩ : Fin n)
  obtain ⟨X,hX,hT,hl,hm,hp,b,hb,hr⟩ := MatrixHeat.rise hn ht
  exact ⟨fun a => ⟨heat_from hn' h a,fun _ hk _ hs => hk.unique hs⟩,
    X,hX,hT.1,hT.2,Real.sqrt_pos_of_pos hp,hl,hm,b,hb,hr⟩

#print axioms measure
#print axioms integration
#print axioms smooth
#print axioms characterization
#print axioms existence
#print axioms uniqueness
#print axioms probability
#print axioms convolution
#print axioms diagonal
#print axioms gaussian
#print axioms decay
#print axioms formulas
#print axioms any_solution
#print axioms main

end
end KernelStatement
