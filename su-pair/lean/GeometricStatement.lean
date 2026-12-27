/-
A classical class heat equation written entirely with matrix
exponentials. The ambient functions only extend the given group
values. They need not be invariant outside SU(n). The pole strength
is arbitrary, and no spectral or integral hypothesis enters main.
-/
import FirstFoot

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.Geometric
open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator

namespace GeometricStatement
noncomputable section

variable {n : ℕ} {b : Fin n} {K : ℝ → SU n → ℝ} {F : ℝ → Mat n → ℂ} {t : ℝ}

theorem operator (b : Fin n) (G : Mat n → ℂ) (M : Mat n) :
    let Q := fun X : Mat n => iteratedDeriv 2 (fun r : ℝ => G (M * NormedSpace.exp (r • X))) 0
    let D := fun v => generator (Weyl.chart b v)
    let R := fun (i j : Fin n) (c : ℂ) =>
      Matrix.single i j c + Matrix.single j i (-star c)
    laplace b G M =
      ((∑ i, Q (D (Pi.single i 1))) - Q (D 1) / n) / (4 * (π:ℂ)^2) +
      ∑ i, ∑ j ∈ Ioi i, (Q (R i j 1) + Q (R i j Complex.I)) / 2 := by
  rfl

theorem radial (b : Fin n) {H : SU n → ℝ} {G : Mat n → ℂ} (h : Extension H G)
    (x : Fin n → ℝ) :
    let f := fun y => G (point (Weyl.chart b y)) * Weyl.delta (Weyl.chart b y)
    let D := fun v : Fin n → ℝ => fderiv ℝ (fun y => fderiv ℝ f y v) x v
    ((∑ i, D (Pi.single i 1)) - D 1 / n) / (4 * (π:ℂ)^2) +
        (Weyl.rhoSq n:ℂ) * f x =
      laplace b G (point (Weyl.chart b x)) * Weyl.delta (Weyl.chart b x) :=
  radial_identity b h x

theorem equation (h : Flow b K F) :
    Torus.Equation (fun s x => (K s (Weyl.groupPoint b x):ℂ) * Weyl.delta (Weyl.chart b x)) :=
  h.equation

theorem normalized (h : Flow b K F) (hi : Torus.PointSource b K) (ht : 0 < t) :
    K t = Weyl.density t :=
  h.value hi ht

theorem conserved (h : Flow b K F) (ht : 0 < t) : total b (K t) = total b (K 1) :=
  h.conservation ht

theorem source (h : Flow b K F) (h0 : OffPole K) (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    Torus.PointSource b (fun s g => (total b (K 1))⁻¹ * K s g) :=
  h.scaled_source h0 hp

theorem proportional (h : Flow b K F) (h0 : OffPole K) (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, 0 < s → ∀ g, K s g = c * Weyl.density s g :=
  h.proportional h0 hp

theorem ambient (hn : 4 ≤ n) (b : Fin n) (ht : 0 < t)
    (hs : ∀ s, 0 < s → ContDiff ℝ 2 (F s))
    (he : ∀ s, 0 < s → ∀ g : SU n, F s g.val = (K s g:ℂ))
    (hc : ∀ s, 0 < s → ∀ g h : SU n, ∀ U : unitary (Mat n),
      g.val * (U : Mat n) = (U : Mat n) * h.val → K s g = K s h)
    (hl : ContinuousOn (fun p : ℝ × SU n => laplace b (F p.1) p.2.val)
      (Set.Ioi 0 ×ˢ Set.univ))
    (heat : ∀ s, 0 < s → ∀ g : SU n,
      HasDerivAt (fun r => (K r g:ℂ)) (laplace b (F s) g.val) s)
    (h0 : ∀ g : SU n, g ≠ 1 →
      Tendsto (fun p : ℝ × SU n => K p.1 p.2) ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0))
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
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
  geometric_rise hn ht (b := b) (F := F)
    ⟨fun s h => ⟨hs s h,he s h,hc s h⟩,hl,heat⟩ h0 hp

theorem speed (X : Mat n) (hs : star X = -X) (ht : X.trace = 0) (g : SU n) :
    ∑ j, ∑ i, Complex.normSq ((g.val * X) i j) = (-(X * X).trace).re :=
  Tangent.speed ⟨hs,ht⟩ g

theorem frame (b : Fin n) :
    (∀ i, star (canonical n i) = -canonical n i ∧ (canonical n i).trace = 0) ∧
    ∀ X : Mat n, star X = -X → X.trace = 0 →
      (∑ i, (-(X * canonical n i).trace).re • canonical n i) = X :=
  ⟨(canonical_frame b).tangent,fun X hs ht => (canonical_frame b).reconstruct X ⟨hs,ht⟩⟩

variable {ι : Type} [Fintype ι] {B : ι → Mat n}

theorem squares (h : Frame B) (b : Fin n) {H : SU n → ℝ} {G : Mat n → ℂ}
    (hg : Extension H G) (g : SU n) :
    (∑ i, iteratedDeriv 2 (fun r : ℝ =>
      (H (g * ray (B i) (h.tangent i).path r):ℂ)) 0) = laplace b G g.val :=
  h.operator_eq b hg g

theorem main (hn : 4 ≤ n) (ht : 0 < t) (h : Frame B)
    (hs : ∀ s, 0 < s → ∃ G : Mat n → ℂ, ContDiff ℝ 2 G ∧ ∀ g : SU n, G g.val = (K s g:ℂ))
    (hc : ∀ s, 0 < s → ∀ g v : SU n, ∀ U : unitary (Mat n),
      g.val * (U : Mat n) = (U : Mat n) * v.val → K s g = K s v)
    (hl : ContinuousOn (fun p : ℝ × SU n => h.operator (K p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ))
    (heat : ∀ s, 0 < s → ∀ g : SU n,
      HasDerivAt (fun r => (K r g:ℂ)) (∑ i, iteratedDeriv 2 (fun r : ℝ =>
        (K s (g * ray (B i) (h.tangent i).path r):ℂ)) 0) s)
    (h0 : ∀ g : SU n, g ≠ 1 →
      Tendsto (fun p : ℝ × SU n => K p.1 p.2) ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0))
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    (∃ c : ℝ, 0 < c ∧ ∀ s, 0 < s → ∀ g, K s g = c * Weyl.density s g) ∧
    Rises (K t) ∧ ¬ (∀ (X : Mat n) (hX : PathInGroup X),
      star X = -X → X.trace = 0 → 0 < (-(X * X).trace).re →
      Minimizing X → AntitoneOn (fun r => K t (ray X hX r)) (Set.Ioo (0:ℝ) 1)) := by
  have ha : ClassicalFlow h K := ⟨hs,hc,hl,heat⟩
  exact ⟨ha.proportional (by omega) h0 hp,intrinsic_rise hn ht ha h0 hp,
    geometric_failure hn ht ha h0 hp⟩

#print axioms operator
#print axioms radial
#print axioms equation
#print axioms normalized
#print axioms conserved
#print axioms source
#print axioms proportional
#print axioms ambient
#print axioms speed
#print axioms frame
#print axioms squares
#print axioms main

end
end GeometricStatement
