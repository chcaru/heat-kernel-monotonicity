/-
Intrinsic restricted geometry and strict monotonicity for the simultaneous antipodal quotient.
-/
import PolarHeat.RoundRestricted
import PolarHeat.RestrictedPresentation
import PolarHeat.RoundRealization
import PolarHeat.DiagonalPair

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Frames RoundRoot
variable [Nonempty X]

theorem Joint.coordinates (b : Joint X) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (Q : Bool → PDE.Factor V)
      (L : Submodule ℤ V) (g : MetricRoots X Q L),
      PolarAnalysis g ∧ PDE.PositiveForm Q L ∧ Deck.Lock Q L true false ∧
      L = Deck.diagonal Q true false := by
  obtain ⟨D,d₁,d₂,d₃,hd,z,hz,q,hq,hc⟩ := b
  let h : Projection z z q := ⟨hz,hz,hq,hc⟩
  let G := EuclideanSpace ℝ (Fin (finrank ℝ D - 1))
  have hg : 2 ≤ finrank ℝ G := by simp [G]; omega
  haveI : Nontrivial G := finrank_pos_iff.mp (by omega : 0 < finrank ℝ G)
  obtain ⟨v,hv⟩ := exists_ne (0:G)
  let u : UnitVec G := ⟨‖v‖⁻¹ • v,by rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  haveI : Nonempty (UnitVec G) := ⟨u⟩
  obtain ⟨s⟩ := planes D
  obtain ⟨a,-⟩ := hq (Classical.arbitrary X)
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  obtain ⟨g,-,-,hc,ha,-⟩ := (s.restricted h u a hg).presentation (s.realized h)
  refine ⟨Two ℝ,_,_,_,roots u z z,RoundRoot.periods u z z,g,ha,?_,locked u hz,rfl⟩
  exact PDE.positive_lock (locked u hz) hc.central.periods
    (fun i => by cases i <;> simp) (independent u hz hz)

theorem Joint.order [CompactSpace X] (b : Joint X) : Dichotomy X True := by
  obtain ⟨V,h₁,h₂,h₃,Q,L,g,a,h,-⟩ := b.coordinates
  exact a.order h
end
end PolarHeat.Round
