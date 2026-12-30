/-
The C4 exception resolved by its second layer, at the same two minimizing representatives.
-/
import PolarHeat.DoubleDerivative
import PolarHeat.DoubleExpansion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {f : Fin (3+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (3+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

namespace Full

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
variable [DiscreteTopology (half f)] [IsZLattice ℝ (half f)]
variable (h : Family r 0 l m f R) (hl : 0 < l) (law : Law (half f) R D)
include h hl law

theorem second_gradient : ∃ c : ℝ, c < 0 ∧
    Gradient f (fderiv ℝ (D.layer (rate (doubled 3 r 0 l m))) (center f)) c := by
  obtain ⟨a,b,c,ha,_,he⟩ := second_band h hl law
  have ht (i) := fixed_line ((D.layer_smooth (rate (doubled 3 r 0 l m))).differentiable
      (by simp) (center f)) (f i)
  simp only [he] at ht
  have hv (i) := (ht i).unique ((((double_partial h.toChart i).const_mul a).const_add c).add
    ((common_partial h.toChart (by decide) i).const_mul b))
  refine ⟨a * (-(2*π*√3)),mul_neg_of_pos_of_neg ha (neg_lt_zero.mpr (by positivity)),?_,?_⟩
  · simpa using hv 0
  intro i hi
  simpa [hi,(common_zero (by decide : 2 ≤ 3)).mpr rfl] using hv i

theorem second_rise : NormalRise (half f) D.profile := by
  obtain ⟨a,ha,hg⟩ := second_gradient h hl law
  exact point_rise h.toChart (by decide) (lower_gradients h hl law) hg ha.ne

end Full

theorem Family.full_rise [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    {n : ℕ} {g : Fin (n+1) → V} [DiscreteTopology (half g)] [IsZLattice ℝ (half g)]
    (h : Family r 0 l m g R) (hn : 2 ≤ n) (hc : n = 3 → 0 < l) (law : Law (half g) R D) :
    NormalRise (half g) D.profile := by
  rcases eq_or_ne n 3 with rfl|he
  · exact Full.second_rise h (hc rfl) law
  exact Full.full_rise h hn he law


end
end PolarHeat.ClassicalType
