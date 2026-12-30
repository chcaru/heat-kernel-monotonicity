/-
The product hemisphere is an open coordinate domain on the simultaneous quotient.
-/
import PolarHeat.SphereHemisphere
import PolarHeat.RoundTopology
import Mathlib.Analysis.InnerProductSpace.ProdL2

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

abbrev Two (F : Type) := WithLp 2 (F × F)

def split (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Two F ≃L[ℝ] F × F :=
  WithLp.prodContinuousLinearEquiv 2 ℝ F F

namespace Frames
variable (s : Frames E F)

def pair (r ρ : ℝ) (a : Pair E) (z : Two F) : Pair E :=
  (s.parametrization r a.1 z.fst,s.parametrization ρ a.2 z.snd)

def recover (r ρ : ℝ) (a b : Pair E) : Two F :=
  WithLp.toLp 2 (s.inverse r a.1 b.1.val,s.inverse ρ a.2 b.2.val)

lemma recover_pair (hr : 0 < r) (hρ : 0 < ρ) (a : Pair E) (z : Two F) :
    s.recover r ρ a (s.pair r ρ a z) = z := by
  simp only [recover,pair,s.inverse_param hr,s.inverse_param hρ]
  rfl

lemma recover_anti (r ρ : ℝ) (a b : Pair E) : s.recover r ρ a (anti b) = s.recover r ρ a b := by
  simp [recover,anti,opposite,s.inverse_neg]

lemma pair_zero (r ρ : ℝ) (a : Pair E) : s.pair r ρ a 0 = a := by
  simp [pair,parametrization,s.graph_zero]

lemma pair_cont (r ρ : ℝ) (a : Pair E) : Continuous (s.pair r ρ a) :=
  ((s.param_cont r a.1).prodMap (s.param_cont ρ a.2)).comp (split F).continuous

lemma pair_open (hr : 0 < r) (hρ : 0 < ρ) (a : Pair E) : IsOpenMap (s.pair r ρ a) :=
  ((s.param_open hr a.1).prodMap (s.param_open hρ a.2)).comp (split F).isOpenMap

lemma pair_embedding [FiniteDimensional ℝ E] (h : Projection r ρ p) (a : Pair E) :
    Topology.IsOpenEmbedding (p ∘ s.pair r ρ a) := by
  refine .of_continuous_injective_isOpenMap (h.continuous.comp (s.pair_cont r ρ a)) ?_
    (h.open_map.comp (s.pair_open h.pos h.right a))
  intro u v he
  have hu := s.recover_pair h.pos h.right a u
  rcases (h.fiber _ _).mp he with hh|hh
  · rw [hh,s.recover_pair h.pos h.right] at hu
    exact hu.symm
  rw [hh,s.recover_anti,s.recover_pair h.pos h.right] at hu
  exact hu.symm
end Frames
end
end PolarHeat.Round
