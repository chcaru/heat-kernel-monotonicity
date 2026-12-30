/-
Complex weighted Green identity on the full classical domain.
-/
import PolarHeat.PairComponents
import PolarHeat.RadialGreenTest

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

variable {U : V → ℂ}

theorem green_test (p : CentralForm R L) (hn : Natural R n)
    (hu : ComplexEigen R L t U) (h : ClassicalPair L R F G) :
    pair μ R n U G = (t:ℂ) * pair μ R n U F := by
  have a : Periodic L (fun x => (F x).re) :=
    fun x z hz => congrArg Complex.re (h.first.2.1 x z hz)
  have c : Periodic L (fun x => (F x).im) :=
    fun x z hz => congrArg Complex.im (h.first.2.1 x z hz)
  have u : Continuous (fun x => (G x).re) := Complex.continuous_re.comp h.second.1
  have v : Continuous (fun x => (G x).im) := Complex.continuous_im.comp h.second.1
  apply Complex.ext
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      b.pair_re hu.cont h.second.1,b.pair_re hu.cont h.first.1,
      b.test_classical p hn hu.1 a u h.re,b.test_classical p hn hu.2 c v h.im,mul_sub]
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    b.pair_im hu.cont h.second.1,b.pair_im hu.cont h.first.1,
    b.test_classical p hn hu.1 c v h.im,b.test_classical p hn hu.2 a u h.re,mul_add]

end Average

end
end PolarHeat.Harmonic
