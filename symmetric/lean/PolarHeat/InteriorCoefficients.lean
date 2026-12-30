/-
Separate the first coefficient from a smooth quadratic tail on the open cell.
-/
import PolarHeat.ScaledPolarTime
import PolarHeat.HeatCoefficients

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

structure PulsePolynomial (F : ℝ → V → ℝ) where
  linear : V → ℝ
  rest : ℝ → V → ℝ
  first : ContDiff ℝ ∞ linear
  tail : ContDiff ℝ ∞ (Function.uncurry rest)
  formula : ∀ t z, F t z = F 0 z + t * linear z + t^2 * rest t z

structure InteriorAt (R : ι → Factor V) (x : V) (G : ℝ → V → ℝ) where
  F : ℝ → V → ℝ
  b : ℕ
  order : 4 < b
  package : ExpansionAt x G (exponent R) F b
  poly : PulsePolynomial F
  base : F 0 =ᶠ[𝓝 x] amp R

namespace PulsePolynomial

theorem exists_approx {g : V → Form V} (h : Normalized g) (j : ℕ) :
    Nonempty (PulsePolynomial (approx g (j+1))) := by
  induction j with
  | zero =>
    refine ⟨coeff g 1,fun _ _ => 0,h.coeff_smooth 1,contDiff_const,?_⟩
    intro t y
    simp [approx]
  | succ j ih =>
    obtain ⟨c⟩ := ih
    refine ⟨c.linear,fun t y => c.rest t y + t^j * coeff g (j+1+1) y,c.first,
      c.tail.add ((contDiff_fst.pow _).mul ((h.coeff_smooth _).comp contDiff_snd)),?_⟩
    intro t y
    rw [approx_zero,approx]
    dsimp only
    rw [c.formula,approx_zero,pow_succ,pow_succ]
    ring

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def pre (p : PulsePolynomial F) (i : W →ₗᵢ[ℝ] V) : PulsePolynomial (fun t => F t ∘ i) where
  linear := p.linear ∘ i
  rest := fun t => p.rest t ∘ i
  first := p.first.comp i.contDiff
  tail := p.tail.comp (contDiff_fst.prodMk (i.contDiff.comp contDiff_snd))
  formula := fun t z => p.formula t (i z)
end PulsePolynomial
end
end PolarHeat.Riemann
