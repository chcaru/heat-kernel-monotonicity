/-
The loss from the peak at zero is a symmetric trigonometric
polynomial. Its expectation tends to zero by the finite heat equation.
-/
import MatrixHeat.Positive

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory
open RayCount Laurent Contour Sampling

variable {n : ℕ} {u : Vec n} {t : ℝ}

def spread (u : Vec n) : ℝ := peak (0 : Vec n) 0 - peak 0 u

theorem spread_cont : Continuous (spread (n := n)) := continuous_const.sub (peak_cont _)

theorem spread_nonneg (u : Vec n) : 0 ≤ spread u := by
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro i _
  rw [phase_self,Complex.one_re]
  exact add_le_add_right (phase_bounds _ _).2 _

theorem spread_zero (hu : spread u = 0) (i : Fin n) :
    zeta (u i) = zeta ((0:Vec n) i) :=
  peak_equal (sub_eq_zero.mp hu).le i

theorem spread_perm (u : Vec n) (p : Equiv.Perm (Fin n)) : spread (u ∘ p) = spread u := by
  unfold spread peak
  congr 1
  exact Equiv.sum_comp p (fun i => 1 + (matchPhase (u i) 0).re)

theorem spread_waves : Waves (fun v : Vec n => (spread v:ℂ)) := by
  have he := (Waves.one.scale (peak (0:Vec n) 0:ℂ)).add
    ((peak_waves (0:Vec n)).scale (-1))
  simpa only [spread,Complex.ofReal_add,Complex.ofReal_neg,mul_one,neg_one_mul,sub_eq_add_neg] using he

theorem spread_mode (hn : 0 < n) (k : ℕ) :
    ∃ G, Test hn G ∧ ∀ u, ∑ i, u i = 0 → G (point u) = ((spread u ^ k:ℝ):ℂ) := by
  have he : Waves (fun v : Vec n => ((spread v ^ k:ℝ):ℂ)) := by
    simp only [Complex.ofReal_pow]
    exact spread_waves.pow k
  exact he.realize hn fun u p => by rw [spread_perm]

def law (b : Fin n) (t : ℝ) := Geometric.sample b (density t)

theorem law_cont (b : Fin n) (ht : 0 < t) : Continuous (law b t) :=
  Geometric.sample_cont b (density_cont (by have := b.isLt; omega) ht)

theorem law_nonneg (b : Fin n) (ht : 0 < t) (x : Vec n) : 0 ≤ law b t x :=
  div_nonneg (mul_nonneg (density_nonneg (by have := b.isLt; omega) ht _) (sq_nonneg _))
    (Nat.cast_nonneg _)

theorem law_mass (b : Fin n) (ht : 0 < t) : (∫ x, law b t x ∂cube n) = 1 := by
  unfold law Geometric.sample
  rw [integral_div]
  exact mass b ht

theorem sample_law (b : Fin n) (t : ℝ) (G : Mat n → ℂ) :
    sample b t G = ∫ x, (law b t x:ℂ) * G (point (chart b x)) ∂cube n := by
  rw [sample,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [chart_rho,law,Geometric.sample,Geometric.den,Complex.ofReal_div,Complex.ofReal_natCast,
    div_mul_eq_mul_div]

theorem spread_limit (b : Fin n) :
    Tendsto (fun t => ∫ x, law b t x * spread (chart b x) ∂cube n) (𝓝[>] 0) (𝓝 0) := by
  have hn : 0 < n := by have := b.isLt; omega
  obtain ⟨G,hg,h⟩ := spread_mode hn 1
  have he := hg.initial b
  have hz := h 0 (by simp)
  rw [point_zero,pow_one,spread,sub_self,Complex.ofReal_zero] at hz
  rw [hz] at he
  have hl := Complex.continuous_re.continuousAt.tendsto.comp he
  rw [Complex.zero_re] at hl
  refine hl.congr fun t => ?_
  simp only [Function.comp_apply,sample_law,h _ (chart_sum _ _),pow_one,
    ← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

end
end HeatKernel.FirstFoot.MatrixHeat
