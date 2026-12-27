/-
Normalizing any positive classical flow with a single pole yields
the unit-mass solution of all the weak equations.
-/
import FirstFoot.GeometricPole

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

variable {b : Fin n} {K : ℝ → SU n → ℝ} {F : ℝ → Mat n → ℂ}

def scaled (c : ℝ) (K : ℝ → SU n → ℝ) := fun t g => c * K t g

theorem scaled_total (b : Fin n) (K : ℝ → SU n → ℝ) (t c : ℝ) :
    total b (scaled c K t) = c * total b (K t) := by
  rw [total,total,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [scaled,sample,mul_assoc,mul_div_assoc]

theorem scaled_moment (b : Fin n) (K : ℝ → SU n → ℝ) (p : Fin n → ℤ) (t c : ℝ) :
    momentOf b p (scaled c K t) = (c:ℂ) * momentOf b p (K t) := by
  simp only [momentOf,scaled,Complex.ofReal_mul,mul_assoc,integral_const_mul,mul_div_assoc]

theorem OffPole.scaled (hd : OffPole K) (c : ℝ) : OffPole (scaled c K) := by
  intro g hg
  simpa only [Geometric.scaled,mul_zero] using (hd g hg).const_mul c

theorem Flow.scaled_source (h : Flow b K F) (hd : OffPole K)
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    PointSource b (scaled (total b (K 1))⁻¹ K) := by
  have ha := total_pos b (h.extension 1 zero_lt_one).continuous (hp 1 zero_lt_one)
  refine (hd.scaled _).source ?_ ?_ ?_
  · exact fun s hs => continuous_const.mul (h.extension s hs).continuous
  · exact fun s hs g => mul_pos (inv_pos.mpr ha) (hp s hs g)
  · intro s hs
    rw [scaled_total,h.conservation hs,inv_mul_cancel₀ ha.ne']

theorem Flow.scaled_tests (h : Flow b K F) (hd : OffPole K)
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    HeatTests b (scaled (total b (K 1))⁻¹ K) := by
  intro p
  refine ⟨initial_moments (h.scaled_source hd hp) p,?_⟩
  intro s hs
  dsimp only
  simp_rw [scaled_moment]
  rw [mul_left_comm]
  exact (Torus.moments h.equation hs p).const_mul _

theorem Flow.proportional (h : Flow b K F) (hd : OffPole K)
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, 0 < s → ∀ g, K s g = c * density s g := by
  have ha := total_pos b (h.extension 1 zero_lt_one).continuous (hp 1 zero_lt_one)
  refine ⟨_,ha,?_⟩
  intro s hs g
  have hc : Continuous (scaled (total b (K 1))⁻¹ K s) :=
    continuous_const.mul (h.extension s hs).continuous
  have hf : ClassFunction (scaled (total b (K 1))⁻¹ K s) :=
    fun v w U he => congrArg ((total b (K 1))⁻¹ * ·) ((h.extension s hs).central v w U he)
  have he := congrFun (heat_unique b hs hc hf (h.scaled_tests hd hp)) g
  rw [← he,scaled,mul_inv_cancel_left₀ ha.ne']

end
end HeatKernel.FirstFoot.Geometric
