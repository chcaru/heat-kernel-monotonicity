/-
Integrate the estimates, retaining the relative form for the value and tangential derivative.
-/
import PolarHeat.MovingError

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

namespace LocalData
variable (m : LocalData R G q d)

def initial (t s : ℝ) := P R q d t s * m.start t s
def terminal (ε t s : ℝ) := P R q d t s * m.I t (ε*t) s
def step (t u s : ℝ) := if u = 0 then m.initial t s else P R q d t s * m.I t u s
def rate (t u s : ℝ) := P R q d t s * m.J t u s
def bound (M : ℝ) := 6*M^2 * (volume.real (tsupport m.χ) + 1)

lemma bound_pos {M : ℝ} (hm : 1 ≤ M) : 0 < m.bound M := by
  have hm' : 0 < M := by linarith
  have hs : 0 ≤ volume.real (tsupport m.χ) := ENNReal.toReal_nonneg
  unfold bound
  positivity

lemma integrate_bound (hu : 0 < u) (ht : u < t) (s M : ℝ)
    (h : ∀ x, |f x| ≤ m.errorBound M t u s x) :
    |∫ x, f x| ≤ m.bound M * t * (|m.step t u s| + 1) := by
  have hS := m.cut.compact.isCompact
  have hc : Integrable ((tsupport m.χ).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  have hi : Integrable (m.mainTerm t u s) :=
    (m.I_regular hu ht s).1.const_mul _
  have he : Integrable (m.errorBound M t u s) :=
    (hi.add hc).const_mul _
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg (f x)) he (Eventually.of_forall h)).trans ?_)
  unfold errorBound
  rw [integral_const_mul,integral_add hi hc,integral_indicator_const _ hS.measurableSet,
    smul_eq_mul,mul_one,step,if_neg hu.ne',bound]
  have hh : (∫ x, m.mainTerm t u s x) = P R q d t s * m.I t u s :=
    integral_const_mul _ _
  rw [hh,mul_right_comm (6*M^2) (volume.real _ + 1) t,mul_assoc (6*M^2*t)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hu.trans ht).le)
  have hs : 0 ≤ volume.real (tsupport m.χ) := ENNReal.toReal_nonneg
  nlinarith [le_abs_self (P R q d t s * m.I t u s),
    mul_nonneg hs (abs_nonneg (P R q d t s * m.I t u s))]

lemma rate_eq (t u s : ℝ) : m.rate t u s = ∫ x, m.fluxTerm t u s x :=
  (integral_const_mul _ _).symm

lemma rate_deriv (ht : u < t) (s : ℝ) :
    HasDerivAt (m.rate t u) (∫ x, m.slopeTerm t u s x) s := by
  obtain ⟨hv,hd,h⟩ := m.J_param ht s
  convert! (P_slope R q d t s).fun_mul h using 1
  unfold slopeTerm
  rw [integral_add (hv.const_mul _) (hd.const_mul _),integral_const_mul,integral_const_mul]
  rfl
end LocalData
end
end PolarHeat.Stratum
