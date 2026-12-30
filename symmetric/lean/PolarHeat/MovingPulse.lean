/-
A Gaussian centered on the incident stratum solves the homogeneous rational equation.
-/
import PolarHeat.DirectPulse
import PolarHeat.PolynomialOperator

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

def degree (R : ι → Factor V) (q : V) :=
  ∑ i ∈ incident R q, (R i).m

def beta (R : ι → Factor V) (q : V) :=
  ((finrank ℝ V : ℝ) + degree R q) / 2

def Y (R : ι → Factor V) (q d : V) (u s : ℝ) (x : V) :=
  pulse (beta R q) u (x-s • d)

omit [FiniteDimensional ℝ V] in
lemma Y_pos (R : ι → Factor V) (q d : V) (hu : 0 < u) (s : ℝ) (x : V) :
    0 < Y R q d u s x := pulse_pos _ hu _

omit [FiniteDimensional ℝ V] in
lemma Y_smooth (R : ι → Factor V) (q d : V) (u s : ℝ) :
    ContDiff ℝ ∞ (Y R q d u s) :=
  (pulse_smooth _ _).comp (contDiff_id.sub contDiff_const)

omit [FiniteDimensional ℝ V] in
lemma Y_first (R : ι → Factor V) (q d : V) (u s : ℝ) (x v : V) :
    fderiv ℝ (Y R q d u s) x v = -Y R q d u s x / u * (⟪x-s • d,v⟫/2) := by
  unfold Y
  rw [translate_deriv ((pulse_smooth _ _).of_le (by decide)),pulse_first]

omit [FiniteDimensional ℝ V] in
lemma Y_base (R : ι → Factor V) (q d : V) (u s : ℝ) (x : V) :
    HasDerivAt (fun v => Y R q d u v x)
      (Y R q d u s x / u * (⟪x-s • d,d⟫/2)) s := by
  have hd : HasDerivAt (fun v : ℝ => x-v • d) (-d) s := by
    simpa using! ((hasDerivAt_id' s).smul_const d).const_sub x
  convert! (((pulse_smooth (beta R q) u).differentiable (by simp)
    (x-s • d)).hasFDerivAt.comp_hasDerivAt s hd) using 1
  rw [pulse_first,inner_neg_right,Y]
  ring

lemma Y_time (e : Line R q d) (hx : Free R q x) (s : ℝ) (hu : 0 < u) :
    HasDerivAt (fun t => Y R q d t s x) (rationalOp R q (Y R q d u s) x) u := by
  have hh : euclidean (Y R q d u s) x = euclidean (pulse (beta R q) u) (x-s • d) := by
    unfold euclidean Y
    simp only [translate_second ((pulse_smooth _ _).of_le (by decide))]
  have he (i : ι) (hi : i ∈ incident R q) :
      (R i).m * fderiv ℝ (Y R q d u s) x (R i).a / ⟪(R i).a,x⟫ =
        -Y R q d u s x / (2*u) * (R i).m := by
    rw [Y_first,real_inner_comm (R i).a (x-s • d),inner_sub_right,real_inner_smul_right,
      e.tangent i (mem_inc.mp hi),mul_zero,sub_zero]
    have hn := hx i hi
    field_simp
  convert! pulse_time (beta R q) hu (x-s • d) using 1
  rw [rationalOp,hh,pulse_trace,sum_congr rfl he,← mul_sum]
  unfold Y beta degree
  ring

lemma Y_mul (hf : ContDiff ℝ ∞ f) (R : ι → Factor V) (q d : V) (u s : ℝ) (x : V) :
    rationalOp R q (fun y => Y R q d u s y * f y) x =
      Y R q d u s x * (rationalOp R q f x - fderiv ℝ f x (x-s • d) / u) +
        f x * rationalOp R q (Y R q d u s) x := by
  rw [rational_mul ((Y_smooth _ _ _ _ _).contDiffAt.of_le (by decide))
      (hf.contDiffAt.of_le (by decide)),Y_first,real_inner_comm (gradV f x) _,gradV_inner]
  ring
end
end PolarHeat.Stratum
