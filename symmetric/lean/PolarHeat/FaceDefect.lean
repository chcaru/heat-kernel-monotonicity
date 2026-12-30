/-
Exact time residual of the second-order moving model kernel off the walls.
-/
import PolarHeat.MovingPulse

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

namespace Gauge
variable (a : Gauge R q)

def B (d : V) (u s : ℝ) (x : V) :=
  1 + u * a.one d (s,x) + u^2 * a.two d (s,x)

def kernel (d : V) (u s : ℝ) (x : V) := Y R q d u s x * a.B d u s x

lemma B_time (d : V) (u s : ℝ) (x : V) :
    HasDerivAt (fun r => a.B d r s x)
      (a.one d (s,x) + 2*u * a.two d (s,x)) u := by
  simpa [B] using! ((((hasDerivAt_id' u).mul_const (a.one d (s,x))).const_add 1).add
    (((hasDerivAt_id' u).pow 2).mul_const (a.two d (s,x))))

variable (c : CentralForm R L) (w : Weyl R) (e : Line R q d)
include c w e

lemma B_reg (u s : ℝ) : ContDiff ℝ ∞ (a.B d u s) := by
  obtain ⟨h,k,_⟩ := a.transport c w e
  exact (contDiff_const.add (contDiff_const.mul (slice_smooth h.smooth s))).add
    (contDiff_const.mul (slice_smooth k.smooth s))

lemma kernel_reg (u s : ℝ) : ContDiff ℝ ∞ (a.kernel d u s) :=
  (Y_smooth _ _ _ _ _).mul (a.B_reg c w e u s)

lemma transports (hx : Free R q x) (s : ℝ) :
    fderiv ℝ (slice (a.one d) s) x (x-s • d) + a.one d (s,x) = a.potential x ∧
    fderiv ℝ (slice (a.two d) s) x (x-s • d) + 2*a.two d (s,x) =
      rationalOp R q (slice (a.one d) s) x + a.potential x * a.one d (s,x) ∧
    a.rest d (s,x) = rationalOp R q (slice (a.two d) s) x +
      a.potential x * a.two d (s,x) := by
  obtain ⟨h,k,_⟩ := a.transport c w e
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.cast_zero,zero_add,one_mul] using!
      ride_law (a.stable c w).smooth 0 d s x
  · have he := ride_law (a.op_sym h c w).smooth 1 d s x
    rw [Nat.cast_one,one_add_one_eq_two,op,h.eq hx] at he
    exact he
  · rw [rest,op,k.eq hx]

lemma B_defect (hx : Free R q x) (s : ℝ) (hu : 0 < u) :
    a.one d (s,x) + 2*u * a.two d (s,x) =
      rationalOp R q (a.B d u s) x - fderiv ℝ (a.B d u s) x (x-s • d) / u +
        a.potential x * a.B d u s x - u^2 * a.rest d (s,x) := by
  obtain ⟨h,k,_⟩ := a.transport c w e
  obtain ⟨h₁,h₂,h₃⟩ := a.transports c w e hx s
  have hh := slice_smooth h.smooth s
  have hk := slice_smooth k.smooth s
  rw [show a.B d u s = (fun y => 1 + u * slice (a.one d) s y + u^2 * slice (a.two d) s y)
      from rfl,rational_poly (hh.of_le (by decide)) (hk.of_le (by decide)),
      polynomial_derivative hh hk,h₃]
  rw [show ∀ a b : ℝ, (u*a + u^2*b)/u = a + u*b from fun a b => by field_simp]
  change _ = _ - _ + a.potential x * (1 + u * a.one d (s,x) + u^2 * a.two d (s,x)) - _
  linear_combination h₁ + u * h₂

theorem kernel_time (hx : Free R q x) (s : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v => a.kernel d v s x)
      (rationalOp R q (a.kernel d u s) x + a.potential x * a.kernel d u s x -
        u^2 * Y R q d u s x * a.rest d (s,x)) u := by
  convert! (Y_time e hx s hu).fun_mul (a.B_time d u s x) using 1
  unfold kernel
  rw [Y_mul (a.B_reg c w e u s),a.B_defect c w e hx s hu]
  ring
end Gauge
end
end PolarHeat.Stratum
