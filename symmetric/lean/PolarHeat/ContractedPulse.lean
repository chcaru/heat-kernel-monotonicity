/-
The exact Gaussian center, phase and exponent in the terminal time calculation.
-/
import PolarHeat.TerminalSeries
import PolarHeat.FaceNormalization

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

variable {A B T : ℝ → ℝ × V → ℝ} {H' F' : ℝ × V → ℝ}

variable {ε b r : ℝ} {G : ℝ → V → ℝ}

variable [FiniteDimensional ℝ V]

def depth (R : ι → Factor V) (q : V) :=
  ((finrank ℝ V : ℝ) + height R (thru R q))/2

lemma depth_eq (h : StarFlow R G) (e : Line R q d) :
    order R q - beta R q - exponent R = -depth R q := by
  rw [order,beta,height_split h e,depth]
  ring

omit [FiniteDimensional ℝ V] in
lemma gaussian_split (he : 0 < ε) (hl : ε < 1) (ht : 0 < t) (x z : V) :
    ‖z‖^2/(4*t) + -(‖x-z‖^2)/(4*(ε*t)) + -(‖x‖^2)/(4*((1-ε)*t)) =
      -(‖x-(1-ε) • z‖^2)/(4*(ε*(1-ε)*t)) := by
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,mul_pow,
    Real.norm_of_nonneg (sub_nonneg.mpr hl.le),real_inner_smul_right]
  have ha := sub_pos.mpr hl
  field_simp
  ring

omit [FiniteDimensional ℝ V] in
lemma center_phase (he : 0 < ε) (hl : ε < 1) (ht : 0 < t) (q d : V) (s : ℝ) (x : V) :
    ‖q+s • d‖^2/(4*t) + -(‖x-s • d‖^2)/(4*(ε*t)) +
      -(‖q+x‖^2)/(4*((1-ε)*t)) =
      -(‖x-center q d ε s‖^2)/(4*(ε*(1-ε)*t)) := by
  have hh := gaussian_split he hl ht (q+x) (q+s • d)
  rw [add_sub_add_left_eq_sub,show q+x-(1-ε) • (q+s • d) =
    x-center q d ε s from by rw [center_eq];module] at hh
  exact hh

def prefactor (R : ι → Factor V) (q : V) (ε : ℝ) :=
  ε^(-beta R q) * (1-ε)^(-exponent R)

theorem pulse_pair (h : StarFlow R G) (e : Line R q d) (he : 0 < ε)
    (hl : ε < 1) (ht : 0 < t) (s : ℝ) (x : V) :
    P R q d t s * Y R q d (ε*t) s x * pulse (exponent R) ((1-ε)*t) (q+x) =
      prefactor R q ε * t^(-depth R q) *
        exp (-(‖x-center q d ε s‖^2)/(4*(ε*(1-ε)*t))) := by
  rw [P_eq,Y,pulse_eq,pulse_eq,prefactor,mul_rpow he.le ht.le,
    mul_rpow (sub_nonneg.mpr hl.le) ht.le,← center_phase he hl ht,exp_add,exp_add,
    ← depth_eq h e,rpow_sub ht,rpow_sub ht,rpow_neg ht.le,rpow_neg ht.le]
  ring
end
end PolarHeat.Stratum
