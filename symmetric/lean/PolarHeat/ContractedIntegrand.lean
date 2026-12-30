/-
Exact identity for the integrand in coordinates at the contracted center.
-/
import PolarHeat.ContractedPulse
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

namespace LocalData
variable (m : LocalData R G q d)

variable {ε r : ℝ} (j : InteriorAt R ((1-ε) • q) G)

omit [FiniteDimensional ℝ V] in
include j in
lemma mass_positive : 0 < heatMass R G := by
  rw [j.mass_eq]
  exact j.package.positive

def constant (R : ι → Factor V) (G : ℝ → V → ℝ) (q : V) (ε : ℝ) :=
  (ε*(1-ε))^(depth R q) * prefactor R q ε / heatMass R G

omit [FiniteDimensional ℝ V] in
include j in
lemma constant_pos (he : 0 < ε) (hl : ε < 1) : 0 < constant R G q ε := by
  have hp := mass_positive j
  have hb := sub_pos.mpr hl
  unfold constant prefactor
  positivity

lemma main_site (he : 0 < ε) (hl : ε < 1) (ht : 0 < t) (s : ℝ) (y : V) :
    heatMass R G * m.mainTerm t (ε*t) s (site q d ε (s,y)) =
      prefactor R q ε * t^(-depth R q) * exp (-(‖y‖^2)/(4*(ε*(1-ε)*t))) *
        D0 R q y * m.localPart ε t (s,y) := by
  let x := site q d ε (s,y)
  have hh := pulse_pair m.flow m.line he hl ht s x
  rw [show x-center q d ε s = y from by rw [show x = _ from shift_center q d ε s y,
    add_sub_cancel_left]] at hh
  have hp := congrArg (· * reversePulse (exponent R) ((1-ε)*t) (q+x)) hh
  rw [mul_assoc,reversePulse_mul _ (mul_pos (sub_pos.mpr hl) ht),mul_one] at hp
  have hv : W R q x = D0 R q y * weight R q (walls R q) x := by
    rw [weight_split m.line,show D0 R q x = _ from spot_thru R q d m.line ε s y]
  rw [mainTerm_eq,base,Gauge.U,show t - ε*t = (1-ε)*t by ring,localPart,profile,weightAt]
  dsimp only
  have hz : spot q d (1-ε) (s,y) = q+x := by simp [x,site]
  rw [hz,hv]
  simp only [show site q d ε (s,y) = x from rfl]
  rw [mul_right_comm (P R q d t s) _ (Y R q d (ε*t) s x),hp]
  ring
end LocalData
end
end PolarHeat.Stratum
