/-
Differentiate the exterior integrand at fixed spatial position so no heat-kernel derivative enters.
-/
import PolarHeat.ExteriorAmplitude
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

variable {b : ℝ × V → ℝ}

def farField (ε : ℝ) (b : ℝ × V → ℝ) (t s : ℝ) (x : V) :=
  P R q d t s * Y R q d (ε*t) s x * m.farAmp ε b (t,s,x) * m.a.U G (t-ε*t) x

lemma rem_reg (hl : ε < 1) (ht : 0 < t) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (Function.uncurry (m.farField ε b t)) := by
  have hu := sub_pos.mpr (mul_lt_of_lt_one_left ht hl)
  exact (((((P_smooth R q d t).comp contDiff_fst).mul
    ((pulse_smooth _ _).comp (contDiff_snd.sub (contDiff_fst.smul contDiff_const)))).mul
    ((m.far_reg ε hb).comp (contDiff_const.prodMk contDiff_id)))).mul
    ((m.a.regular m.flow hu).comp contDiff_snd)

lemma rem_zero (ε : ℝ) (b : ℝ × V → ℝ) (t s : ℝ) (x : V) (hx : x ∉ tsupport m.χ) :
    m.farField ε b t s x = 0 := by
  simp [farField,farAmp,image_eq_zero_of_notMem_tsupport hx]

lemma rem_eq (ε : ℝ) (b : ℝ × V → ℝ) (t s : ℝ) (x : V) :
    W R q x * m.farField ε b t s x = m.base t (ε*t) s x * m.farAmp ε b (t,s,x) := by
  unfold farField base
  ring

set_option maxHeartbeats 550000 in
lemma rem_part (ε t s : ℝ) (x : V) (hb : ContDiff ℝ ∞ b) (ht : 0 < t) :
    t * (W R q x * part (m.farField ε b t) s x) =
      m.base t (ε*t) s x * m.farSlope ε b (t,s,x) := by
  have hd := (((P_slope R q d t s).fun_mul (Y_base R q d (ε*t) s x)).fun_mul
    (m.far_deriv ε hb t s x)).mul_const (m.a.U G (t-ε*t) x)
  rw [part,show (fun r => m.farField ε b t r x) =
    (fun r => P R q d t r * Y R q d (ε*t) r x * m.farAmp ε b (t,r,x) *
      m.a.U G (t-ε*t) x) from rfl,hd.deriv]
  unfold base farSlope
  simp only [mul_inv_rev,div_eq_mul_inv]
  field_simp
  ring

open Metric
lemma farBound (ε : ℝ) (hb : ContDiff ℝ ∞ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atStart (0:ℝ), ∀ x ∈ tsupport m.χ,
      |m.farAmp ε b (p.1,p.2,x)| ≤ C ∧ |m.farSlope ε b (p.1,p.2,x)| ≤ C := by
  have hc := (m.far_reg ε hb).continuous
  have hd : Continuous (m.farSlope ε b) := by
    have h := (smoothD (m.far_reg ε hb) (0,1,(0:V))).continuous
    unfold farSlope
    fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℝ) 1).prod
    ((isCompact_closedBall (0:ℝ) 1).prod m.cut.compact.isCompact)).exists_bound_of_continuousOn
    (hc.prodMk hd).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [atStart_zero.eventually (prod_mem_nhds (closedBall_mem_nhds _ zero_lt_one)
    (closedBall_mem_nhds _ zero_lt_one))] with p hp x hx
  have hh := hC (p.1,p.2,x) ⟨hp.1,hp.2,hx⟩
  rw [Prod.norm_def] at hh
  exact max_le_iff.mp (hh.trans ((le_abs_self _).trans (by simp)))
end LocalData
end
end PolarHeat.Stratum
