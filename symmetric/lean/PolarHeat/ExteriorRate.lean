/-
Uniform Gaussian decay outside a fixed neighborhood of the contracted center.
-/
import PolarHeat.ContractedPulse
import PolarHeat.FaceAnnulus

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

set_option maxHeartbeats 600000 in
lemma exterior_rate (he : 0 < ε) (hl : ε < 1) (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s x, x ∈ tsupport m.χ → r ≤ ‖x-center q d ε s‖ →
      m.base t (ε*t) s x ≤ t^3 := by
  have hb := sub_pos.mpr hl
  have hd : 0 < ε * (1-ε) := by positivity
  let η := r^2/(2*ε)
  let Z := r^2/(2*(ε*(1-ε)))
  have hη : 0 < η := by unfold η; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hv : Tendsto (fun t => (1-ε)*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (show Continuous (fun t : ℝ => (1-ε)*t) by fun_prop |>.tendsto 0)
        (s := Set.Ioi 0)),eventually_mem_nhdsWithin.mono fun _ ht => mul_pos hb ht⟩
  obtain ⟨C,hC⟩ := m.cut.compact.isCompact.exists_bound_of_continuousOn
    (((weight_lip R q (incident R q)).continuous.mul m.a.reg.continuous).continuousOn)
  let c := prefactor R q ε * (1-ε)^exponent R
  have hc : 0 < c := by unfold c prefactor; positivity
  filter_upwards [self_mem_nhdsWithin,hv.eventually (m.flow.gaussian η hη),
    rpow_gain hZ (|C| *c) (-depth R q + exponent R) 3] with t ht hg hk s x hx hz
  change 0 < t at ht
  have ht' := mul_pos hb ht
  by_cases hw : W R q x = 0
  · simp only [base,hw,mul_zero,zero_mul]
    positivity
  have hu : W R q x * m.a.h x ≤ |C| := (le_abs_self _).trans
    ((hC x hx).trans (le_abs_self _))
  have hh : G ((1-ε)*t) (q+x) ≤ pulse (exponent R) ((1-ε)*t) (q+x) *
      (((1-ε)*t)^exponent R * exp (η/(4*((1-ε)*t)))) := by
    refine ((le_abs_self _).trans (hg _ (m.cell _ hx hw))).trans_eq ?_
    rw [pulse_eq,mul_mul_mul_comm,← rpow_add ht',neg_add_cancel,rpow_zero,
      one_mul,← exp_add]
    congr 1
    ring
  have hi : -(‖x-center q d ε s‖^2)/(4*(ε*(1-ε)*t)) + η/(4*((1-ε)*t)) ≤ -Z/(4*t) := by
    unfold η Z
    field_simp
    nlinarith [pow_le_pow_left₀ hr.le hz 2]
  have hp := P_pos R q d ht s
  have hy := Y_pos R q d (mul_pos he ht) s x
  have hf := m.flow.polar.positive _ ht' (q+x)
  have hz' := pulse_pos (exponent R) ht' (q+x)
  unfold base Gauge.U
  rw [show t - ε*t = (1-ε)*t by ring]
  calc
    _ = W R q x * m.a.h x * G ((1-ε)*t) (q+x) *
        (P R q d t s * Y R q d (ε*t) s x) := by ring
    _ ≤ |C| * (pulse (exponent R) ((1-ε)*t) (q+x) *
        (((1-ε)*t)^exponent R * exp (η/(4*((1-ε)*t))))) *
        (P R q d t s * Y R q d (ε*t) s x) := by gcongr
    _ = |C| *c*t^(-depth R q + exponent R) *
        exp (-(‖x-center q d ε s‖^2)/(4*(ε*(1-ε)*t)) + η/(4*((1-ε)*t))) := by
      rw [exp_add,rpow_add ht,mul_rpow hb.le ht.le]
      unfold c
      linear_combination |C| * ((1-ε)^exponent R*t^exponent R * exp (η/(4*((1-ε)*t)))) *
        pulse_pair m.flow m.line he hl ht s x
    _ ≤ _ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hi) (by positivity)).trans hk
end LocalData
end
end PolarHeat.Stratum
