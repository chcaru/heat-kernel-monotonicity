/-
Gaussian gain of three powers for the normalized localized flow away from the moving center.
-/
import PolarHeat.FaceNormalization
import PolarHeat.AnnularError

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

def base (t u s : ℝ) (x : V) :=
  P R q d t s * W R q x * Y R q d u s x * m.a.U G (t-u) x

lemma base_nonneg (hu : 0 < u) (ht : u < t) (s : ℝ) (x : V) :
    0 ≤ m.base t u s x :=
  mul_nonneg (mul_nonneg (mul_nonneg (P_pos _ _ _ (hu.trans ht) _).le (weight_nonneg ..))
    (Y_pos _ _ _ hu _ _).le) (m.a.positive m.flow (sub_pos.mpr ht) _).le

lemma start_bound :
    ∀ᶠ p in atStart (0:ℝ), ∀ u, 0 < u → u ≤ p.1/2 → ∀ x ∈ tsupport m.χ,
      P R q d p.1 p.2 * W R q x * m.a.U G (p.1-u) x ≤
        exp ((‖q‖^2 + 4)/(4*p.1)) := by
  obtain ⟨C,hC⟩ := m.cut.compact.isCompact.exists_bound_of_continuousOn
    (((weight_lip R q (incident R q)).continuous.mul m.a.reg.continuous).continuousOn)
  filter_upwards [atStart_pos,tendsto_snd.eventually (moving_base d q),
    tendsto_fst.eventually (gaussian_loss one_pos C (order R q)),
    tendsto_fst.eventually (Face.Patch.small_interval (m.flow.gaussian 1 one_pos))]
      with p ht hs hl hg u hu hk x hx
  have hp : 0 < p.1-u := by linarith
  by_cases hw : W R q x = 0
  · rw [hw,mul_zero,zero_mul]
    exact (exp_pos _).le
  have h₀ := hg (p.1-u) hp (by linarith) _ (m.cell x hx hw)
  have h₁ : G (p.1-u) (q+x) ≤ exp (2/(4*p.1)) := by
    refine ((le_abs_self _).trans h₀).trans (exp_le_exp.mpr ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg ‖q+x‖) ht.le]
  have hc : W R q x * m.a.h x ≤ C := by
    exact (le_abs_self _).trans (hC x hx)
  have h₂ : W R q x * m.a.h x * p.1^(order R q) ≤ exp (1/(4*p.1)) :=
    (mul_le_mul_of_nonneg_right hc (rpow_nonneg ht.le _)).trans hl
  rw [P_eq,Gauge.U]
  calc
    _ = (W R q x * m.a.h x * p.1^(order R q)) * G (p.1-u) (q+x) *
        exp (‖q+p.2 • d‖^2/(4*p.1)) := by ring
    _ ≤ exp (1/(4*p.1)) * exp (2/(4*p.1)) * exp ((‖q‖^2+1)/(4*p.1)) := by
      have ha := m.flow.polar.positive _ hp (q+x)
      gcongr
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

lemma away_gain {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ p in atStart (0:ℝ),
      ∀ u, 0 < u → u ≤ ε * p.1 → ∀ x ∈ tsupport m.χ, r ≤ ‖x-p.2 • d‖ →
        m.base p.1 u p.2 x ≤ u^3 := by
  let M := ‖q‖^2+4
  have hm : 0 < M := by unfold M; positivity
  have he : Tendsto (fun ε : ℝ => ε * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (show Continuous (fun ε : ℝ => ε * M) by fun_prop |>.tendsto 0) (s := Set.Ioi 0))
  filter_upwards [he.eventually (ge_mem_nhds (by positivity : 0 < r^2/2)),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with ε he hε
  filter_upwards [m.start_bound,atStart_pos,tendsto_fst.eventually
    (Face.Patch.small_interval (rpow_gain (by positivity : 0 < r^2/2) 1 (-beta R q) 3))]
    with p hp ht hg u hu hk x hx hd
  have hu' : u ≤ p.1/2 := by nlinarith
  have hh : M/(4*p.1) + -(‖x-p.2 • d‖^2)/(4*u) ≤ -(r^2/2)/(4*u) := by
    rw [← le_sub_iff_add_le,← sub_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have ha := mul_le_mul_of_nonneg_right hk hm.le
    have hb := mul_le_mul_of_nonneg_right he ht.le
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hd 2) ht.le
    linarith
  unfold base
  rw [mul_right_comm,Y,pulse_eq]
  refine (mul_le_mul_of_nonneg_right (hp u hu hu' x hx) (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add]
  have hb := hg u hu (by linarith)
  rw [one_mul] at hb
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) (by positivity)).trans hb
end LocalData
end
end PolarHeat.Stratum
