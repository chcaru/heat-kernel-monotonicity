/-
Integrate the second-order remainder with joint control of its tangential derivative.
-/
import PolarHeat.LocalTailBounds
import PolarHeat.MomentExpansion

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

variable {A B T : ℝ → ℝ × V → ℝ} {H' F' : ℝ × V → ℝ} {χ : ℝ × V → ℝ} {δ : ℝ}

def localized (R : ι → Factor V) (q : V) (δ : ℝ) (χ : ℝ × V → ℝ)
    (A : ℝ → ℝ × V → ℝ) (t : ℝ) :=
  convolve R q (fun z => χ z * A t z) δ t

theorem convolve_tail (R : ι → Factor V) (q : V) (δ : ℝ) (h : Tail T)
    (hk : ContDiff ℝ ∞ χ) (hb : HasCompactSupport χ)
    {C : ℝ} (hc : 0 < C) (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport χ,
      |T t z| ≤ C ∧ |D clock (T t) z| ≤ C) :
    Expansion (fun t s => t^2 * localized R q δ χ T t s) (fun _ => 0) (fun _ => 0) := by
  obtain ⟨M,hM,hm⟩ := tail_cut_bound h hc hk hb he
  refine ⟨contDiffAt_const,contDiffAt_const,(|μ0 R q|+1)*M,by positivity,?_⟩
  filter_upwards [atStart_pos,tendsto_fst.eventually hm] with p ht hp
  let F := fun z => χ z * T p.1 z
  have hf : ContDiff ℝ 1 F := (hk.of_le (by decide)).mul (h.reg _ ht)
  have hf' : HasCompactSupport F := hb.mul_right
  have h₁ := average_size R q (F := F) (fun z => (hp z).1) (√(δ*p.1)) p.2
  have h₂ := average_size R q (F := D clock F) (fun z => (hp z).2) (√(δ*p.1)) p.2
  have he : μ0 R q * M ≤ (|μ0 R q|+1)*M :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simp)) hM.le
  unfold localized convolve
  change ContDiffAt ℝ 1 (fun s => p.1^2 * average R q F (√(δ*p.1)) s) p.2 ∧ _
  refine ⟨contDiffAt_const.mul (average_differentiable R q hf hf' _).contDiffAt,?_⟩
  have hd := ((average_C1 R q hf hf' (√(δ*p.1)) p.2).const_mul (p.1^2)).deriv
  dsimp only [F] at hd
  rw [hd,deriv_const,mul_zero,sub_zero,sub_zero,sub_zero,sub_zero,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg _),mul_comm _ (p.1^2)]
  exact ⟨mul_le_mul_of_nonneg_left (h₁.trans he) (sq_nonneg _),
    mul_le_mul_of_nonneg_left (h₂.trans he) (sq_nonneg _)⟩

lemma localized_eq (R : ι → Factor V) (q : V) (δ : ℝ)
    (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H)
    (hk : ContDiff ℝ ∞ χ) (hb : HasCompactSupport χ) (ht : ContDiff ℝ 1 (T t))
    (he : ∀ z ∈ tsupport χ, A t z = F z + t*H z + t^2*T t z) (s : ℝ) :
    localized R q δ χ A t s =
      convolve R q (fun z => χ z * F z) δ t s +
      t * convolve R q (fun z => χ z * H z) δ t s + t^2 * localized R q δ χ T t s := by
  have h₁ := average_int R q (hk.mul hf).continuous hb.mul_right (√(δ*t)) s
  have h₂ := average_int R q (hk.mul hh).continuous hb.mul_right (√(δ*t)) s
  have h₃ := average_int R q (hk.continuous.mul ht.continuous) hb.mul_right (√(δ*t)) s
  unfold localized convolve average
  erw [← integral_const_mul,← integral_const_mul,← integral_add h₁ (h₂.const_mul t),
    ← integral_add (h₁.add (h₂.const_mul t)) (h₃.const_mul (t^2))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [Pi.add_apply,Pi.mul_apply]
  by_cases hz : (s,√(δ*t) • z) ∈ tsupport χ
  · rw [he _ hz]
    ring
  simp [image_eq_zero_of_notMem_tsupport hz]
end
end PolarHeat.Stratum
