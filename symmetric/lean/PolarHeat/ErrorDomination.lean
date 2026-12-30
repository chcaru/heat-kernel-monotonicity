/-
Uniform Gaussian control of every differentiated forcing term.
-/
import PolarHeat.AmplitudeBounds

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

variable {χ : E → ℝ} {n : ℕ}

variable {U : Set E} {A B F : ℝ → E → ℝ} {j : ℕ} {Z : E → E}

open Riemann

omit [FiniteDimensional ℝ E] in
lemma amplitude_far (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (ha : ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry A) (t,y))
    (hb : ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry B) (t,y))
    (j n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ tsupport χ, r ≤ ‖y‖ →
      2 * |leader t y / t^j * (A t y + t^n * B t y)| ≤ exp (-(r^2/2)/(4*t)) := by
  obtain ⟨C,hC,h₁⟩ := amplitude_bound c hs ha
  obtain ⟨D,hD,h₂⟩ := amplitude_bound c hs hb
  filter_upwards [gaussian_gain (half_lt_self (sq_pos_of_pos hr))
    (2 * (C+D)) (-halfDim E - j),Ioo_mem_nhdsGT one_pos] with t h ht y hy hi
  have hp := ht.1
  have hv : |A t y + t^n * B t y| ≤ C+D := by
    refine (abs_add_le _ _).trans (add_le_add (h₁ t ht y hy) ?_)
    rw [abs_mul,abs_of_pos (pow_pos hp n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.le ht.2.le)).trans (h₂ t ht y hy)
  have he : exp (-(‖y‖^2)/(4*t)) ≤ exp (-(r^2)/(4*t)) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ hr.le hi 2)) (by positivity))
  rw [abs_mul,abs_of_pos (div_pos (leader_pos hp _) (pow_pos hp _)),leader_eq]
  rw [rpow_sub hp,rpow_natCast] at h
  calc
    _ ≤ 2 * (t^(-halfDim E) * exp (-(r^2)/(4*t)) / t^j * (C+D)) := by gcongr
    _ = 2*(C+D) * (t^(-halfDim E) / t^j) * exp (-(r^2)/(4*t)) := by ring
    _ ≤ _ := h

theorem ErrorForm.dominates (hf : ErrorForm U χ n j F)
    (h : Normalized g) (c : Truncation χ) (hs : tsupport χ ⊆ U)
    {b : ℕ} (hn : j + b < n) (l : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
      2 * |F t y| ≤ t^b * cutoff g χ l t y + exp (-R/(4*t)) := by
  obtain ⟨ho,A,B,ha,hb,h₀,he⟩ := hf
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (h₀.and c.near)
  obtain ⟨_,_,hc⟩ := c.size h l
  refine ⟨r^2/2,by positivity,?_⟩
  filter_upwards [amplitude_main h c hs hb hn l,amplitude_far c hs ha hb j n hr,
    hc,self_mem_nhdsWithin] with t hi hv hcut ht y
  change 0 < t at ht
  have hp := mul_nonneg (pow_nonneg ht.le b) (hcut y).1
  by_cases hy : y ∈ tsupport χ
  · rw [he t ht y (hs hy)]
    by_cases hz : y ∈ ball (0:E) r
    · obtain ⟨hz',hy'⟩ := hu hz
      refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
      rw [hz',zero_add,abs_mul,abs_of_pos (div_pos (leader_pos ht _) (pow_pos ht _)),
        abs_mul,abs_of_pos (pow_pos ht _),cutoff,show χ y = 1 from hy',one_mul,kernelSum]
      have hh := mul_le_mul_of_nonneg_left (hi y hy) (leader_pos ht y).le
      field_simp
      linarith only [hh]
    exact le_add_of_nonneg_of_le hp (hv y hy (by simpa [mem_ball] using hz))
  rw [ho t y hy,abs_zero,mul_zero]
  exact add_nonneg hp (exp_pos _).le
end
end PolarHeat.Geometry
