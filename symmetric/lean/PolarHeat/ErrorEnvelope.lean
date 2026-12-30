/-
Uniform almost-sharp Gaussian majorants for forcing terms.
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
lemma ErrorForm.envelope (hf : ErrorForm U χ n j F) (c : Truncation χ)
    (hs : tsupport χ ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ tsupport χ,
      2 * |F t y| ≤ exp ((ε - ‖y‖^2)/(4*t)) := by
  obtain ⟨_,A,B,ha,hb,_,he⟩ := hf
  obtain ⟨C,hC,h₁⟩ := amplitude_bound c hs ha
  obtain ⟨D,hD,h₂⟩ := amplitude_bound c hs hb
  filter_upwards [gaussian_loss hε
    (2 * (C+D)) (-halfDim E - j),Ioo_mem_nhdsGT one_pos] with t h ht y hy
  have hp := ht.1
  have hv : |A t y + t^n * B t y| ≤ C+D := by
    refine (abs_add_le _ _).trans (add_le_add (h₁ t ht y hy) ?_)
    rw [abs_mul,abs_of_pos (pow_pos hp n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.le ht.2.le)).trans (h₂ t ht y hy)
  rw [he t hp y (hs hy),abs_mul,abs_of_pos (div_pos (leader_pos hp _) (pow_pos hp _)),leader_eq]
  rw [rpow_sub hp,rpow_natCast] at h
  calc
    _ ≤ 2 * (t^(-halfDim E) * exp (-(‖y‖^2)/(4*t)) / t^j * (C+D)) := by gcongr
    _ = 2*(C+D) * (t^(-halfDim E) / t^j) * exp (-(‖y‖^2)/(4*t)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by
      rw [← exp_add,← add_div,sub_eq_add_neg])
end
end PolarHeat.Geometry
