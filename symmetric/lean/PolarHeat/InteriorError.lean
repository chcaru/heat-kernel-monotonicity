/-
Pure high-order errors on any open set where the truncation is constant one, stable under differentiation.
-/
import PolarHeat.AmplitudeBounds
import PolarHeat.AmplitudeStep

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

/-- The pure high-order error on the open set where the cutoff is one. -/
def InteriorError (U : Set E) (χ : E → ℝ) (n j : ℕ) (F : ℝ → E → ℝ) : Prop :=
  ∃ B : ℝ → E → ℝ, (∀ s, ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry B) (s,y)) ∧
    ∀ s : ℝ, 0 < s → ∀ y ∈ U, (χ =ᶠ[𝓝 y] fun _ => 1) →
      F s y = leader s y / s^j * (s^n * B s y)

lemma defect_interior (h : Normalized g) (c : Truncation χ) (n : ℕ) (U : Set E) :
    InteriorError U χ (n+1) 1 (defectTerm g χ n) := by
  refine ⟨fun _ y => -(χ y * delta g (coeff g n) y),
    fun _ _ _ => ((c.smooth.mul (h.laplace_smooth (h.coeff_smooth n))).neg.comp
      contDiff_snd).contDiffAt,?_⟩
  intro s hs y _ hy
  rw [defectTerm,pow_one,pow_succ,fringe_vanish hy]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem InteriorError.step (h : InteriorError U χ n j F) (hu : IsOpen U)
    (hz : ∀ y ∈ U, ContDiffAt ℝ ∞ Z y) :
    InteriorError U χ n (j+1) (fun t x => fderiv ℝ (F t) x (Z x)) := by
  obtain ⟨B,hb,he⟩ := h
  refine ⟨amplitudeStep Z B,fun s y hy => amplitude_smooth (hz y hy) (hb s y hy),?_⟩
  intro s hs y hy hχ
  have hh : F s =ᶠ[𝓝 y] fun z => (s^j)⁻¹ * leader s z * (s^n * B s z) := by
    filter_upwards [hu.mem_nhds hy,hχ.eventuallyEq_nhds] with z h h'
    rw [he s hs z h h',div_eq_inv_mul]
  have b := (amplitude_slice (hb s y hy)).differentiableAt (by simp)
  have l := (amplitude_slice (leader_smooth hs y)).differentiableAt (by simp)
  dsimp only
  rw [hh.fderiv_eq,fderiv_fun_mul (l.const_mul _) (b.const_mul _),
    fderiv_const_mul b,fderiv_const_mul l]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    amplitudeStep,leader_slope,pow_succ]
  field_simp
  ring

theorem InteriorError.dominates (hf : InteriorError U χ n j F)
    (h : Normalized g) (c : Truncation χ) (hs : tsupport χ ⊆ U)
    {b : ℕ} (hn : j + b < n) (l : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ tsupport χ, (χ =ᶠ[𝓝 y] fun _ => 1) →
      2 * |F t y| ≤ t^b * cutoff g χ l t y := by
  obtain ⟨B,hb,he⟩ := hf
  filter_upwards [amplitude_main h c hs hb hn l,self_mem_nhdsWithin] with t hi ht y hy hz
  change 0 < t at ht
  rw [he t ht y (hs hy) hz,abs_mul,abs_of_pos (div_pos (leader_pos ht _) (pow_pos ht _)),
    abs_mul,abs_of_pos (pow_pos ht _),cutoff,show χ y = 1 from hz.self_of_nhds,one_mul,kernelSum]
  have hh := mul_le_mul_of_nonneg_left (hi y hy) (leader_pos ht y).le
  field_simp
  linarith only [hh]
end
end PolarHeat.Geometry
