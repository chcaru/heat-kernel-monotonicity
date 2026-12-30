/-
Track one loss of time order for differentiation of the heat residual.
-/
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

omit [FiniteDimensional ℝ E] in
theorem ErrorForm.step (h : ErrorForm U χ n j F) (hu : IsOpen U)
    (hz : ∀ y ∈ U, ContDiffAt ℝ ∞ Z y) :
    ErrorForm U χ n (j+1) (fun t x => fderiv ℝ (F t) x (Z x)) := by
  obtain ⟨ho,A,B,ha,hb,h₀,he⟩ := h
  refine ⟨?_,amplitudeStep Z A,amplitudeStep Z B,fun s y hy =>
    amplitude_smooth (hz y hy) (ha s y hy),fun s y hy =>
    amplitude_smooth (hz y hy) (hb s y hy),amplitude_zero h₀,?_⟩
  · intro s y hy
    have hh : F s =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
        using ho s z hz
    dsimp only
    rw [hh.fderiv_eq]
    simp
  intro s hs y hy
  have hh : F s =ᶠ[𝓝 y] fun z =>
      (s^j)⁻¹ * leader s z * (A s z + s^n * B s z) := by
    filter_upwards [hu.mem_nhds hy] with z h
    rw [he s hs z h,div_eq_inv_mul]
  have a := (amplitude_slice (ha s y hy)).differentiableAt (by simp)
  have b := (amplitude_slice (hb s y hy)).differentiableAt (by simp)
  have l := (amplitude_slice (leader_smooth hs y)).differentiableAt (by simp)
  dsimp only
  rw [hh.fderiv_eq,fderiv_fun_mul (l.const_mul _) (a.fun_add (b.const_mul _)),
    fderiv_fun_add a (b.const_mul _),fderiv_const_mul b,fderiv_const_mul l]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    amplitudeStep,leader_slope,pow_succ]
  field_simp
  ring
end
end PolarHeat.Geometry
