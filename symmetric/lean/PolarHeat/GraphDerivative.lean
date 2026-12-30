/-
Transfer Fréchet derivatives via convergent difference quotients and the uniform remainder bound.
-/
import PolarHeat.GraphOperators

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : F → G → Prop} {C : ℝ} {f : E → F} {g : E → G} {x : E} {s : Set E}
    {u v : F} {y z : G}

namespace BoundedGraph
variable (h : BoundedGraph R C)
include h

theorem derivative [CompleteSpace G] (hr : ∀ᶠ p in 𝓝 x, R (f p) (g p)) {A : E →L[ℝ] F}
    (hd : HasFDerivAt f A x) : HasFDerivAt g (fderiv ℝ g x) x ∧ lift E R A (fderiv ℝ g x) := by
  have hv (v : E) : ∃ y, R (A v) y := by
    let l := fun t : ℝ => x + t • v
    have hl : HasDerivAt l v 0 := by
      simpa only [one_smul,l] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hz : l 0 = x := by simp [l]
    have hf : HasFDerivAt f A (l 0) := hz.symm ▸ hd
    have ht := (hf.comp_hasDerivAt 0 hl).tendsto_slope_zero_right
    simp only [Function.comp_apply,zero_add,hz] at ht
    have hc := hl.continuousAt.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    rw [hz] at hc
    exact h.passes (b := fun t : ℝ => t⁻¹ • (g (l t) - g x))
      ((hc.eventually hr).mono fun r hu => h.scale (h.sub hu hr.self_of_nhds) r⁻¹) ht
  obtain ⟨B,hB⟩ := h.assemble hv
  have hb : HasFDerivAt g B x := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hd ⊢
    intro ε he
    filter_upwards [hr,hd (div_pos he h.pos)] with p hp ht
    have hu := h.bound (h.sub (h.sub hp hr.self_of_nhds) (hB (p-x)))
    refine hu.trans ((mul_le_mul_of_nonneg_left ht h.pos.le).trans ?_)
    rw [← mul_assoc,mul_div_cancel₀ _ h.pos.ne']
  rw [hb.fderiv]
  exact ⟨hb,hB⟩
end BoundedGraph
end
end PolarHeat.Geometry
