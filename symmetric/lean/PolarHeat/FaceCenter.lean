/-
Joint limits in time and space near the off-cut point (1−ε)q. There is no uniformity in ε in these limits.
-/
import PolarHeat.FaceOuter

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


variable (P)

def center (ε : ℝ) : Filter (ℝ × X) :=
  (𝓝[>] (0:ℝ)) ×ˢ comap (P.offset ε) (𝓝 0)

def logGrad (ε : ℝ) (z : ℝ × X) : V :=
  (P.Y (z.1-ε*z.1) z.2)⁻¹ • P.errorGrad (z.1-ε*z.1) z.2

def signal (ε : ℝ) (z : ℝ × X) :=
  (1-ε)*⟪P.d,P.logGrad ε z⟫ + P.correction z.2

def Regular (ε : ℝ) : Prop :=
  (∀ᶠ z in P.center ε, 0 < P.Y (z.1-ε*z.1) z.2) ∧
    ∃ w : V, Tendsto (P.logGrad ε) (P.center ε) (𝓝 w)

lemma shrink_offset (ε) :
    Tendsto (fun z : ℝ × X => P.offset ε z.2) (P.center ε) (𝓝 0) :=
  tendsto_comap.comp tendsto_snd

lemma shrink_y (ε) :
    Tendsto (fun z : ℝ × X => P.y z.2) (P.center ε) (𝓝 (-(ε • P.q))) := by
  simpa [offset] using! (P.shrink_offset ε).sub_const (ε • P.q)

lemma shrink_time (ε) : Tendsto Prod.fst (P.center ε) (𝓝[>] 0) := tendsto_fst

lemma joint {f : ℝ → X → Prop} {ε : ℝ} (h : ∀ᶠ z in P.center ε, f z.1 z.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ‖P.offset ε x‖ < δ → f t x := by
  obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp h
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp hq)
  refine ⟨δ,hδ,hp.mono fun t ht x hx => hh ht ?_⟩
  exact hd (show P.offset ε x ∈ Metric.ball (0:V) δ by simpa using hx) x rfl

variable {P}

lemma Regular.radial (h : P.Regular ε) :
    ∀ᶠ z in P.center ε, ⟪P.offset ε z.2,P.errorGrad (z.1-ε*z.1) z.2⟫ ≤
      P.Y (z.1-ε*z.1) z.2 := by
  obtain ⟨hp,w,hw⟩ := h
  have hd : Tendsto (fun z : ℝ × X => ⟪P.offset ε z.2,P.logGrad ε z⟫)
      (P.center ε) (𝓝 0) := by simpa using! (P.shrink_offset ε).inner hw (𝕜 := ℝ)
  filter_upwards [hp,hd.eventually (gt_mem_nhds zero_lt_one)] with z hz ht
  rw [logGrad,real_inner_smul_right,inv_mul_lt_iff₀ hz,mul_one] at ht
  exact ht.le

lemma Regular.inner_bound (h : P.Regular ε) {τ : ℝ → ℝ}
    (he : ∀ᶠ z in P.center ε, |P.signal ε z - (L+τ z.1*a) - b*⟪P.y z.2,P.d⟫| ≤
      A*(ε*τ z.1 + ‖P.offset ε z.2‖^2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ‖P.offset ε x‖ < δ →
      P.Inner t ε (τ t) a b L A x := by
  apply P.joint (f := fun t x => P.Inner t ε (τ t) a b L A x)
  filter_upwards [h.1,h.radial,he] with z hz hr ht
  refine ⟨hr,?_⟩
  have hd : P.defect z.1 ε (τ z.1) a b L z.2 =
      (P.signal ε z - (L+τ z.1*a) - b*⟪P.y z.2,P.d⟫) * P.Y (z.1-ε*z.1) z.2 := by
    rw [signal,logGrad,real_inner_smul_right,defect]
    linear_combination -(1-ε)*⟪P.d,P.errorGrad (z.1-ε*z.1) z.2⟫ * (inv_mul_cancel₀ hz.ne')
  rw [hd,abs_mul,abs_of_pos hz,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht hz.le

end Patch
end
end PolarHeat.Face
