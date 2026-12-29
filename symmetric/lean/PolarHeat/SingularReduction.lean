/-
A local off-cut criterion, with two distinct orders of expansion.
-/
import PolarHeat.CenterEstimate

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


structure Control (P : Patch V X) : Prop where
  bounds : P.Bounds
  regular : ∀ᶠ ε in 𝓝[>] (0:ℝ), P.Regular ε
  fields : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    Stein P.E P.coords (P.slice t (ε*t)) (ε*t) P.dim
  dynamics : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    Flow (P.I t) (P.J t) (ε*t) C

def Observable (P : Patch V X) (L : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), g t = 0 → ⟪P.d,P.grad t P.base⟫ = L*P.Y t P.base

lemma Control.rates (h : P.Control) : ∃ D : ℝ, 0 ≤ D ∧ ∀ C ≥ D,
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), Flow (P.I t) (P.J t) (ε*t) C := by
  obtain ⟨D,hD,hd⟩ := h.dynamics
  refine ⟨D,hD,fun C hC => ?_⟩
  filter_upwards [hd,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε hε he
  filter_upwards [hε,self_mem_nhdsWithin] with t hft ht
  refine enlarge hft hC ?_
  intro u hu
  have hr := sub_pos.mpr (hu.2.trans (mul_lt_of_lt_one_left ht he))
  rw [I,if_neg hu.1.ne']
  exact P.E.pos fun x => mul_nonneg (P.positive_gaussian hu.1 x).le (P.cutoff _ hr x)

lemma Control.extract [CompactSpace X] {g a τ : ℝ → ℝ} {c : ℝ}
    (h : P.Control) (hg : P.Observable L g)
    (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 c)) (hn : c ≠ 0)
    (ht : ∀ᶠ t in 𝓝[>] (0:ℝ), τ t ∈ Set.Icc t 1)
    (hj : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ b : ℝ, |b| ≤ A ∧
      ∀ᶠ z in P.center ε, |P.signal ε z-(L+τ z.1*a ε)-b*⟪P.y z.2,P.d⟫| ≤
        A*(ε*τ z.1 + ‖P.offset ε z.2‖^2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≠ 0 := by
  obtain ⟨D,hD,hf⟩ := h.rates
  obtain ⟨U,hU⟩ := compact_bound (f := P.correction) (by unfold correction;fun_prop)
  let M := max (max U A) 0
  let C := max D (max (2*(P.dim+3)) (M+2))
  have hc : D ≤ C := le_max_left ..
  have hm : A ≤ M := le_max_of_le_left (le_max_right ..)
  have h₀ : 0 ≤ M := le_max_right ..
  have h₁ : M+2 ≤ C := le_max_of_le_right (le_max_right ..)
  have h₂ : 2*(P.dim+3) ≤ C := le_max_of_le_right (le_max_left ..)
  refine extract_limit (L := L) ha (ht.mono fun _ hx => hx.1) (hD.trans hc) ?_ hn
  filter_upwards [h.regular,h.fields,hf C hc,hj,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε hr hs hf' hj' he he'
  obtain ⟨b,hb,hb'⟩ := hj'
  refine ⟨b,hb.trans (by linarith),?_⟩
  have h₃ (x) : |P.correction x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hU x).trans (le_max_of_le_left (le_max_left ..))
  have hu := assembled (a := a ε) (b := b) (L := L) h.bounds hr hs he he'
    (hD.trans hc) h₂ h₁ h₀ h₃ hf' ht (by
      filter_upwards [hb',(P.shrink_time ε).eventually ht,
        (P.shrink_time ε).eventually self_mem_nhdsWithin] with z hz htz ht'
      exact hz.trans (mul_le_mul_of_nonneg_right hm
        (add_nonneg (mul_nonneg (le_of_lt he) (le_trans (le_of_lt ht') htz.1)) (sq_nonneg _))))
  filter_upwards [hu,hg] with t ht' ht'' e
  exact ⟨_,ht',by simp only [collect,zero_J,zero_I,ht'' e]⟩

end Patch
end
end PolarHeat.Face
