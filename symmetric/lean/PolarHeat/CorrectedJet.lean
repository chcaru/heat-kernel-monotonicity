/-
At a cancellation, separate the order-t off-cut derivative from the odd linear term in space.
-/
import PolarHeat.LeadingJet

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


/-- First correction in the regular region. F is the spatial
logarithmic derivative of the leading heat amplitude after conjugation. -/
def Second (P : Patch V X) (F : V → ℝ) (a : ℝ → ℝ) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto
    (fun z : ℝ × X => ((1-ε)*⟪P.d,P.logGrad ε z⟫ - (1-ε)*F (P.q+P.y z.2))/z.1)
    (P.center ε) (𝓝 (a ε))

/-- A uniform spatial bound near the limiting center only. -/
def LinearPart (P : Patch V X) (F : V → ℝ) (L : ℝ) :=
  ∃ A ≥ (1:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ b : ℝ, |b| ≤ A ∧
    ∀ᶠ z in P.center ε,
      |(1-ε)*F (P.q+P.y z.2) + P.correction z.2 - L - b*⟪P.y z.2,P.d⟫| ≤
        A*‖P.offset ε z.2‖^2

theorem Control.second [CompactSpace X] {F : V → ℝ} {a g : ℝ → ℝ} {c : ℝ}
    (h : P.Control) (hg : P.Observable L g)
    (hx : P.Second F a) (hl : P.LinearPart F L)
    (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 c)) (hn : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≠ 0 := by
  obtain ⟨A,hA,hb⟩ := hl
  refine h.extract (A := A) (τ := id) hg ha hn ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht
    exact ⟨le_rfl,ht.le⟩
  filter_upwards [hx,hb,self_mem_nhdsWithin] with ε he hb' hp
  obtain ⟨b,hb₀,hr⟩ := hb'
  refine ⟨b,hb₀,?_⟩
  have he' : 0 < ε := hp
  filter_upwards [hr,he.eventually (Metric.ball_mem_nhds _ he'),
    (P.shrink_time ε).eventually self_mem_nhdsWithin] with z hz ht ht'
  have ht₀ : 0 < z.1 := ht'
  rw [Real.dist_eq,div_sub' ht₀.ne',abs_div,abs_of_pos ht₀,div_lt_iff₀ ht₀] at ht
  have ht₁ := ht.le.trans (le_mul_of_one_le_left (mul_pos he' ht₀).le hA)
  rw [signal,id_eq,show (1-ε)*⟪P.d,P.logGrad ε z⟫ + P.correction z.2 -
      (L + z.1*a ε) - b*⟪P.y z.2,P.d⟫ =
      ((1-ε)*⟪P.d,P.logGrad ε z⟫-(1-ε)*F (P.q+P.y z.2)-z.1*a ε) +
      ((1-ε)*F (P.q+P.y z.2)+P.correction z.2-L-b*⟪P.y z.2,P.d⟫) by ring,
    mul_add A]
  exact (abs_add_le ..).trans (add_le_add ht₁ hz)

end Patch
end
end PolarHeat.Face
