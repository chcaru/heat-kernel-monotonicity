/-
The full scalar bounds follow from the weak equation and an annular residual.
-/
import PolarHeat.FlowVariation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}

variable [FiniteDimensional ℝ V] {P : Patch V X} {A φ U F : C(X,ℝ)}
    {R : ℝ → C(X,ℝ)} {t r : ℝ}

namespace Patch


omit [FiniteDimensional ℝ V] in
lemma observable_bound {C D : ℝ} (hc : 1 ≤ C) (hu : 0 < u) (ht : u < t)
    (hA : ∀ x, |A x| ≤ C) (hF : ∀ x, |F x| ≤ D*(1+1/u))
    (hh : ∀ x, D*(1+1/u)*P.gaussian u x*|R (t-u) x| ≤ P.I t 0) :
    |P.E.val (A * (P.slice t u).mass - F * (P.gaussian u * R (t-u)))| ≤
      C*(P.I t u + P.I t 0) := by
  have hp : 0 ≤ P.I t 0 := by rw [P.zero_I]; exact (P.at_zero _ (hu.trans ht)).le
  rw [show P.I t u = P.E.val (P.slice t u).mass from if_neg hu.ne',mul_add]
  apply P.E.weighted
  intro x
  have hg := P.positive_gaussian hu x
  have hm : 0 ≤ (P.slice t u).mass x := mul_nonneg hg.le (P.cutoff _ (sub_pos.mpr ht) x)
  rw [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.mul_apply,
    ContinuousMap.mul_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_right (hA x) hm
  rw [abs_mul,abs_mul,abs_of_pos hg,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hF x) hg.le)
    (abs_nonneg _)).trans ((hh x).trans (le_mul_of_one_le_left hp hc))

variable [CompactSpace X]

theorem Equation.dynamics (h : P.Equation S A R) (hs : P.MomentIdentities)
    (hb : P.Bounds) (hi : P.Initial) (hT : P.Transport S A) (hr : P.Annulus R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    Flow (P.I t) (P.J t) (ε*t) C := by
  obtain ⟨F,hF⟩ := corrected hT h.tangent
  obtain ⟨D,hD,hd⟩ := multiplier_bound P
  obtain ⟨C₁,h₁⟩ := compact_bound (-A).continuous
  obtain ⟨C₂,h₂⟩ := compact_bound (P.bulk A F).continuous
  let C := max 1 (max C₁ C₂)
  have hc : 1 ≤ C := le_max_left ..
  refine ⟨C,zero_le_one.trans hc,?_⟩
  filter_upwards [hr.small hb (zero_lt_one.trans hD),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε he he'
  filter_upwards [he,self_mem_nhdsWithin] with t ht hp
  have hp' : 0 < t := hp
  have hv := mul_lt_of_lt_one_left hp' he'
  obtain ⟨hc₁,hc₂⟩ := h.continuous hs hb hi hT hp' hv
  refine ⟨by rw [zero_I]; exact P.at_zero _ hp', hc₁,hc₂,?_⟩
  intro u hu
  have hh := hu.2.trans hv
  refine ⟨_,_,h.i_rate hu.1 hh,h.j_rate hs hF hu.1 hh,?_,?_⟩
  · have h₀ (x) : |(1 : C(X,ℝ)) x| ≤ D*(1+1/u) := by
      rw [ContinuousMap.one_apply,abs_one]
      exact one_le_mul_of_one_le_of_one_le hD.le (le_add_of_nonneg_right (one_div_pos.mpr hu.1).le)
    simpa only [one_mul] using observable_bound (A := -A) hc hu.1 hh
      (fun x => by rw [← Real.norm_eq_abs];exact (h₁ x).trans (le_max_of_le_right (le_max_left ..))) h₀ (ht u hu)
  exact observable_bound hc hu.1 hh
    (fun x => by rw [← Real.norm_eq_abs];exact (h₂ x).trans (le_max_of_le_right (le_max_right ..))) (hd u hu.1) (ht u hu)


theorem Equation.control (h : P.Equation S A R) (hs : P.MomentIdentities)
    (hb : P.Bounds) (hi : P.Initial) (hT : P.Transport S A) (hr : P.Annulus R)
    (hreg : ∀ᶠ ε in 𝓝[>] (0:ℝ), P.Regular ε) : P.Control := by
  refine ⟨hb,hreg,?_,h.dynamics hs hb hi hT hr⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε hp he
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hs _ _ (mul_pos hp ht) (mul_lt_of_lt_one_left ht he)

end Patch
end
end PolarHeat.Face
