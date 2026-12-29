/-
Obtain continuity and both derivative representations on the whole sampling interval.
-/
import PolarHeat.FlowInitial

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


def MomentIdentities (P : Patch V X) := ∀ t u, 0 < u → u < t →
  Stein P.E P.coords (P.slice t u) u P.dim

lemma corrected (h : P.Transport S A) (hn : ∀ i, ⟪(S i).a,P.d⟫ = 0) :
    ∃ F, P.Test S (P.coords.yd*P.B) (P.coords.yd*A) F := by
  obtain ⟨_,ht⟩ := h
  simpa using coordinate_product ht hn

variable [CompactSpace X]

lemma Equation.j_rate (h : P.Equation S A R) (hs : P.MomentIdentities)
    (hf : P.Test S (P.coords.yd*P.B) (P.coords.yd*A) F)
    (hu : 0 < u) (ht : u < t) :
    HasDerivAt (P.J t)
      (P.E.val (P.bulk A F * (P.slice t u).mass - P.border u * (P.gaussian u * R (t-u)))) u := by
  refine (h.flux_rate hf hu ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu ht] with v hv
  exact flux_eq (hs t v hv.1 hv.2) hv.1

lemma Equation.continuous (h : P.Equation S A R) (hs : P.MomentIdentities)
    (hb : P.Bounds) (hi : P.Initial) (hT : P.Transport S A) (ht : 0 < t) (hu : u < t) :
    ContinuousOn (P.I t) (Set.Icc 0 u) ∧ ContinuousOn (P.J t) (Set.Icc 0 u) := by
  obtain ⟨hl,hr⟩ := hi.limit hb ht
  obtain ⟨F,hF⟩ := corrected hT h.tangent
  constructor <;> intro v hv <;> rcases hv.1.eq_or_lt with rfl|hh
  · exact (continuousWithinAt_Ioi_iff_Ici.mp hl).mono Set.Icc_subset_Ici_self
  · exact (h.i_rate hh (hv.2.trans_lt hu)).continuousAt.continuousWithinAt
  · exact (continuousWithinAt_Ioi_iff_Ici.mp hr).mono Set.Icc_subset_Ici_self
  exact (h.j_rate hs hF hh (hv.2.trans_lt hu)).continuousAt.continuousWithinAt

omit [FiniteDimensional ℝ V] in
lemma multiplier_bound (P : Patch V X) : ∃ C > (1:ℝ), ∀ u, 0 < u → ∀ x,
    |P.border u x| ≤ C*(1+1/u) := by
  obtain ⟨U,hU⟩ := compact_bound P.coords.yd.continuous
  obtain ⟨W,hW⟩ := compact_bound (P.coords.yd*P.B).continuous
  refine ⟨|U|+|W|+2,by linarith [abs_nonneg U,abs_nonneg W],fun u hu x => ?_⟩
  simp only [border,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [abs_mul,abs_of_pos (one_div_pos.mpr hu)]
  have h1 : |P.coords.yd x| ≤ |U| := by simpa using (hU x).trans (le_abs_self _)
  have h2 : |(P.coords.yd*P.B) x| ≤ |W| := by simpa using (hW x).trans (le_abs_self _)
  nlinarith [abs_nonneg U,abs_nonneg W,one_div_pos.mpr hu]

end Patch
end
end PolarHeat.Face
