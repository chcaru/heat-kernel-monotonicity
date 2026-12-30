/-
Uniform positivity and size of the finite expansion on the support of a smooth truncation.
-/
import PolarHeat.CutoffSupport
import PolarHeat.GaussianPowers
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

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

open Riemann

structure Truncation (χ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ x, 0 ≤ χ x
  bounded : ∀ x, χ x ≤ 1
  near : χ =ᶠ[𝓝 (0:E)] fun _ => 1
  compact : HasCompactSupport χ

lemma truncation_bump (b : ContDiffBump (0:E)) : Truncation (b : E → ℝ) :=
  ⟨b.contDiff,fun _ => b.nonneg,fun _ => b.le_one,b.eventuallyEq_one,b.hasCompactSupport⟩

namespace Truncation
variable (c : Truncation χ)
include c

omit [FiniteDimensional ℝ E] in
lemma uniform {a b : ℝ × E → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x ∈ tsupport χ, a (0,x) < b (0,x)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ tsupport χ, a (t,x) < b (t,x) := by
  obtain ⟨U,V,hU,_,hz,hv,hs⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (show IsCompact (tsupport χ) from c.compact) (isOpen_lt ha hb)
      (by rintro ⟨r,x⟩ ⟨hr,hx⟩;change r = 0 at hr;subst r;exact h x hx)
  filter_upwards [hU.mem_nhds (hz (Set.mem_singleton _))] with t ht x hx
  exact hs (a := (t,x)) ⟨ht,hv hx⟩

theorem bulk (h : Normalized g) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ tsupport χ,
      2 * t * |delta g (coeff g n) x| < approx g n t x := by
  have hh : Continuous (fun z : ℝ × E => 2 * z.1 * |delta g (coeff g n) z.2|) :=
    (continuous_const.mul continuous_fst).mul
      (((h.laplace_smooth (h.coeff_smooth n)).continuous.comp continuous_snd).abs)
  refine (c.uniform hh (h.approx_smooth n).continuous ?_).filter_mono nhdsWithin_le_nhds
  intro x _
  simp [Function.uncurry,principal_pos]

theorem size (h : Normalized g) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, 0 ≤ cutoff g χ n t x ∧
      cutoff g χ n t x ≤ C * leader t x := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (show IsCompact (tsupport χ) from c.compact)).exists_bound_of_continuousOn
      (h.approx_smooth n).continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [c.bulk h n,Ioo_mem_nhdsGT one_pos] with t hu ht x
  by_cases hx : x ∈ tsupport χ
  · have hl := leader_pos ht.1 x
    have ha := (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1.le)
      (abs_nonneg _)).trans (hu x hx).le
    have hb : |approx g n t x| ≤ C := hC (t,x) ⟨⟨ht.1.le,ht.2.le⟩,hx⟩
    unfold cutoff kernelSum
    exact ⟨mul_nonneg (c.nonneg _) (mul_nonneg hl.le ha),
      (mul_le_of_le_one_left (mul_nonneg hl.le ha) (c.bounded _)).trans
        ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb.trans (le_abs_self _))) hl.le).trans_eq
          (mul_comm _ _))⟩
  rw [(cutoff_off (g := g) (n := n) (t := t) (notMem_tsupport_iff_eventuallyEq.mp hx)).1]
  exact ⟨le_rfl,mul_nonneg (abs_nonneg _) (leader_pos ht.1 x).le⟩

end Truncation
end
end PolarHeat.Geometry
