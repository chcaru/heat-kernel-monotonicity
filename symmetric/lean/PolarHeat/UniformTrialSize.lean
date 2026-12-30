/-
Uniform positivity and size of the local approximations for a compact family of centers.
-/
import PolarHeat.SmoothForcing


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Real
namespace Family

variable {g : E → E → Form E} {f : E → E → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h : ∀ p, Normalized (g p))

variable {χ : E → ℝ}
variable {S : Set E} (c : Truncation χ) (hs : IsCompact S)

open Riemann
include hg h c hs

theorem bulk (n : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ tsupport χ,
      2 * t * |delta (g p) (coeff (g p) n) x| < approx (g p) n t x := by
  have hd := laplace hg h (f := fun p => coeff (g p) n) (coefficients hg h n)
  have hh : Continuous (fun z : ℝ × (E × E) =>
      2 * z.1 * |delta (g z.2.1) (coeff (g z.2.1) n) z.2.2|) :=
    (continuous_const.mul continuous_fst).mul (hd.continuous.comp continuous_snd).abs
  obtain ⟨U,V,hU,_,hz,hv,hu⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (hs.prod (show IsCompact (tsupport χ) from c.compact)) (isOpen_lt hh (series hg h n).continuous)
      (by rintro ⟨r,p,x⟩ ⟨hr,_⟩;change r = 0 at hr;subst r
          simp [principal_pos])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hz (Set.mem_singleton _)))]
    with t ht p hp x hx
  exact hu (a := (t,p,x)) ⟨ht,hv ⟨hp,hx⟩⟩

theorem size (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x, 0 ≤ cutoff (g p) χ n t x ∧
      cutoff (g p) χ n t x ≤ C * leader t x := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (hs.prod (show IsCompact (tsupport χ) from c.compact))).exists_bound_of_continuousOn
      (series hg h n).continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [bulk hg h c hs n,Ioo_mem_nhdsGT one_pos] with t hu ht p hp x
  by_cases hx : x ∈ tsupport χ
  · have hl := leader_pos ht.1 x
    have ha := (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1.le)
      (abs_nonneg _)).trans (hu p hp x hx).le
    have hb : |approx (g p) n t x| ≤ C := hC (t,p,x) ⟨⟨ht.1.le,ht.2.le⟩,hp,hx⟩
    unfold cutoff kernelSum
    exact ⟨mul_nonneg (c.nonneg _) (mul_nonneg hl.le ha),
      (mul_le_of_le_one_left (mul_nonneg hl.le ha) (c.bounded _)).trans
        ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb.trans (le_abs_self _))) hl.le).trans_eq
          (mul_comm _ _))⟩
  rw [(cutoff_off (g := g p) (n := n) (t := t) (notMem_tsupport_iff_eventuallyEq.mp hx)).1]
  exact ⟨le_rfl,mul_nonneg (abs_nonneg _) (leader_pos ht.1 x).le⟩

end Family
end
end PolarHeat.Geometry
