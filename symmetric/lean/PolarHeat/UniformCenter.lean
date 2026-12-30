/-
The leading coefficient is uniformly bounded below near the centers.
-/
import PolarHeat.UniformCollar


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

theorem lower (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x : E, ‖x‖ ≤ r →
      leader t x / 2 ≤ cutoff (g p) χ n t x := by
  have ha : Continuous (fun q : (ℝ × E) × E => χ q.1.2 * approx (g q.2) n q.1.1 q.1.2) :=
    (c.smooth.continuous.comp (continuous_snd.comp continuous_fst)).mul
      ((series hg h n).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  obtain ⟨U,V,hU,_,hz,hv,hu⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((0:ℝ),(0:E)))) hs
      (isOpen_lt (continuous_const (y := 1/2)) ha)
      (by rintro ⟨q,p⟩ ⟨hq,_⟩;change q = (0,0) at hq;subst q
          simp only [Set.mem_setOf_eq,c.near.self_of_nhds,approx_zero,principal_origin]
          norm_num)
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds (hz (Set.mem_singleton _)))
  refine ⟨r,hr,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht p hp x hx
  have hh : (t,x) ∈ U := hd (by
    rw [mem_closedBall,Prod.dist_eq]
    simpa [abs_of_pos ht.1] using max_le ht.2.le hx)
  have he : 1/2 < χ x * approx (g p) n t x := hu (a := ((t,x),p)) ⟨hh,hv hp⟩
  rw [cutoff,kernelSum]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left he.le
    (leader_pos ht.1 x).le).trans_eq (by ring))
end Family
end
end PolarHeat.Geometry
