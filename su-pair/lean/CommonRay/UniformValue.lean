/-
Extend the compactified differences to the whole group. These
continuous functions are uniformly bounded on the product of
the compactified time interval and the group.
-/
import CommonRay.Values
import MatrixHeat.Haar

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open Metric Lattice
variable {t a : ℝ} {u : Vec n}

theorem sector_cont (hn : 0 < n) (h : ℤ) (q : Time) (p : Space n) (hp : 0 < p.1.re) :
    ContinuousAt (fun z : Time × Space n => sector hn h z.1 z.2) (q,p) := by
  obtain ⟨r,hr,w,hw,hb⟩ := neighborhood hn p hp h
  let S : Set (Time × Space n) := Prod.snd ⁻¹' ball p r
  have hs : S ∈ 𝓝 (q,p) := continuousAt_snd (ball_mem_nhds p hr)
  have hc (m : Fiber n h) : Continuous (fun z : Time × Space n =>
      (shade m.val z.1:ℂ) * term hn m.val z.2) :=
    (Complex.continuous_ofReal.comp ((shade_cont m.val).comp continuous_fst)).mul
      ((term_smooth hn m.val).continuous.comp continuous_snd)
  refine (continuousOn_tsum (s := S)
    (f := fun m : Fiber n h => fun z : Time × Space n =>
      (shade m.val z.1:ℂ) * term hn m.val z.2) (fun m => (hc m).continuousOn) hw ?_).continuousAt hs
  intro m z hz
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (shade_small _ _)).trans (hb m z.2 hz)

def groupValue (hn : 0 < n) (a : ℝ) (q : Time) (g : SU n) :=
  (family hn q (a,g.val)).re

theorem group_cont (hn : 0 < n) (ha : 0 < a) :
    Continuous fun z : Time × SU n => groupValue hn a z.1 z.2 := by
  have hc : Continuous (fun z : Time × SU n => (z.1,(a:ℂ),z.2.val)) :=
    continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hh : Continuous (fun z : Time × SU n => family hn z.1 (a,z.2.val)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hd : ContinuousAt (fun w : Time × Space n => family hn w.1 w.2) (z.1,a,z.2.val) :=
      tendsto_finsetSum _ (fun i _ => sector_cont hn (i:Fin n).val z.1 (a,z.2.val) ha)
    exact ContinuousAt.comp (f := fun z : Time × SU n => (z.1,(a:ℂ),z.2.val)) hd hc.continuousAt
  exact Complex.continuous_re.comp hh

theorem group_eq (hn : 0 < n) (a : ℝ) (q : Time) (g : SU n) (hu : Coordinates g.val u) :
    groupValue hn a q g = (family hn q (a,point u)).re := by
  refine congrArg Complex.re (sum_congr rfl fun i _ => ?_)
  refine tsum_congr fun m => ?_
  simp only [MatrixHeat.term,chi_coordinates hn _ hu,chi_point hn hu.1]

theorem group_difference (hn : 2 ≤ n) (ha : 0 < a) (hat : a ≤ t) (g : SU n) :
    let hp : 0 < n := by omega
    groupValue hp a (index hat) g - groupValue hp a (index hat) 1 =
      factor n a t * (density t g - density t (1:SU n)) := by
  have hp : 0 < n := by omega
  obtain ⟨u,hu⟩ := coordinates g.property
  have hz : Coordinates (1:SU n).val 0 :=
    ⟨by simp,1,by change (1:Mat n) * 1 = 1 * point 0; rw [point_zero]⟩
  dsimp only
  rw [group_eq hp a _ _ hu,group_eq hp a _ _ hz]
  have he := flat_difference hn ha hat hu.1
  rw [density_spec hp (ha.trans_le hat) g hu,density_spec hp (ha.trans_le hat) 1 hz,
    Complex.ofReal_re,Complex.ofReal_re] at he
  exact he

theorem compact_bound (hn : 0 < n) {f : Time → SU n → ℝ}
    (hc : Continuous fun z : Time × SU n => f z.1 z.2) :
    ∃ C, 0 ≤ C ∧ ∀ q g, |f q g| ≤ C := by
  letI := su_compact hn
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
    ⟨(limitTime,(1:SU n)),Set.mem_univ _⟩ hc.abs.continuousOn
  exact ⟨_,abs_nonneg (f z.1 z.2),fun q g => hz (Set.mem_univ (q,g))⟩

end
end HeatKernel.FirstFoot.CommonRay
