/-
Interpolate the decay rates of successive derivatives in the spectral expansion.
-/
import PolarHeat.JetInterpolation

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open Metric PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    {x : V} {a b c t u : ℝ} {F G H : ℝ → V → ℝ}

lemma three_absorb (he : c < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 3 * exp (-a/(4*t)) ≤ exp (-c/(4*t)) := by
  have hh := (Bridge.exponential_decay (sub_pos.mpr he)).const_mul 3
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds one_pos)] with t ht
  rw [← div_le_one (exp_pos _),mul_div_assoc,← exp_sub,← sub_div,
    show -a - -c = -(a-c) by ring]
  exact ht.le

omit [InnerProductSpace ℝ V] in
lemma LocalRate.interpolate [NormedSpace ℝ V] (hF : LocalRate F x a) (hH : LocalRate H x b)
    (v : V)
    (df : ∀ t, 0 < t → ∀ y s, HasDerivAt (fun r : ℝ => F t (y+r • v)) (G t (y+s • v)) s)
    (dg : ∀ t, 0 < t → ∀ y s, HasDerivAt (fun r : ℝ => G t (y+r • v)) (H t (y+s • v)) s)
    (hab : b < a) (hc : c < (a+b)/2) : LocalRate G x c := by
  let d := (a-b)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hab)
  filter_upwards [hF.segment v hd,hH.segment v hd,tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_fst.eventually (three_absorb hc)] with p hf hh ht hp
  have e := step_estimate (exp_pos _) (df _ ht p.2) (dg _ ht p.2) hf hh
  simp only [zero_smul,add_zero] at e
  refine e.trans (le_trans (le_of_eq ?_) hp)
  rw [mul_div_assoc,← exp_sub,← exp_add,← sub_div,← add_div,
    show -a - -d = -((a+b)/2) by unfold d;ring,
    show -b + -d = -((a+b)/2) by unfold d;ring]
  ring

namespace Spectrum
variable (D : Spectrum V ι)

variable [FiniteDimensional ℝ V]

def jet : List V → Spectrum V ι
  | [] => D
  | v :: l => (jet l).step (0,v)

lemma along (v : V) (t : ℝ) (ht : 0 < t) (x : V) (s : ℝ) :
    HasDerivAt (fun r : ℝ => D.profile t (x+r • v)) ((D.step (0,v)).profile t (x+s • v)) s := by
  rw [← D.slope ht]
  have hd : HasDerivAt (fun r : ℝ => x+r • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add x
  exact ((D.spatial ht).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd

end Spectrum
end
end PolarHeat
