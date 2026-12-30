/-
Global smooth positive extension of the metric germ in exponential coordinates.
-/
import PolarHeat.PrincipalTransport
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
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

omit [FiniteDimensional ℝ E] in
lemma Positive.blend {a : ℝ} (hp : Positive G) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Positive (a • G + (1-a) • innerSL ℝ) := by
  constructor
  · intro v w
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [hp.symm v w, show (innerSL ℝ) v w = (innerSL ℝ) w v from real_inner_comm w v]
  intro v hv
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add,sub_zero,one_mul]
    exact real_inner_self_pos.mpr hv
  exact add_pos_of_pos_of_nonneg (mul_pos h (hp.pos _ hv))
    (mul_nonneg (sub_nonneg.mpr ha') (real_inner_self_nonneg))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem normalize (hg : ContDiff ℝ ∞ g) (ho : g 0 = innerSL ℝ)
    (hp : ∀ᶠ a in 𝓝 (0:E), Positive (g a)) :
    ∃ G, Normalized G ∧ G =ᶠ[𝓝 0] g := by
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp hp
  let b : ContDiffBump (0:E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let G := fun a => b a • g a + (1-b a) • (innerSL ℝ : Form E)
  have he : G =ᶠ[𝓝 0] g := by
    filter_upwards [b.eventuallyEq_one] with a ha
    ext u v
    simp only [G,show b a = 1 from ha,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      sub_self,zero_mul,one_mul,add_zero]
  refine ⟨G,⟨?_,?_,he.self_of_nhds.trans ho⟩,he⟩
  · rw [← contDiffOn_univ,contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v
    exact ((b.contDiff.mul ((hg.clm_apply (contDiff_const (c := u))).clm_apply
      (contDiff_const (c := v)))).add ((contDiff_const.sub b.contDiff).mul
        (contDiff_const (c := (innerSL ℝ) u v)))).contDiffOn
  intro a
  rcases le_total (dist a 0) r with h | h
  · exact Positive.blend (hh (mem_closedBall.mpr h)) b.nonneg b.le_one
  have ht : G a = innerSL ℝ := by
    ext u v
    simp only [G,b.zero_of_le_dist h,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      sub_zero,zero_mul,one_mul,zero_add]
  rw [ht]
  exact ⟨fun u v => real_inner_comm v u,fun _ ha => real_inner_self_pos.mpr ha⟩
end
end PolarHeat.Geometry
