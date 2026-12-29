/-
Integrate the six scalar primitives along a regular ray and exclude the singular integration constant by the zero-time condition.
-/
import PolarHeat.TripleTrace

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section


variable {x y z C : ℝ} {p : ℝ → ℝ}



def primitive (x y z : ℝ) := 14*π^2 - longs g x y z/2

def rhs (x y z : ℝ) := 14*π^2 - longs (fun y => g y + y*gp y) x y z/2

lemma g_radial {t : ℝ} (hx : active (t*x)) :
    HasDerivAt (fun s : ℝ => s*g (s*x)) (g (t*x) + t*x*gp (t*x)) t := by
  have hd := (hasDerivAt_id' t).mul ((g_deriv hx).comp t ((hasDerivAt_id' t).mul_const x))
  simp only [Function.comp_def] at hd
  exact hd.congr_deriv (by ring)

lemma primitive_deriv (h : Interior x y z) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    HasDerivAt (fun s : ℝ => s*primitive (s*x) (s*y) (s*z)) (rhs (t*x) (t*y) (t*z)) t := by
  have hh (w : ℝ) (hw : active w) := g_radial (hw.shrink ht ht')
  have hl := (((((hh _ h.d).add (hh _ h.e)).add (hh _ h.f)).add
    (hh _ h.g)).add (hh _ h.h)).add (hh _ h.i)
  have hd := ((hasDerivAt_id' t).mul_const (14*π^2)).sub (hl.div_const 2)
  simp only [Pi.add_apply,one_mul] at hd
  simp only [rhs,longs,← mul_sub,← mul_add]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards with s
  simp only [Pi.sub_apply,primitive,longs,← mul_sub,← mul_add]
  ring

lemma primitive_zero (h : Interior x y z) :
    Tendsto (fun s : ℝ => s*primitive (s*x) (s*y) (s*z)) (𝓝[>] 0) (𝓝 0) := by
  have hl := (((((small_g h.d.ne).add (small_g h.e.ne)).add (small_g h.f.ne)).add
    (small_g h.g.ne)).add (small_g h.h.ne)).add (small_g h.i.ne)
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd := (ht.mul_const (14*π^2)).sub (hl.div_const 2)
  simp only [zero_mul,zero_add,zero_div,sub_zero] at hd
  apply hd.congr'
  filter_upwards with s
  simp only [primitive,longs,id_eq,← mul_sub,← mul_add]
  ring

lemma constant {f : ℝ → ℝ} (h : ∀ t : ℝ,0 < t → t ≤ 1 → HasDerivAt f 0 t)
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0)) : f 1 = 0 := by
  apply tendsto_nhds_unique _ h₀
  apply (tendsto_const_nhds (x := f 1)).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with s hs he
  obtain ⟨_,_,hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) he
    (fun t ht => (h _ (lt_of_lt_of_le hs ht.1) ht.2).continuousAt.continuousWithinAt)
    (fun t ht => h _ (lt_trans hs ht.1) ht.2.le)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh.symm).resolve_right (sub_pos.mpr he).ne')
end
end PolarHeat.ClassicalType.Triple
