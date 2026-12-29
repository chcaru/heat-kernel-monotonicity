/-
A strict first-rise test with a linear time penalty. The largest
time in the compact cylinder is an admissible maximizing time.
-/
import PolarHeat.MirrorFlow

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {P : Set V}

omit [FiniteDimensional ℝ V] in
lemma time_grad (hu : ContDiff ℝ ∞ u) (s : ℝ) (x p : V) :
    HasDerivAt (fun t : ℝ => grad u (s-t,x) p) (-D clock (D (spatial p) u) (s,x)) 0 := by
  have he := at_zero (smoothD hu (spatial p)) (s,x) (-clock)
  simp only [D, map_neg] at he
  simpa only [clock, Prod.neg_mk, Prod.smul_mk, Prod.mk_add_mk, neg_zero, smul_zero, add_zero,
    smul_neg, smul_eq_mul, mul_neg, mul_one, sub_eq_add_neg, grad_apply, D] using he

lemma rise_above {ε : ℝ} (hε : 0 ≤ ε) (hu : ContDiff ℝ ∞ u) (hP : Cone P) (hk : IsCompact (region F))
    (h0 : ∀ y ∈ region F, ∀ q ∈ unitPart P, grad u (0,y) q ≤ ε)
    {T : ℝ} (hT : 0 < T) (hx : x ∈ region F) (hp : p ∈ unitPart P) (he : ε < grad u (T,x) p) :
    ∃ s, 0 < s ∧ ∃ y ∈ region F, ∃ q, Peak P (grad u (s,y)) q ∧
      (∀ w ∈ region F, grad u (s,w) q ≤ grad u (s,y) q) ∧
      0 < D clock (D (spatial q) u) (s,y) := by
  let b := (grad u (T,x) p - ε) / (2*T)
  have hb : 0 < b := div_pos (sub_pos.mpr he) (by positivity)
  have hh : ε < grad u (T,x) p - b * T := by
    unfold b
    field_simp
    linarith
  let G : (ℝ × V) × V → ℝ := fun v => grad u v.1 v.2 - b * v.1.1
  have hG : Continuous G := (grad_cont hu).sub (continuous_const.mul continuous_fst.fst)
  have hc : IsCompact (unitPart P) := (isCompact_closedBall ..).inter_left hP.closed
  have hi : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  obtain ⟨⟨⟨s,y⟩,q⟩,⟨⟨hs,hy⟩,hq⟩,hm⟩ := ((isCompact_Icc.prod hk).prod hc).exists_isMaxOn
    ⟨((T,x),p),⟨hi,hx⟩,hp⟩ hG.continuousOn
  have hm' (t) (ht : t ∈ Set.Icc (0 : ℝ) T) (w) (hw : w ∈ region F) (r) (hr : r ∈ unitPart P) :
      grad u (t,w) r - b * t ≤ grad u (s,y) q - b * s := @hm ((t,w),r) ⟨⟨ht,hw⟩,hr⟩
  have hpos := hh.trans_le (hm' T hi x hx p hp)
  have hq' := (mul_nonneg hb.le hs.1).trans_lt (sub_pos.mp (hε.trans_lt hpos))
  have hs' : 0 < s := lt_of_le_of_ne hs.1 (by
    intro e; subst s; rw [mul_zero,sub_zero] at hpos; exact hpos.not_ge (h0 y hy q hq))
  refine ⟨s, hs', y, hy, q, ⟨hq,hq',fun r hr =>
    (sub_le_sub_iff_right _).mp (hm' s hs y hy r hr)⟩,
    fun w hw => (sub_le_sub_iff_right _).mp (hm' s hs w hw q hq), ?_⟩
  have hd := (time_grad hu s y q).sub (((hasDerivAt_id' (0 : ℝ)).const_sub s).const_mul b)
  have hr : -D clock (D (spatial q) u) (s,y) - b * (-1) ≤ 0 := by
    refine right_nonpos hd ?_
    filter_upwards [Ioc_mem_nhdsGT hs'] with t ht
    have hst : s-t ∈ Set.Icc (0 : ℝ) T := ⟨sub_nonneg.mpr ht.2,
      (sub_le_self _ ht.1.le).trans hs.2⟩
    simpa using hm' (s-t) hst y hy q hq
  linarith
end
end PolarHeat.PDE
