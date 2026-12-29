/-
A periodic scalar maximum principle. Only ordinary points enter the equation hypothesis.
-/
import PolarHeat.Transverse
import PolarHeat.Ray

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}


variable {L : Submodule ℤ V} {T ε : ℝ}

structure CellCompact (L : Submodule ℤ V) : Prop where
  compact : IsCompact {x | InCell L x}
  closest : ∀ x, ∃ z, Nearest L x z

lemma periodic_max (hc : CellCompact L) (hu : ContDiff ℝ ∞ u)
    (he : ∀ z : ℝ × V, 0 < z.1 → D clock u z = generator R u z)
    (hp : ∀ t, 0 ≤ t → Periodic L (slice u t))
    (h0 : ∀ x, InCell L x → u (0,x) ≤ ε)
    (hT : 0 < T) (x : V) : u (T,x) ≤ ε := by
  by_contra! h
  let b := (u (T,x) - ε) / (2*T)
  have hb : 0 < b := div_pos (sub_pos.mpr h) (by positivity)
  have hh : ε < u (T,x) - b * T := by
    unfold b
    field_simp
    linarith
  let G : ℝ × V → ℝ := fun v => u v - b * v.1
  have hG : Continuous G := hu.continuous.sub (continuous_const.mul continuous_fst)
  have hi : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  obtain ⟨w,hw⟩ := hc.closest x
  obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hm⟩ := (isCompact_Icc.prod hc.compact).exists_isMaxOn
    ⟨(T,x-w),hi,hw.translate⟩ hG.continuousOn
  have hm' (t) (ht : t ∈ Set.Icc (0 : ℝ) T) (v) :
      u (t,v) - b * t ≤ u (s,y) - b * s := by
    obtain ⟨q,hq⟩ := hc.closest v
    have hq' : u (t,v-q) = u (t,v) := hp t ht.1 v q hq.1
    rw [← hq']
    exact @hm (t,v-q) ⟨ht,hq.translate⟩
  have hpos := hh.trans_le (hm' T hi x)
  have hs' : 0 < s := lt_of_le_of_ne hs.1 (by
    intro e; subst s; rw [mul_zero,sub_zero] at hpos; exact hpos.not_ge (h0 y hy))
  have hd : HasDerivAt (fun t : ℝ => u (s-t,y)) (-D clock u (s,y)) 0 := by
    have he' := at_zero hu (s,y) (-clock)
    simp only [D,map_neg] at he'
    simpa only [clock,Prod.neg_mk,Prod.smul_mk,Prod.mk_add_mk,neg_zero,smul_zero,add_zero,
      smul_neg,smul_eq_mul,mul_neg_one,D,sub_eq_add_neg] using he'
  have hr : -D clock u (s,y) - b * (-1) ≤ 0 := by
    refine right_nonpos (hd.sub (((hasDerivAt_id' (0 : ℝ)).const_sub s).const_mul b)) ?_
    filter_upwards [Ioc_mem_nhdsGT hs'] with t ht
    have hst : s-t ∈ Set.Icc (0 : ℝ) T := ⟨sub_nonneg.mpr ht.2,
      (sub_le_self _ ht.1.le).trans hs.2⟩
    simpa using hm' (s-t) hst y
  have hn : D clock u (s,y) ≤ 0 := by
    rw [he _ hs']
    apply generator_at_max R hu
    intro v
    exact Eventually.of_forall fun t => by
      simpa [spatial] using (sub_le_sub_iff_right (b*s)).mp (hm' _ hs (y + t • v))
  linarith
end
end PolarHeat.PDE
