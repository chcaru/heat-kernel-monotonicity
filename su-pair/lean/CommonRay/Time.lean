/-
Compactify t ≥ a by q = exp(a-t). The scale is exp((t-a)*gap).
Apply it to differences from the identity. This removes the trivial
representation even when the spectrum is singular.
-/
import CommonRay.Modes

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

abbrev Time := Set.Icc (0:ℝ) 1
def limitTime : Time := ⟨0,⟨le_rfl,zero_le_one⟩⟩

variable {a t : ℝ} {u : Vec n}

def index (hat : a ≤ t) : Time :=
  ⟨exp (a-t),⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr hat)⟩⟩

theorem either (a : ℝ) (q : Time) :
    q = limitTime ∨ ∃ t, ∃ hat : a ≤ t, q = index hat := by
  rcases q.property.1.eq_or_lt with h|h
  · exact Or.inl (Subtype.ext h.symm)
  have he : a ≤ a - log q.val := by linarith [log_nonpos h.le q.property.2]
  refine Or.inr ⟨_,he,Subtype.ext ?_⟩
  change q.val = exp (a-(a-log q.val))
  rw [sub_sub_cancel,exp_log h]

def shade (m : Fin n → ℤ) (q : Time) : ℝ :=
  q.val ^ max (casimir m - gap n) 0

theorem shade_cont (m : Fin n → ℤ) : Continuous (shade m) :=
  (continuous_rpow_const (le_max_right _ _)).comp continuous_subtype_val

theorem shade_small (m : Fin n → ℤ) (q : Time) :
    ‖(shade m q : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,shade,abs_of_nonneg (rpow_nonneg q.property.1 _)]
  exact rpow_le_one q.property.1 q.property.2 (le_max_right _ _)

theorem scale_mode (hn : 2 ≤ n) (ha : 0 < a) (hat : a ≤ t) (hu : ∑ i, u i = 0)
    (m : Fin n → ℤ) :
    shade m (index hat) * (mode a u m - mode a 0 m) =
      exp ((t-a)*gap n) * (mode t u m - mode t 0 m) := by
  rcases lt_or_ge (casimir m) (gap n) with h|h
  · rw [low_constant hn hu ha h,low_constant hn hu (ha.trans_le hat) h]
    simp
  have he (v : Vec n) :
      shade m (index hat) * mode a v m = exp ((t-a)*gap n) * mode t v m := by
    have hh : shade m (index hat) * exp (-a*casimir m) =
        exp ((t-a)*gap n) * exp (-t*casimir m) := by
      rw [shade,max_eq_left (sub_nonneg.mpr h),index]
      simp only [← exp_mul,← exp_add]
      congr 1
      ring
    simp only [mode,Weyl.summand,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    rw [mul_left_comm,hh,mul_left_comm]
  rw [mul_sub,mul_sub,he u,he 0]

theorem infinity_mode (hn : 2 ≤ n) (ha : 0 < a) (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    shade m limitTime * (mode a u m - mode a 0 m) = coefficient a m * (cosine u - n) := by
  rcases lt_trichotomy (casimir m) (gap n) with h|h|h
  · rw [low_constant hn hu ha h,coefficient,if_neg h.ne]
    simp
  · rw [shade,h,sub_self,max_self,Real.rpow_zero,one_mul,(at_gap hn hu ha h).2,
      (at_gap hn (by simp : ∑ i, (0:Vec n) i = 0) ha h).2,cosine_zero,mul_sub]
  · rw [shade,max_eq_left (sub_nonneg.mpr h.le),limitTime,coefficient,if_neg h.ne']
    simp only [Real.zero_rpow (sub_ne_zero.mpr h.ne'),zero_mul]

theorem coeff_nonneg (hn : 2 ≤ n) (ha : 0 < a) (m : Fin n → ℤ) :
    0 ≤ coefficient a m := by
  by_cases h : casimir m = gap n
  · exact (at_gap hn (by simp : ∑ i, (0:Vec n) i = 0) ha h).1
  simp [coefficient,h]

theorem coefficient_sum (ha : 0 < a) (i : Fin n) :
    Summable fun m : Fiber n i.val => coefficient a m.val := by
  have hs := (Complex.hasSum_re (Weyl.summable ha (0:Vec n) i.val).hasSum).div_const (n:ℝ)
  let s := {m : Fiber n i.val | casimir m.val = gap n}
  apply (hs.summable.indicator s).congr
  intro m
  simp only [coefficient,mode,Set.indicator,s,Set.mem_setOf_eq]

def multiplicity (a : ℝ) (n : ℕ) :=
  ∑ i : Fin n, ∑' m : Fiber n i.val, coefficient a m.val

theorem multiplicity_pos (hn : 2 ≤ n) (ha : 0 < a) : 0 < multiplicity a n := by
  obtain ⟨i,m,hm⟩ := sample hn a
  refine sum_pos' (fun j _ => tsum_nonneg fun m => coeff_nonneg hn ha m.val) ?_
  exact ⟨i,mem_univ _,(coefficient_sum ha i).tsum_pos (fun v => coeff_nonneg hn ha v.val) m hm⟩

end
end HeatKernel.FirstFoot.CommonRay
