/-
A concave intermediate span has strictly positive speed.
The estimate uses no lower bound on its initial or terminal speed.
-/
import FirstFoot.PressureRay

open Finset Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

variable {T a r b s M : ℝ} {V F d D : ℝ → ℝ}

structure Bound (T a r b s M : ℝ) (V F d D : ℝ → ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  s_pos : 0 < s
  derivative : ∀ t, T ≤ t → HasDerivAt V (F t) t
  terminal : ∀ t, T ≤ t → V t ≤ M
  force_le : ∀ t, T ≤ t → force (d t)-force (D t) ≤ F t
  low : ∀ t, T ≤ t → 0 < d t ∧ d t ≤ ray T a r t
  high : ∀ t, T ≤ t → ray T b s t ≤ D t

theorem Bound.compare (H : Bound T a r b s M V F d D) {q : ℝ} (hq : 0 < q)
    (hr : r ≤ q) : 4*pressure a/q - 4*pressure b/s ≤ M - V T := by
  refine remaining H.a_pos hq H.b_pos H.s_pos H.derivative H.terminal ?_
  intro t ht
  have hs := ray_pos H.b_pos H.s_pos ht
  have hd := (H.low t ht).1
  have ha : d t ≤ ray T a q t := (H.low t ht).2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht)))
  exact le_trans (sub_le_sub (force_anti hd (hd.trans_le ha) ha)
    (force_anti hs (hs.trans_le (H.high t ht)) (H.high t ht))) (H.force_le t ht)

theorem Bound.speed (H : Bound T a r b s M V F d D) : 0 < r := by
  by_contra! hr
  have hm := sub_nonneg.mpr (H.terminal T le_rfl)
  have hp := pos H.a_pos
  have hu := pos H.b_pos
  have hs := H.s_pos
  have hx : 0 < M - V T + 4*pressure b/s + 1 := by positivity
  have hq : 0 < 4*pressure a/(M - V T + 4*pressure b/s + 1) := by positivity
  have h := H.compare hq (hr.trans hq.le)
  rw [div_div_cancel₀ (by positivity : 4*pressure a ≠ 0)] at h
  linarith only [h]

theorem Bound.impulse (H : Bound T a r b s M V F d D) :
    4*pressure a/r - 4*pressure b/s ≤ M - V T :=
  H.compare H.speed le_rfl

theorem Bound.normalized (H : Bound T a r b s M V F d D)
    {n : ℝ} (hn : 0 < n) (hs : 2/n ≤ s) :
    2*n*pressure a ≤ (M - V T + 2*n*pressure b)*(n*r/2) := by
  have hl : 4*pressure b/s ≤ 2*n*pressure b := by
    rw [div_le_iff₀ H.s_pos]
    have hh := (div_le_iff₀ hn).mp hs
    linarith only [mul_le_mul_of_nonneg_right hh (pos H.b_pos).le]
  have hh : 4*pressure a/r ≤ M - V T + 2*n*pressure b := by
    linarith only [hl,H.impulse]
  have hh' := (div_le_iff₀ H.speed).mp hh
  linarith only [mul_le_mul_of_nonneg_left hh' hn.le]

end Pressure

end
end HeatKernel.FirstFoot
