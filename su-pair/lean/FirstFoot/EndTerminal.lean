/-
Derive the slopes of both rows from their real products without any distinct-turn assumption.
-/
import FirstFoot.EndBand

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {n m σ : ℕ} {j k : ℤ} {a b c d y : ℝ}

theorem at_wrap {X : Jets.Path n} (h : Band X j a b) (g : Band X k c d)
    (hz : c+2 = b) (i : ℤ) (hi : j+1 ≤ i) (hk : i ≤ k+n) :
    Tendsto (fun t => X.X t i/t) atTop (𝓝 b) := by
  rw [tendsto_order]
  constructor
  · intro u hu
    filter_upwards [h.2 u hu,eventually_gt_atTop (0:ℝ)] with t ht hp
    exact ht.trans_le (div_le_div_of_nonneg_right ((X.row t hp).strict.monotone hi) hp.le)
  intro l hl
  filter_upwards [g.1 (l-2) (by linarith),eventually_gt_atTop (0:ℝ)] with t ht hp
  have he := (X.row t hp).strict.monotone hk
  rw [(X.row t hp).shift] at he
  rw [div_lt_iff₀ hp] at ht ⊢
  linarith

theorem flat {X : Jets.Path m} (hm : 0 < m) (h : Product X m 0 σ y)
    (i : ℤ) (hi : 0 ≤ i) (hk : i < m) :
    Tendsto (fun t => X.X t i/t) atTop (𝓝 1) := by
  have hh : Band X (-1) (-1) 1 := by
    apply band h (by norm_num)
    intro v hv hv'
    simpa [Count,bank] using common_ratio m σ hm (abs_lt.mpr ⟨hv,hv'⟩)
  exact at_wrap hh hh (by norm_num) i (by omega) (by omega)

theorem two_bands {X : Jets.Path (m+1)} (h : Product X m 1 σ y)
    (ha : 0 < y) (hb : y < 1) :
    Band X (-2) (-1) (2*y-1) ∧ Band X (-1) (2*y-1) 1 := by
  constructor
  · apply band h (by linarith)
    intro v hv hv'
    have hd : |v-2*(((-1:ℤ):ℝ)+y)| < 1 := by norm_num; rw [abs_lt]; constructor <;> linarith
    have he := one_ratio m σ (abs_lt.mpr ⟨hv,by linarith⟩) hd (by norm_num; linarith)
    unfold Count
    rw [show ((1:ℕ):ℝ)*y+1+((-2:ℤ):ℝ) = ((-1:ℤ):ℝ)+y by push_cast; ring]
    exact he
  apply band h (by linarith)
  intro v hv hv'
  have hd : |v-2*(((0:ℤ):ℝ)+y)| < 1 := by norm_num; rw [abs_lt]; constructor <;> linarith
  have he := one_ratio m σ (abs_lt.mpr ⟨by linarith,hv'⟩) hd (by simpa using ha.ne')
  simpa [Count] using he

theorem terminal {X : Jets.Path (m+1)} (h : Product X m 1 σ y)
    (ha : 0 < y) (hb : y < 1) (i : ℤ) (hi : 0 ≤ i) (hk : i < m+1) :
    Tendsto (fun t => X.X t i/t) atTop (𝓝 (if i = m then 1+2*y else 1)) := by
  obtain ⟨g,hg⟩ := two_bands h ha hb
  split
  next he =>
    have hs : Tendsto (fun t => X.X t (-1)/t) atTop (𝓝 (2*y-1)) := by
      rw [tendsto_order]
      exact ⟨fun u hu => by simpa using g.2 u hu,hg.1⟩
    have hh := hs.add_const 2
    rw [show 2*y-1+2 = 1+2*y by ring] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [show i = -1+((m+1:ℕ):ℤ) by omega,(X.row t ht).shift,add_div,mul_div_cancel_right₀ _ ht.ne']
  next he => exact at_wrap hg g (by norm_num) i (by omega) (by omega)

end Terminal

end
end HeatKernel.FirstFoot
