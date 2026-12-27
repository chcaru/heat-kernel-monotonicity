/-
A constant limiting integer count on a tilt interval brackets two consecutive labels.
-/
import FirstFoot.EndCount

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {m r σ : ℕ} {a b v y : ℝ} {j : ℤ} {X : Jets.Path (m+r)}

def Band {n : ℕ} (Z : Jets.Path n) (j : ℤ) (a b : ℝ) :=
  (∀ l, a < l → ∀ᶠ t in atTop, Z.X t j/t < l) ∧
  (∀ u, u < b → ∀ᶠ t in atTop, u < Z.X t (j+1)/t)

def Count (m r σ : ℕ) (y v : ℝ) (j : ℤ) :=
  Tendsto (fun t => ratio (bank m σ y r) t (v*t)) atTop (𝓝 (r*y+1+j))

theorem locate (hp : Product X m r σ y) (h : Count m r σ y v j)
    (ha : a < v) (hb : v < b) :
    ∀ᶠ t in atTop, X.X t j/t < b ∧ a < X.X t (j+1)/t := by
  have hz : Tendsto (fun t : ℝ => margin (m+r)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he := (tendsto_order.mp h)
  filter_upwards [he.1 (r*y+1+j-1/2) (by linarith),he.2 (r*y+1+j+1/2) (by linarith),
    (tendsto_order.mp hz).2 (b-v) (by linarith),(tendsto_order.mp hz).2 (v-a) (by linarith),
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (margin (m+r))]
      with t h1 h2 h3 h4 ht hs
  have hd : margin (m+r) ≤ 2*t := by linarith
  rw [mean_at hp ht] at h1 h2
  rw [div_lt_iff₀ ht] at h3 h4
  constructor
  · rw [div_lt_iff₀ ht]
    by_contra! hc
    have hi := upper_sum (X.tail ht) (X.row t ht) hd (x := v*t) (j-1)
      (by rw [sub_add_cancel]; linarith)
    rw [Int.cast_sub,Int.cast_one] at hi
    linarith
  rw [lt_div_iff₀ ht]
  by_contra! hc
  have hi := lower_sum (X.tail ht) (X.row t ht) hd (x := v*t) (j+1) (by linarith)
  rw [Int.cast_add,Int.cast_one] at hi
  linarith

theorem band (hp : Product X m r σ y) (hab : a < b)
    (hh : ∀ v, a < v → v < b → Count m r σ y v j) : Band X j a b := by
  constructor
  · intro l hl
    obtain ⟨v,hv,hb'⟩ := exists_between (lt_min hab hl)
    obtain ⟨hb,hl'⟩ := lt_min_iff.mp hb'
    exact (locate hp (hh v hv hb) hv hl').mono fun _ h => h.1
  intro u hu
  obtain ⟨v,hv,hb⟩ := exists_between (max_lt hab hu)
  obtain ⟨ha,hl⟩ := max_lt_iff.mp hv
  exact (locate hp (hh v ha hb) hl hb).mono fun _ h => h.2

end Terminal

end
end HeatKernel.FirstFoot
