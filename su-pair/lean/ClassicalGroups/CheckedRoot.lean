/-
A strict sign change and a simple unique crossing on the entire half-line.
-/
import ClassicalGroups.CheckedChain

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

variable {l r : ℝ} {g : ℝ → ℝ}

theorem falls (hg : ∀ x : ℝ, (↑(m+1:ℕ):ℝ) ≤ x → DifferentiableAt ℝ g x)
    (hs : ∀ x : ℝ, (↑(m+1:ℕ):ℝ) ≤ x → 0 < CentralCheck.shape (↑(m+1:ℕ)) g x) :
    StrictAntiOn (fun x => g x / (x-(↑(m+1:ℕ):ℝ))^(m+1)) (Set.Ioi (↑(m+1:ℕ):ℝ)) := by
  let N : ℝ := ↑(m+1:ℕ)
  have hd (x : ℝ) (hx : N < x) :
      HasDerivAt (fun y => g y / (y-N)^(m+1))
        (-CentralCheck.shape N g x/(x-N)^(m+2)) x := by
    have hu := sub_pos.mpr hx
    have h := (hg x hx.le).hasDerivAt.div (((hasDerivAt_id' x).sub_const N).pow (m+1))
      (pow_ne_zero _ hu.ne')
    refine h.congr_deriv ?_
    simp only [CentralCheck.shape,Pi.pow_apply,Nat.add_sub_cancel,mul_one]
    rw [pow_succ _ (m+1),pow_succ _ m]
    change _ = -(↑(m+1:ℕ)*g x - (x-N)*deriv g x) / _
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  rw [(hd x hx).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (hs x (le_of_lt hx)))
    (pow_pos (sub_pos.mpr hx) _)

structure Root (m : ℕ) (T : ℝ) : Prop where
  degree : 5 ≤ m+1
  strict : (↑(m+1:ℕ):ℝ) < T
  bound : (↑(m+1:ℕ):ℝ)^2 < 3*T
  zero : G m T = 0
  slope : ∃ u < 0, HasDerivAt (G m) u T
  before : ∀ t : ℝ, (↑(m+1:ℕ):ℝ) < t → t < T → 0 < G m t
  after : ∀ t : ℝ, T < t → G m t < 0
  cubic : Bounds.cubic m T < 0
  quartic : 0 < fourth m T

theorem root (h : Certified m) : ∃ T, Root m T := by
  obtain ⟨l,r,h⟩ := h
  have hc : ContinuousOn (G m) (Set.Icc l r) := fun x hx =>
    (h.smooth x (h.left.le.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨T,⟨hl,hr⟩,hz⟩ := intermediate_value_Ioo' h.strict.le hc
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨h.low,h.high⟩)
  have hs := h.left.trans hl
  have hd := falls h.smooth h.shape
  have hh := h.shape T hs.le
  rw [CentralCheck.shape,hz,mul_zero,zero_sub,neg_pos] at hh
  obtain ⟨hp,hq⟩ := h.jets T hl.le hr.le
  refine ⟨T,h.degree,hs,by linarith [h.size],hz,⟨_,neg_of_mul_neg_right hh
    (sub_pos.mpr hs).le,(h.smooth T hs.le).hasDerivAt⟩,?_,?_,hp,hq⟩
  · intro t hu ht
    have e := hd (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr hs) ht
    simp only [hz,zero_div] at e
    simpa using (lt_div_iff₀ (pow_pos (sub_pos.mpr hu) (m+1))).mp e
  intro t ht
  have e := hd (Set.mem_Ioi.mpr hs) (Set.mem_Ioi.mpr (hs.trans ht)) ht
  simp only [hz,zero_div] at e
  simpa using (div_lt_iff₀ (pow_pos (sub_pos.mpr (hs.trans ht)) (m+1))).mp e
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
