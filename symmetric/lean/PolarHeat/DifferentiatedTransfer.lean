/-
A residual bounded by Ct in relative size with its parameter derivative gives a C¹ quadratic error.
-/
import PolarHeat.FaceTransfer

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open Riemann

variable {a b c u s t C M L T : ℝ} {p q : ℝ → ℝ}

variable {f g : ℝ → ℝ → ℝ}

lemma local_parameter {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in atStart (0:ℝ), P z) :
    ∀ᶠ z in atStart (0:ℝ), ∀ᶠ s in 𝓝 z.2, P (z.1,s) := by
  obtain ⟨pt,ht,ps,hs,he⟩ := eventually_prod_iff.mp h
  filter_upwards [tendsto_fst.eventually ht,tendsto_snd.eventually hs.eventually_nhds] with z hz hy
  exact hy.mono fun _ h' => he hz h'

namespace Transfer
variable (h : Transfer f g) (e : Expansion g p q)
include h e

theorem near : Near f g := by
  obtain ⟨A,hA,ha⟩ := h.uniform e
  obtain ⟨_,_,_,_,he⟩ := e
  refine ⟨A,hA,?_⟩
  filter_upwards [local_parameter h.law,local_parameter ha,he,tendsto_fst.eventually h.time]
    with z hz hu hv ht
  have H := hu.self_of_nhds
  have hf := hz.self_of_nhds.1
  have h₀ : h.I z.1 0 =ᶠ[𝓝 z.2] f z.1 := hz.mono fun _ hh => hh.2.1
  have hT : h.I z.1 (h.duration z.1) =ᶠ[𝓝 z.2] g z.1 := hz.mono fun _ hh => hh.2.2.1
  have ht' := mul_le_mul_of_nonneg_left ht.2 (mul_pos hA (ht.1.trans_le ht.2)).le
  rw [mul_assoc A z.1 z.1,← sq] at ht'
  refine ⟨hf,hv.1,?_,?_⟩
  · have hp := slope_bound ht.1.le H.1 (fun _ hx => (H.2 _ hx).1) (fun _ hx => (H.2 _ hx).2.1)
    rw [sub_zero,h₀.self_of_nhds,hT.self_of_nhds,abs_sub_comm] at hp
    exact hp.trans ht'
  have hd := move_parameter (I := h.I z.1) (J := h.J z.1) (L := A*z.1) ht.1
    (hu.mono fun _ k => ⟨k.1,fun _ hh => ⟨(k.2 _ hh).1,(k.2 _ hh).2.2⟩⟩)
    ((hf.differentiableAt one_ne_zero).congr_of_eventuallyEq h₀)
    ((hv.1.differentiableAt one_ne_zero).congr_of_eventuallyEq hT)
  rw [h₀.deriv_eq,hT.deriv_eq,abs_sub_comm] at hd
  exact hd.trans ht'

theorem expansion : Expansion f p q := (h.near e).expansion e
end Transfer
end
end PolarHeat.Stratum
