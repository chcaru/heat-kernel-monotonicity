/-
A positive maximum of the product is attained at a strict alternating tuple.
-/
import FirstFoot.ParaCompact

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} [NeZero n] {G : ℝ → ℝ → ℝ} {s T t : ℝ} {u : Fin n → ℝ}

theorem Joint.score_continuous (h : Joint G) (hs : 0 < s) :
    ContinuousOn (fun q => score (G q.1) q.2) (domain G s T n) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have ht := hs.trans_le hp.1.1
  have hh (i : Fin n) : Tendsto (fun q => G q.1 (q.2 i)^2)
      (𝓝 p) (𝓝 (G p.1 (p.2 i)^2)) :=
    (h.along ht continuous_fst.continuousAt
      (((continuous_apply i).comp continuous_snd).continuousAt)).pow 2
  exact tendsto_finsetProd univ fun i _ => hh i

structure Best (G : ℝ → ℝ → ℝ) (s T t : ℝ) (u : Fin n → ℝ) : Prop where
  time : t ∈ Set.Icc s T
  inside : u ∈ Set.Icc 0 (fun _ => 4)
  frame : Frame (G t) u
  maximum : ∀ a, a ∈ Set.Icc s T → ∀ w : Fin n → ℝ, Frame (G a) w → score (G a) w ≤ score (G t) u

theorem best (hc : Joint G) (hp : ∀ t, 0 < t → Paired (G t))
    (hs : 0 < s) (ht : s ≤ T) (hf : Frame (G s) u) :
    ∃ t w, Best G s T t (n := n) w := by
  obtain ⟨v,hv,hh,_⟩ := (hp s hs).fit hf
  have hr : (s,v) ∈ domain G s T n := ⟨⟨le_rfl,ht⟩,hv,hh.weak⟩
  obtain ⟨⟨t,w⟩,⟨hT,hw,he⟩,hb⟩ :=
    (hc.compact hs).exists_isMaxOn ⟨_,hr⟩ (hc.score_continuous hs)
  have hn : 0 < score (G t) w := hh.positive.trans_le (hb hr)
  refine ⟨t,w,hT,hw,(hp t (hs.trans_le hT.1)).strict he hn,?_⟩
  intro a ha z hz
  obtain ⟨r,hr,hf',hv'⟩ := (hp a (hs.trans_le ha.1)).fit hz
  rw [← hv']
  exact hb (show (a,r) ∈ domain G s T n from ⟨ha,hr,hf'.weak⟩)

end Parabolic

end
end HeatKernel.FirstFoot
