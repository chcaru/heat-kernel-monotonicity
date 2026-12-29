/-
Every metric segment begins in a rotated flat by the short
uniqueness test. Repeated short continuation proves a single
lift on the entire closed segment.
-/
import PolarHeat.Straight

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*} [MetricSpace X] {L : Submodule ℤ V} {f : V → X} {a : X}

namespace LocalFlats

variable (M : LocalFlats X L) {γ : ℝ → X} {v : V} {h : ℝ}

lemma advance (hg : Segment γ) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hst : s ≤ t) :
    dist (γ s) (γ t) = (t-s) * dist (γ 0) (γ 1) := by
  rw [hg _ hs _ ht,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]

lemma initial (hg : Segment γ) (hp : 0 < h) (h1 : 2*h ≤ 1)
    (hs : 2*h * dist (γ 0) (γ 1) < M.r) :
    ∃ f ∈ M.charts (γ 0), ∃ v : V, ‖v‖ = dist (γ 0) (γ 1) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, t ≤ 2*h → γ t = f (t • v) := by
  have h2 : 0 < 2*h := by positivity
  have hu : 2*h ∈ Set.Icc (0:ℝ) 1 := ⟨h2.le,h1⟩
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have he := advance hg hz hu h2.le
  rw [sub_zero] at he
  obtain ⟨f,hf,w,hw,he'⟩ := M.around _ _ (he.trans_lt hs)
  have hn : ‖w‖ = 2*h * dist (γ 0) (γ 1) := by
    have hh := M.small _ _ hf 0 w (by simpa using hw)
    rwa [M.center _ _ hf, he', he, zero_sub, norm_neg, eq_comm] at hh
  let v := (2*h)⁻¹ • w
  have hv : ‖v‖ = dist (γ 0) (γ 1) := by
    rw [show v = _ from rfl, norm_smul,Real.norm_of_nonneg (by positivity),hn,
      inv_mul_cancel_left₀ h2.ne']
  have H : f ((2*h) • v) = γ (2*h) := by
    unfold v
    rw [smul_inv_smul₀ h2.ne',he']
  refine ⟨f,hf,v,hv,fun t ht hl => ?_⟩
  have hta := advance hg hz ht ht.1
  rw [sub_zero] at hta
  have htb := M.ray (v := v) hf ht.1 (by
    rw [sub_zero,hv]
    exact (mul_le_mul_of_nonneg_right hl dist_nonneg).trans_lt hs)
  rw [zero_smul, M.center _ _ hf, sub_zero, hv] at htb
  have htc := M.ray (v := v) hf hl (by
    rw [hv]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) dist_nonneg).trans_lt hs)
  rw [H,hv] at htc
  exact M.unique.between _ _ _ _ (he.trans_lt hs) (hg.between ht hu hl)
    (by rw [htb,htc,he]; ring) (hta.trans htb.symm)

theorem straight (hg : Segment γ) :
    ∃ f ∈ M.charts (γ 0), ∃ v : V, ‖v‖ = dist (γ 0) (γ 1) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, γ t = f (t • v) := by
  let d := dist (γ 0) (γ 1)
  obtain ⟨h,hp,h1,hs⟩ := scale_step M.positive d
  obtain ⟨f,hf,v,hv,he⟩ := M.initial hg hp h1 hs
  refine ⟨f,hf,v,hv,scaled_induction hp he ?_⟩
  intro t ht hl ha hb
  have h2 : t-2*h ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have h3 : t-h ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have hr : 2*(h*d) < M.r := by linarith
  have h4 := advance hg h2 h3 (by linarith)
  have h5 := advance hg h3 ht (by linarith)
  have h6 := advance hg h2 ht (by linarith)
  apply M.unique.opposite (γ (t-2*h)) (γ (t-h)) _ _ _ hr
  · rw [h4]; unfold d; ring
  · rw [h5]; unfold d; ring
  · rw [h6]; unfold d; ring
  · rw [hb, M.ray hf (by linarith) (by rw [hv,sub_sub_cancel]; exact (le_mul_of_one_le_left
      (mul_nonneg hp.le dist_nonneg) one_le_two).trans_lt hr),hv,sub_sub_cancel]
  rw [ha, M.ray hf (by linarith) (by rw [hv,sub_sub_cancel]; exact hs), hv, sub_sub_cancel]
  exact mul_assoc ..

end LocalFlats
end
end PolarHeat
