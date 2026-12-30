/-
Two minimizing arcs of equal speed with a common prolongation agree throughout.
-/
import PolarHeat.Symmetry

open Filter Metric
open scoped Topology

namespace PolarHeat
noncomputable section

variable {X : Type} [MetricSpace X] {γ δ : ℝ → X} {p q z : X} {u d : ℝ}

namespace Symmetries
variable (S : Symmetries X)

lemma reflect_step (hg : Segment γ) (hu : 0 < u)
    (hr : 2*u*dist (γ 0) (γ 1) < S.r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : 2*u < t) :
    S.flip (γ (t-u)) (γ (t-2*u)) = γ t := by
  have ha : t-2*u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
  have hb : t-u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
  have h₁ := LocalFlats.advance hg ha hb (by linarith)
  apply S.reverse
  · rw [dist_comm,h₁]
    linarith
  · rw [dist_comm (γ (t-u)) (γ (t-2*u)),h₁,LocalFlats.advance hg hb ht (by linarith)]
    ring
  rw [dist_comm (γ (t-u)) (γ (t-2*u)),h₁,LocalFlats.advance hg ha ht (by linarith)]
  ring

lemma reflect_start (hg : Segment γ) (he : γ 0 = q)
    (hd : dist (γ 0) (γ 1) = d) (hz : dist z (γ 1) = dist z q + d)
    {w : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hw : dist z q = dist z w + dist q w) (hm : dist q w = t*d)
    (hr : 2*(t*d) < S.r) : S.flip q w = γ t := by
  have ha := LocalFlats.advance hg (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) ht ht.1
  have hb := LocalFlats.advance hg ht (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) ht.2
  rw [hd,he,sub_zero] at ha
  rw [hd] at hb
  refine S.reverse _ _ _ (hm.symm ▸ hr) (ha.trans hm.symm) ?_
  linarith [dist_triangle w q (γ t),dist_triangle z w (γ 1),
    dist_triangle w (γ t) (γ 1),dist_comm w q]

include S in
lemma same_arc (j : Joined X) (hg : Segment γ) (hh : Segment δ)
    (he : γ 0 = q) (he' : δ 0 = q) (hd : dist (γ 0) (γ 1) = d) (hd' : dist (δ 0) (δ 1) = d)
    (hp : 0 < dist z q) (hz : dist z (γ 1) = dist z q + d)
    (hz' : dist z (δ 1) = dist z q + d) :
    Set.EqOn γ δ (Set.Icc (0:ℝ) 1) := by
  obtain ⟨u,hu,-,hr⟩ := scale_step (lt_min (half_pos S.positive) hp) d
  have h₁ := (lt_min_iff.mp hr).1
  have h₂ := (lt_min_iff.mp hr).2
  have h₃ : 0 ≤ d := hd ▸ dist_nonneg
  intro r hR
  refine scaled_induction (P := fun t => γ t = δ t) hu ?_ ?_ r hR
  · intro t ht hl
    have he₁ := mul_le_mul_of_nonneg_right hl h₃
    obtain ⟨a,ha,h₀,ha₁⟩ := j q z
    let b := t*d / dist z q
    have hb : b ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg ht.1 h₃) hp.le,
      (div_le_one hp).mpr (he₁.trans h₂.le)⟩
    have hq : dist q (a b) = t*d := by
      have hv := LocalFlats.advance ha (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) hb hb.1
      rwa [h₀,ha₁,dist_comm q z,sub_zero,show b * dist z q = t*d from div_mul_cancel₀ _ hp.ne'] at hv
    have hw : dist z q = dist z (a b) + dist q (a b) := by
      have hv := ha.between hb (by simp : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) hb.2
      rw [h₀,ha₁] at hv
      linarith [dist_comm z q,dist_comm z (a b)]
    have hr' : 2*(t*d) < S.r := by linarith
    exact (S.reflect_start hg he hd hz ht hw hq hr').symm.trans
      (S.reflect_start hh he' hd' hz' ht hw hq hr')
  intro t ht hl ha hb
  rw [← S.reflect_step hg hu (by rw [hd];linarith [S.positive]) ht hl,
    ← S.reflect_step hh hu (by rw [hd'];linarith [S.positive]) ht hl,ha,hb]

end Symmetries
end
end PolarHeat
