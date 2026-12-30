/-
A prolongation singles out the arc and every point giving equality in the triangle inequality.
-/
import PolarHeat.CommonContinuation

open Filter Metric
open scoped Topology

namespace PolarHeat
noncomputable section

variable {X : Type} [MetricSpace X] {γ δ : ℝ → X} {p q z : X} {u d : ℝ}

namespace Symmetries
variable (S : Symmetries X)

lemma terminal (hg : Segment γ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Segment (fun t => γ (1-t*u)) ∧
    dist (γ (1-0*u)) (γ (1-1*u)) = u * dist (γ 0) (γ 1) := by
  have hi (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 1-t*u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (mul_le_one₀ ht.2 hu.1 hu.2),sub_le_self _ (mul_nonneg ht.1 hu.1)⟩
  have hd : dist (γ (1-0*u)) (γ (1-1*u)) = u * dist (γ 0) (γ 1) := by
    rw [hg _ (hi 0 (by simp)) _ (hi 1 (by simp)),
      show 1-0*u-(1-1*u) = u by ring,abs_of_nonneg hu.1]
  refine ⟨?_,hd⟩
  intro a ha b hb
  rw [hd,hg _ (hi a ha) _ (hi b hb),show 1-a*u-(1-b*u) = -((a-b)*u) by ring,
    abs_neg,abs_mul,abs_of_nonneg hu.1,mul_assoc]

include S in
theorem unique_arc (j : Joined X) (hg : Segment γ) (hh : Segment δ)
    (he : γ 0 = δ 0) (he' : γ 1 = δ 1) (hp : 0 < dist z (γ 1))
    (hz : dist z (γ 0) = dist z (γ 1) + dist (γ 0) (γ 1)) :
    Set.EqOn γ δ (Set.Icc (0:ℝ) 1) := by
  have eq := S.same_arc j (terminal hg (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)).1
    (terminal hh (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)).1
    (d := dist (γ 0) (γ 1)) (by simp) (by simp [he'])
    (by simp [dist_comm]) (by simp [he,he',dist_comm]) hp (by simpa using hz)
    (by simpa [he] using hz)
  intro r hr
  simpa using eq (show 1-r ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hr.2],by linarith [hr.1]⟩)

include S in
lemma inside (j : Joined X) (hg : Segment γ) (hp : 0 < dist z (γ 1))
    (hz : dist z (γ 0) = dist z (γ 1) + dist (γ 0) (γ 1))
    (hy : dist (γ 0) p + dist (γ 1) p = dist (γ 0) (γ 1)) :
    p ∈ γ '' Set.Icc (0:ℝ) 1 := by
  by_cases hd : dist (γ 0) (γ 1) = 0
  · exact ⟨0,by simp,dist_eq_zero.mp (by linarith [dist_nonneg (x := γ 0) (y := p),dist_nonneg (x := γ 1) (y := p)])⟩
  have hd' := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
  let c := dist (γ 1) p / dist (γ 0) (γ 1)
  have hc : c ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg dist_nonneg hd'.le,
    (div_le_one hd').mpr (by linarith [dist_nonneg (x := γ 0) (y := p)])⟩
  obtain ⟨δ,hδ,hq,hy'⟩ := j (γ 1) p
  obtain ⟨hr,hr'⟩ := terminal hg hc
  rw [show c * dist (γ 0) (γ 1) = dist (γ 1) p from div_mul_cancel₀ _ hd] at hr'
  have he := hg.between (show 1-1*c ∈ Set.Icc (0:ℝ) 1 from
    ⟨by linarith [hc.2],by linarith [hc.1]⟩) (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
    (by linarith [hc.1])
  have hu := hr'
  rw [zero_mul,sub_zero] at hu
  have eq := S.same_arc j hr hδ (by simp) hq hr' (by rw [hq,hy']) hp
    (by linarith [dist_triangle z (γ 1) (γ (1-1*c)),dist_triangle z (γ (1-1*c)) (γ 0),
      dist_comm (γ 0) (γ (1-1*c)),dist_comm (γ 1) (γ (1-1*c))])
    (by rw [hy'];linarith [dist_triangle z (γ 1) p,dist_triangle z p (γ 0),dist_comm p (γ 0)])
  exact ⟨1-1*c,⟨by linarith [hc.2],by linarith [hc.1]⟩,
    (eq (by simp : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).trans hy'⟩

end Symmetries
end
end PolarHeat
