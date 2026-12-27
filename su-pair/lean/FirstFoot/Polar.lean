/-
A positive radius and an unwrapped angle of the characteristic function.
-/
import FirstFoot.Transforms
import FirstFoot.MomentSize

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

structure Polar (p : IntegerLaw) (θ r a : ℝ) : Prop where
  pos : 0 < r
  re : p.evenPart θ = r*cos a
  im : p.oddPart θ = r*sin a

def Faces (p : IntegerLaw) (θ a : ℝ) := ∃ r, p.Polar θ r a

variable {p q : IntegerLaw} {θ r s a b : ℝ}

theorem Polar.point (θ : ℝ) : IntegerLaw.point.Polar θ 1 0 :=
  ⟨one_pos,by simp [even_point],by simp [odd_point]⟩

theorem Polar.plus (hp : p.Polar θ r a) (hq : q.Polar θ s b) :
    (p.plus q).Polar θ (r*s) (a+b) := by
  refine ⟨mul_pos hp.pos hq.pos,?_,?_⟩
  · rw [even_plus,hp.re,hp.im,hq.re,hq.im,cos_add]
    ring
  rw [odd_plus,hp.re,hp.im,hq.re,hq.im,sin_add]
  ring

theorem Polar.flip (h : p.Polar θ r a) : p.flip.Polar θ r (-a) :=
  ⟨h.pos,by rw [even_flip,h.re,cos_neg],by rw [odd_flip,h.im,sin_neg,mul_neg]⟩

theorem Faces.plus (hp : p.Faces θ a) (hq : q.Faces θ b) :
    (p.plus q).Faces θ (a+b) := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨s,hs⟩ := hq
  exact ⟨_,hr.plus hs⟩

theorem Faces.flip (hp : p.Faces θ a) : p.flip.Faces θ (-a) := by
  obtain ⟨r,hr⟩ := hp
  exact ⟨r,hr.flip⟩

theorem Faces.negative (hp : p.Faces θ a) (h : sin a < 0) : p.oddPart θ < 0 := by
  obtain ⟨r,hr⟩ := hp
  rw [hr.im]
  exact mul_neg_of_pos_of_neg hr.pos h

theorem Polar.radius_le (hp : p.Polar θ r a) : r ≤ 1 := by
  have he := ((p.cosine θ).mul_right (cos a)).add ((p.sine θ).mul_right (sin a))
  rw [hp.re,hp.im,show r*cos a*cos a+r*sin a*sin a = r
    by linear_combination r * (sin_sq_add_cos_sq a)] at he
  refine hasSum_le ?_ he p.probability
  intro j
  have h := mul_le_of_le_one_right (p.positive j) (cos_le_one (j*θ-a))
  rw [cos_sub] at h
  linarith only [h]

theorem Polar.loss (hp : p.Polar θ r a) : 1-r ≤ 2*p.size := by
  have he : p.evenPart θ ≤ r := by
    rw [hp.re]
    exact mul_le_of_le_one_right hp.pos.le (cos_le_one _)
  refine (sub_le_sub_left he _).trans ?_
  refine hasSum_le ?_ (p.probability.sub (p.cosine θ)) (p.size_sum.mul_left 2)
  intro j
  by_cases hj : j = 0
  · simp [hj]
  have hm : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| by rw [le_abs]; omega)
  linarith only [mul_le_mul_of_nonneg_right hm (p.positive j),
    mul_le_mul_of_nonneg_left (neg_one_le_cos (j*θ)) (p.positive j)]

end IntegerLaw

end
end HeatKernel.FirstFoot
