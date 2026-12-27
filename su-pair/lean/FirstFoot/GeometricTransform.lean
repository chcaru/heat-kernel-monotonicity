/-
The geometric transform via its one-step recursion.
-/
import FirstFoot.Geometric
import FirstFoot.Transforms

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {a θ : ℝ}

theorem geo_step (a : ℝ) (i : ℤ) :
    geoMass a i = (if i = 0 then 1-a else 0) + a * geoMass a (i-1) := by
  rcases lt_trichotomy i 0 with h|h|h
  · rw [geoMass,geoMass,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    ring
  · subst i
    norm_num [geoMass]
  rw [geoMass,geoMass,if_pos (by omega),if_neg (by omega),if_pos (by omega),
    show i.toNat = (i-1).toNat+1 by omega,pow_succ]
  ring

theorem recurrence (ha : a ∈ Set.Ioo 0 1) {w : ℤ → ℝ} {x y : ℝ}
    (h : HasSum (fun i => (geom ha).mass i*w i) x)
    (h' : HasSum (fun i => (geom ha).mass i*w (i+1)) y) :
    x = (1-a)*w 0+a*y := by
  have hs := (Equiv.subRight (1:ℤ)).hasSum_iff.mpr h'
  refine h.unique (((hasSum_ite_eq (0:ℤ) ((1-a)*w 0)).add (hs.mul_left a)).congr_fun fun i => ?_)
  simp only [Function.comp_apply,Equiv.subRight_apply,sub_add_cancel,geom]
  rw [geo_step a i]
  split
  next he => rw [he]; ring
  ring

def geoDen (a θ : ℝ) := 1-2*a*cos θ+a^2

theorem geoDen_pos (ha : a ∈ Set.Ioo 0 1) (θ : ℝ) : 0 < geoDen a θ := by
  unfold geoDen
  linarith only [sq_pos_of_pos (sub_pos.mpr ha.2),mul_le_mul_of_nonneg_left (cos_le_one θ) ha.1.le]

theorem geo_eq (ha : a ∈ Set.Ioo 0 1) (θ : ℝ) :
    (geom ha).evenPart θ = (1-a)*(1-a*cos θ)/geoDen a θ ∧
    (geom ha).oddPart θ = (1-a)*(a*sin θ)/geoDen a θ := by
  let p := geom ha
  have hc := p.cosine θ
  have hs := p.sine θ
  have he := recurrence ha (w := fun i : ℤ => cos (i*θ)) hc
    (x := p.evenPart θ) (y := p.evenPart θ*cos θ-p.oddPart θ*sin θ)
    (by
      refine ((hc.mul_right (cos θ)).sub (hs.mul_right (sin θ))).congr_fun fun j => ?_
      rw [Int.cast_add,Int.cast_one,add_mul,one_mul,cos_add]
      unfold p
      ring)
  have ho := recurrence ha (w := fun i : ℤ => sin (i*θ)) hs
    (x := p.oddPart θ) (y := p.oddPart θ*cos θ+p.evenPart θ*sin θ)
    (by
      refine ((hs.mul_right (cos θ)).add (hc.mul_right (sin θ))).congr_fun fun j => ?_
      rw [Int.cast_add,Int.cast_one,add_mul,one_mul,sin_add]
      unfold p
      ring)
  simp only [Int.cast_zero,zero_mul,cos_zero,sin_zero,mul_zero,mul_one,zero_add] at he ho
  unfold p at he ho
  constructor <;> rw [eq_div_iff (geoDen_pos ha θ).ne',geoDen]
  · linear_combination (1-a*cos θ)*he - a*sin θ*ho -
      a^2*(geom ha).evenPart θ * (sin_sq_add_cos_sq θ)
  linear_combination a*sin θ*he + (1-a*cos θ)*ho -
    a^2*(geom ha).oddPart θ * (sin_sq_add_cos_sq θ)

end IntegerLaw

end
end HeatKernel.FirstFoot
