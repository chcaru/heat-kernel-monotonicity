/-
Two independent integer laws conditioned to have total zero.
-/
import FirstFoot.Restricted
import FirstFoot.Reference

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable (p q : IntegerLaw)

def shift (d : ℤ) : IntegerLaw where
  mass j := p.mass (j-d)
  positive j := p.positive _
  probability := (Equiv.subRight d).hasSum_iff.mpr p.probability
  integrable := by
    have h := p.integrable.add (p.probability.summable.mul_left (d:ℝ))
    refine ((Equiv.subRight d).summable_iff.mpr h).congr fun j => ?_
    simp only [Function.comp_apply,Equiv.subRight_apply,Int.cast_sub]
    ring

theorem mean_shift (d : ℤ) : (p.shift d).mean = p.mean+d := by
  have hs := p.integrable.hasSum.add (p.probability.mul_left (d:ℝ))
  rw [mul_one] at hs
  refine (p.shift d).integrable.hasSum.unique
    (((Equiv.subRight d).hasSum_iff.mpr hs).congr_fun fun j => ?_)
  simp only [shift,Function.comp_apply,Equiv.subRight_apply,Int.cast_sub]
  ring

def hit := (p.plus q).mass 0

theorem hit_pos (hp : 0 < p.mass 0) (hq : 0 < q.mass 0) : 0 < p.hit q := zero_plus hp hq

theorem hit_sum : HasSum (fun i => p.mass i * q.mass (-i)) (p.hit q) := by
  simpa only [zero_sub,hit] using p.plus_sum q 0

def givenZero (hh : 0 < p.hit q) : IntegerLaw where
  mass j := p.mass j * q.mass (-j) / p.hit q
  positive j := div_nonneg (mul_nonneg (p.positive _) (q.positive _)) hh.le
  probability := by
    have h := (p.hit_sum q).div_const (p.hit q)
    rwa [div_self hh.ne'] at h
  integrable := by
    refine ((p.restricted_sum q).summable.div_const (p.hit q)).congr fun i => ?_
    unfold labelMass
    ring

theorem mean_given (hh : 0 < p.hit q) :
    (p.givenZero q hh).mean = p.restricted q / p.hit q := by
  refine (p.givenZero q hh).integrable.hasSum.unique
    (((p.restricted_sum q).div_const (p.hit q)).congr_fun fun j => ?_)
  simp only [givenZero,labelMass]
  ring

theorem given_negative {p q : IntegerLaw} (h : 0 < p.hit q) (hq : q.Reference)
    (hp : ∀ θ ∈ Set.Ioo 0 π, p.oddPart θ < 0) : (p.givenZero q h).mean < 0 := by
  rw [mean_given]
  exact div_neg_of_neg_of_pos (hq.negative hp) h

theorem restricted_flip : q.restricted p = -p.restricted q := by
  refine (q.restricted_sum p).unique
    (((Equiv.neg ℤ).hasSum_iff.mpr (p.restricted_sum q)).neg.congr_fun fun j => ?_)
  simp [labelMass]
  ring

theorem given_positive {p q : IntegerLaw} (h : 0 < p.hit q) (hp : p.Reference)
    (hq : ∀ θ ∈ Set.Ioo 0 π, q.oddPart θ < 0) : 0 < (p.givenZero q h).mean := by
  rw [mean_given,restricted_flip]
  exact div_pos (neg_pos.mpr (hp.negative hq)) h

end IntegerLaw

end
end HeatKernel.FirstFoot
