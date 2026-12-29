/-
Recover all three axis and six pair tests from the positive mass identity.
-/
import PolarHeat.RankThreeDrift

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


structure Safe (x y z : ℝ) : Prop where
  a : sin x ≠ 0
  b : sin y ≠ 0
  c : sin z ≠ 0
  ab : sin (x-y) ≠ 0 ∧ sin (x+y) ≠ 0
  ac : sin (x-z) ≠ 0 ∧ sin (x+z) ≠ 0
  bc : sin (y-z) ≠ 0 ∧ sin (y+z) ≠ 0

open RootTest

omit [FiniteDimensional ℝ V] in
lemma Polar.support (q : Polar r m s a b c R) {P : V → Prop}
    (he : ∀ u, P (-u) ↔ P u) (h : ∀ i, P (R i).a) :
    P a ∧ P b ∧ P c ∧ (P (a-b) ∧ P (a+b)) ∧ (P (a-c) ∧ P (a+c)) ∧
      (P (b-c) ∧ P (b+c)) := by
  have hg : Function.Even (miss P) := by intro u;unfold miss;split_ifs <;> grind
  have hz : mass R (miss P) = 0 := sum_eq_zero fun i _ => by simp [h]
  rw [q.measure _ hg,pair,pair,pair] at hz
  have ha := q.short
  have hb := q.middle
  have hp (u v) := add_nonneg (ge P u) (ge P v)
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (add_nonneg (hp a b) (ge P c)))
    (mul_nonneg hb.le (add_nonneg (add_nonneg (hp _ _) (hp _ _)) (hp _ _))),
    mul_eq_zero,mul_eq_zero,or_iff_right ha.ne',or_iff_right hb.ne',
    add_eq_zero_iff_of_nonneg (hp a b) (ge P c),
    add_eq_zero_iff_of_nonneg (add_nonneg (hp _ _) (hp _ _)) (hp _ _),
    add_eq_zero_iff_of_nonneg (hp _ _) (hp _ _)] at hz
  simp only [add_eq_zero_iff_of_nonneg (ge P _) (ge P _),zero_iff] at hz
  exact ⟨hz.1.1.1,hz.1.1.2,hz.1.2,hz.2.1.1,hz.2.1.2,hz.2.2⟩

omit [FiniteDimensional ℝ V] in
lemma Polar.safe (q : Polar r m s a b c R) (hx : Free R x) :
    Safe (angle a x) (angle b x) (angle c x) := by
  have hh := q.support (P := fun u => sin (angle u x) ≠ 0)
    (fun u => by simp [angle]) (fun i => hx i)
  simp only [angle,inner_sub_left,inner_add_left,mul_add,mul_sub] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
end
end PolarHeat.ClassicalType.Band
