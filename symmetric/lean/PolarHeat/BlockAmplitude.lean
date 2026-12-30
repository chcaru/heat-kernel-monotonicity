/-
Evaluation by grouping the three blocks, and strict positivity of the real amplitude.
-/
import PolarHeat.BlockCell

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

def amplitude (n d k : ℕ) := (n:ℝ) - 2*k - 2*k*cos (π*p d)

lemma before_sum (hl : l ≤ n) (z : ℂ) :
    (∑ i : Fin n, if i.val < l then z else 0) = (l:ℂ)*z := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((first n l).card:ℂ) * z = _
  rw [size hl]

variable (g : Sizes n d k)
include g

lemma Sizes.total (f : ℝ → ℂ) :
    (∑ i : Fin n, f (values d k i + p d)) =
      (k:ℂ) * (f (p d+b d) + f (b d)) + ((n:ℂ)-2*k)*f 0 := by
  have hh (i : Fin n) :
      f (values d k i+p d) = (if i.val < k then f (p d + b d) - f (b d) else 0) +
        (if i.val < 2*k then f (b d) - f 0 else 0) + f 0 := by
    rw [values,sub_add_cancel]
    split_ifs <;> first | omega | simp
  have hn := g.lower
  simp only [hh,sum_add_distrib,before_sum (show k ≤ n by omega),
    before_sum (show 2*k ≤ n by omega),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma Sizes.positive_amp : 0 < amplitude n d k := by
  have ha : 0 < π*p d := mul_pos pi_pos g.small.1
  have hb : π*p d ≤ π := by nlinarith [g.small.2,pi_pos]
  have hc := strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 π by simp [pi_pos.le]) ⟨ha.le,hb⟩ ha
  rw [cos_zero] at hc
  have ht : 4*(k:ℝ) ≤ n := by exact_mod_cast g.lower
  have hk : 0 < (k:ℝ) := by exact_mod_cast g.positive
  unfold amplitude
  nlinarith

end Blocks
end
end PolarHeat.TypeA
