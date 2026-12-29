/-
The exact minimum and all possible supports on the even lattice.
-/
import PolarHeat.EvenDispersion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic


def spinor (r : ℝ) (f : Fin (n+1) → V) :=
  (1/2:ℝ) • ∑ i,rescale r (f i)

lemma Chart.spin_value (h : Chart r f) (i) : ⟪spinor r f, f i⟫ = 1/2 := by
  simp [spinor,real_inner_smul_left,sum_inner,h.dual]

def minimum (n : ℕ) (r m s : ℝ) := min (vectorPrice n m s) (halfPrice n m s)/r

namespace Weights
variable (h : Weights r m s f R)
include h

lemma vector (i) : integerOn (even f) (rescale r (f i)) ∧ rescale r (f i) ≠ 0 ∧
    r*energy R (rescale r (f i)) = vectorPrice n m s := by
  refine ⟨fun _ hz => h.cube_entry (even_le f hz) i,?_,?_⟩
  · intro he
    have hh := h.dual i i
    simp [he] at hh
  rw [h.formula,← price_unit i]
  congr 1
  ext1 j
  rw [magnitude,h.dual,unit];split <;> norm_num

lemma half_weight : integerOn (even f) (spinor r f) ∧ spinor r f ≠ 0 ∧
    r*energy R (spinor r f) = halfPrice n m s := by
  refine ⟨fun _ hz => TypeA.integral_span ?_ hz,?_,?_⟩
  · rintro _ ⟨i,j,rfl⟩
    exact ⟨1,by rw [inner_add_right,h.spin_value,h.spin_value];norm_num⟩
  · intro he
    have hh := h.spin_value 0
    simp [he] at hh
  rw [h.formula,← price_half]
  congr 1
  ext1 j
  rw [magnitude,h.spin_value,abs_of_pos (by norm_num)]

lemma bound (hx : integerOn (even f) x) (hn : x ≠ 0) :
    minimum n r m s ≤ energy R x ∧ (energy R x = minimum n r m s →
    (vectorPrice n m s ≤ halfPrice n m s ∧
      ∃ i, x = rescale r (f i) ∨ x = -rescale r (f i)) ∨
    (halfPrice n m s ≤ vectorPrice n m s ∧ ∀ i, magnitude f x i = 1/2)) := by
  have hd : r * minimum n r m s = min (vectorPrice n m s) (halfPrice n m s) :=
    mul_div_cancel₀ _ h.positive.ne'
  rw [← mul_le_mul_iff_right₀ h.positive,← mul_right_inj' h.positive.ne',hd,h.formula]
  rcases h.compare hx hn with ⟨i,hi⟩|hi
  · obtain ⟨ha,hb⟩ := price_mono h.middle h.short (by intro j;unfold unit;split <;> norm_num) hi
    rw [price_unit] at ha hb
    refine ⟨(min_le_left ..).trans ha,fun he => Or.inl ⟨ha.trans (he.trans_le (min_le_right ..)),i,?_⟩⟩
    exact h.unit_of (hb (ha.antisymm (he.trans_le (min_le_left ..)))).symm
  obtain ⟨ha,hb⟩ := price_mono h.middle h.short (by intro j; norm_num) hi
  rw [price_half] at ha hb
  refine ⟨(min_le_right ..).trans ha,fun he => Or.inr ⟨ha.trans (he.trans_le (min_le_left ..)),?_⟩⟩
  exact fun i => congrFun (hb (ha.antisymm (he.trans_le (min_le_right ..)))).symm i

lemma attained : Attained (even f) R (minimum n r m s) := by
  refine ⟨fun _ hx hn => (h.bound hx hn).1,?_⟩
  rcases le_total (vectorPrice n m s) (halfPrice n m s) with h₁|h₁
  · obtain ⟨hi,h₀,he⟩ := h.vector 0
    refine ⟨_,hi,h₀,?_⟩
    rw [minimum,min_eq_left h₁,← he,mul_div_cancel_left₀ _ h.positive.ne']
  obtain ⟨hi,h₀,he⟩ := h.half_weight
  refine ⟨_,hi,h₀,?_⟩
  rw [minimum,min_eq_right h₁,← he,mul_div_cancel_left₀ _ h.positive.ne']

end Weights
end
end PolarHeat.ClassicalType
