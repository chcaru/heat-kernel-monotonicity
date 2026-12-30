/-
Normalized off-diagonal weights have integral squares.
-/
import PolarHeat.PositiveHeights

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

/-- The diagonal convention absorbs the diagonal term in the strict weighted inequality. -/
structure Graph (A : Type) [Fintype A] where
  w : A → A → ℝ
  d : A → ℝ
  sym : ∀ x y, w x y = w y x
  diag : ∀ x, w x x = -2
  nonneg : ∀ {x y}, x ≠ y → 0 ≤ w x y
  whole : ∀ {x y}, 0 < w x y → ∃ n : ℕ, w x y ^ 2 = n
  pos : ∀ x, 0 < d x
  bound : ∀ x, ∑ y, w x y * d y < 0
  joined : ∀ P : A → Prop, (∃ x, P x) →
    (∀ x, P x → ∀ y, 0 < w x y → P y) → ∀ x, P x

end
end PolarHeat.Dynkin

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

def link (a b : V) : ℝ := -2 * ⟪a,b⟫ / (‖a‖*‖b‖)

theorem link_sym (a b : V) : link a b = link b a := by
  rw [link,link,real_inner_comm,mul_comm ‖a‖]

theorem link_self (ha : a ≠ 0) : link a a = -2 := by
  rw [link,real_inner_self_eq_norm_sq]
  have := norm_ne_zero_iff.mpr ha
  field_simp

theorem link_sq (a b : V) : link a b ^ 2 = height a b * height b a := by
  rw [link,height_eq,height_eq,real_inner_comm a b]
  simp only [div_pow,mul_pow,div_mul_div_comm]
  congr 1; ring

theorem link_pos (ha : a ≠ 0) (hb : b ≠ 0) : 0 < link a b ↔ ⟪a,b⟫ < 0 := by
  rw [link,lt_div_iff₀ (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))]
  constructor <;> intro e <;> linarith

theorem System.whole (h : System R) (ha : a ∈ roots R) (hb : b ∈ roots R) (hp : 0 < link a b) :
    ∃ n : ℕ, link a b ^ 2 = n := by
  obtain ⟨n,hn⟩ := h.integral _ ha _ hb
  obtain ⟨m,hm⟩ := h.integral _ hb _ ha
  have he := link_sq a b
  rw [hn,hm,← Int.cast_mul] at he
  have h0 : 0 ≤ n*m := by exact_mod_cast (show 0 ≤ ((n*m:ℤ):ℝ) by rw [← he];exact (pow_pos hp _).le)
  exact ⟨(n*m).toNat,he.trans (by rw [← Int.cast_natCast,Int.toNat_of_nonneg h0])⟩

end
end PolarHeat.Dynkin
