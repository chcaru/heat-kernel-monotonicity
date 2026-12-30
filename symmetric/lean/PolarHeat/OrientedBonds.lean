/-
Recover the two Cartan integers and their orientation from a weighted edge.
-/
import PolarHeat.NumberedDiagram

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

/-- The second root is at the short end when the parameter is greater than one. -/
def Bond (a b : V) (t : ℝ) : Prop := height a b = -1 ∧ height b a = -t

theorem link_zero (ha : a ≠ 0) (hb : b ≠ 0) (he : link a b = 0) : ⟪a,b⟫ = 0 := by
  have h := (div_eq_zero_iff.mp he).resolve_right
    (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb))
  linarith

theorem Bond.flip (e : Bond a b 1) : Bond b a 1 := e.symm

theorem Bond.metric {t : ℝ} (e : Bond a b t) (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * ⟪a,b⟫ = -‖a‖^2 ∧ ‖a‖^2 = t * ‖b‖^2 := by
  obtain ⟨e₁,e₂⟩ := e
  rw [height_eq,div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)),real_inner_comm a] at e₁
  rw [height_eq,div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))] at e₂
  constructor <;> linarith

theorem System.ints (h : System R) (ha : a ∈ roots R) (hb : b ∈ roots R) (he : 0 < link a b) :
    ∃ i : ℕ, 0 < i ∧ height a b = -i := by
  obtain ⟨m,hm⟩ := h.integral _ ha _ hb
  have ht : height a b < 0 := by
    rw [height_eq,real_inner_comm a]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos
      ((link_pos (h.ne ha) (h.ne hb)).mp he)) (pow_pos (norm_pos_iff.mpr (h.ne ha)) _)
  have hm' : m < 0 := by rw [hm] at ht;exact_mod_cast ht
  refine ⟨(-m).toNat,by omega,?_⟩
  rw [hm,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg]

theorem System.bond (h : System R) (ha : a ∈ roots R) (hb : b ∈ roots R)
    {t : ℕ} (he : 0 < link a b) (hs : link a b ^ 2 = t) (ht : t ≤ 3) :
    Bond a b t ∨ Bond b a t := by
  obtain ⟨i,hi,ei⟩ := h.ints ha hb he
  obtain ⟨j,hj,ej⟩ := h.ints hb ha (by rwa [link_sym])
  rw [link_sq,ei,ej,neg_mul_neg] at hs
  have eh : i*j = t := by exact_mod_cast hs
  by_cases hu : i = 1
  · subst i
    simp only [one_mul] at eh
    subst j
    exact Or.inl ⟨by simpa using ei,ej⟩
  have hj' : j = 1 := by
    by_contra hv
    have := Nat.mul_le_mul (show 2 ≤ i by omega) (show 2 ≤ j by omega)
    omega
  subst j
  simp only [mul_one] at eh
  subst i
  exact Or.inr ⟨by simpa using ej,ei⟩

end
end PolarHeat.Dynkin
