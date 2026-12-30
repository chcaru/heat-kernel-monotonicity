/-
Integral affine reflections and the generation of translations.
-/
import PolarHeat.FundamentalAlcove

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

/-- Reflection across the integral hyperplane with normal a at height k. -/
def flip (a : V) (k : ℤ) (x : V) := reflect a x + k • corootOf a

lemma flip_formula (a : V) (k : ℤ) (x : V) :
    flip a k x = x - (⟪x,a⟫-k) • corootOf a := by
  rw [flip,reflected,sub_smul,Int.cast_smul_eq_zsmul]
  abel

lemma fixes (ha : a ≠ 0) (k : ℤ) : flip a k x = x ↔ ⟪x,a⟫ = k := by
  have hn : corootOf a ≠ 0 :=
    smul_ne_zero (div_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))) ha
  rw [flip_formula,sub_eq_self,smul_eq_zero,sub_eq_zero,or_iff_left hn]

lemma shortens (ha : a ≠ 0) (hx : 1 < ⟪x,a⟫) : ‖flip a 1 x‖ < ‖x‖ := by
  have hn := norm_pos_iff.mpr ha
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),flip_formula,Int.cast_one,corootOf,
    smul_smul,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs]
  field_simp
  linarith

inductive Generated (R : ι → Factor V) : (V → V) → Prop
  | one : Generated R id
  | step {F : V → V} {a : V} (ha : a ∈ roots R) (k : ℤ) (h : Generated R F) :
      Generated R (flip a k ∘ F)

lemma linear (g : group R) : Generated R g.val := by
  apply group.generate (P := fun U => Generated R U) Generated.one _ g.property
  intro i U _ ih
  have hh : (↑(reflect (R i).a * U) : V → V) = flip (R i).a 0 ∘ U := by
    ext x
    change reflect (R i).a (U x) = flip (R i).a 0 (U x)
    simp [flip]
  rw [hh]
  exact Generated.step ⟨i,.inl rfl⟩ 0 ih

lemma shift {F : V → V} (h : Generated R F) (hy : RootSum (both R) y) :
    Generated R (fun x => F x + y) := by
  induction hy with
  | empty => simpa
  | @step v w hv _ _ ih =>
    obtain ⟨a,ha,rfl⟩ : ∃ a ∈ roots R, v = corootOf a := by
      obtain ⟨i,rfl|rfl⟩ := hv
      · exact ⟨_,⟨i,Or.inl rfl⟩,rfl⟩
      exact ⟨_,⟨i,Or.inr rfl⟩,by simp [corootOf]⟩
    convert Generated.step ha 1 (Generated.step ha 0 ih) using 1
    ext x
    simp [flip,reflect,Mirror.linear,add_comm,add_assoc,add_left_comm]

end Alcove

end
end PolarHeat.Harmonic
