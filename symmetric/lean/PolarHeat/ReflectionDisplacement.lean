/-
A nonzero displacement in one direction between equal-norm vectors is a reflection.
-/
import PolarHeat.IntegralNormal
import PolarHeat.RootLattices

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

theorem inline_diff {a x y : T} {t : ℝ} {n : ℤ} (ha : a ≠ 0)
    (he : y-x = t • a) (hxy : y ≠ x) (hh : ‖y‖ = ‖x‖) (hn : ⟪a,x⟫ = n) :
    y-x = (-n) • corootOf a := by
  have ht : t ≠ 0 := fun e => hxy (sub_eq_zero.mp (he.trans (by rw [e,zero_smul])))
  have hh' := congrArg (fun z : ℝ => z^2) hh
  rw [show y = t • a + x from sub_eq_iff_eq_add.mp he,norm_add_sq_real,
    real_inner_smul_left,hn,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh'
  rw [he,corootOf,← Int.cast_smul_eq_zsmul ℝ,smul_smul,Int.cast_neg]
  congr 1
  have hne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  field_simp
  apply mul_left_cancel₀ ht
  nlinarith

theorem proportional [FiniteDimensional ℝ T] {W : Submodule ℝ T}
    (hd : finrank ℝ W ≤ 1) (hv : v ∈ W) (hn : v ≠ 0) (hw : w ∈ W) :
    ∃ t : ℝ, w = t • v := by
  let x : W := ⟨v,hv⟩
  have hx : x ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hp : 0 < finrank ℝ W := finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩
  have he := (finrank_eq_one_iff_of_nonzero (K := ℝ) x hx).mp (le_antisymm hd hp)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (show (⟨w,hw⟩:W) ∈ ℝ ∙ x by rw [he]; trivial)
  exact ⟨t,congrArg Subtype.val ht.symm⟩
end SymmetricPair
end
end PolarHeat
