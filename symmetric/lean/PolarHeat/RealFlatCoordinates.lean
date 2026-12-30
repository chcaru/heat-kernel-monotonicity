/-
The flat vectors are diagonal in the matrix coordinates.
-/
import PolarHeat.RealFlatOrthogonality

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow CartanMatrix ThreePlane

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

variable (ht : finrank ℝ T = (3+s)*3)

omit [FiniteDimensional ℝ T] in
lemma core_flat {i j : Fin 3} (h : i ≠ j) (x : F) : ⟪d.core i j,(x:T)⟫ = 0 := by
  have he := M.spin_skew (X i) (f i d.slot) (f j d.slot) (x:T)
  have hg := d.short_dot j i d.slot d.slot
  rw [if_neg (fun e => h e.2.symm)] at hg
  rw [M.spin_flat (d.toThreeAxes.nonzero _) (d.mem i _) x,real_inner_smul_right,
    (mul_eq_zero.mp hg).resolve_left d.pos.ne',mul_zero,zero_add] at he
  rw [core,inner_neg_left,he,neg_zero]

lemma flat_coordinates (x : F) (p : Row s) (i : Fin 3) :
    d.coordinates ht x p i = if p = .inl i then ⟪X i,x⟫ else 0 := by
  rw [d.coordinate]
  rcases p with j|t
  · change r * ⟪d.core j i,(x:T)⟫ = _
    by_cases h : j = i
    · subst j
      rw [if_pos rfl,d.core_diag,rescaled,d.size,coe_smul_of_tower,
        real_inner_smul_left,mul_inv_cancel_left₀ d.pos.ne']
      rfl
    rw [d.core_flat h,mul_zero,if_neg (fun e => h (Sum.inl.inj e))]
  change r * ⟪f i t,(x:T)⟫ = _
  rw [M.root_perp d.flat (d.toThreeAxes.nonzero _) (d.mem i t),mul_zero,if_neg (by simp)]

end ShortBasis

end SymmetricPair
end
end PolarHeat
