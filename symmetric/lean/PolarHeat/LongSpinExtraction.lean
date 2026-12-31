/-
Evaluate the Jacobi map on a long-root summand by its short-root component.
-/
import PolarHeat.ShortCrossProduct

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortSix
variable {M} {f : Fin 3 → Fin 2 → T} (d : M.ShortSix X r f)
include d

lemma dual_other (h : i ≠ j) : ⟪X j,rescaled (X i)⟫ = 0 := by
  rw [rescaled,real_inner_smul_right,d.ortho h.symm,mul_zero]

lemma long_jac (ha : ‖a‖^2 = 2*r) (hi : ⟪a,X i⟫ = r)
    (hw : w ∈ M.rootSpace a) (v : T) :
    M.jac v (rescaled (X i)) w = M.spin a w v := by
  have ne : a ≠ 0 := by intro e;rw [e,norm_zero] at ha;linarith [d.pos]
  have he : ⟪a,rescaled (X i)⟫ = 1 := by
    rw [rescaled,real_inner_smul_right,d.size,hi,inv_mul_cancel₀ d.pos.ne']
  change M.ad ⁅M.P (rescaled (X i):T),M.P w⁆ v = _
  rw [M.flat_gen ne hw,he,one_smul]
  rfl

lemma long_short (ha : ‖a‖^2 = 2*r) (hi : ⟪a,X i⟫ = r)
    (hw : w ∈ M.rootSpace a) (hv : v ∈ M.rootSpace (X i)) :
    M.jac v (rescaled (X i)) w = M.spin (X i) v w := by
  rw [d.long_jac ha hi hw]
  have ne : a ≠ 0 := by intro e;rw [e,norm_zero] at ha;linarith [d.pos]
  apply M.spin_swap ne (d.toDoubleAxes.nonzero _) hw hv
  apply d.gap
  rw [norm_add_sq_real,d.size,ha,hi]
  linarith [d.pos]

lemma long_third (ha : ‖a‖^2 = 2*r) (hi : ⟪a,X i⟫ = r) (hk : ⟪a,X k⟫ = 0)
    (hw : w ∈ M.rootSpace a) (hv : v ∈ M.rootSpace (X k)) :
    M.jac v (rescaled (X i)) w = 0 := by
  rw [d.long_jac ha hi hw]
  have ne : a ≠ 0 := by intro e;rw [e,norm_zero] at ha;linarith [d.pos]
  apply M.spin_vanish ne (d.toDoubleAxes.nonzero _) hw hv
  · apply d.gap
    rw [norm_add_sq_real,d.size,ha,hk]
    linarith [d.pos]
  · apply d.gap
    rw [norm_sub_sq_real,d.size,ha,hk]
    linarith [d.pos]

end ShortSix

end SymmetricPair
end
end PolarHeat
