/-
Polarization of the transverse square gives the cross terms individually.
-/
import PolarHeat.ShortCentralZero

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

variable [FiniteDimensional ℝ T]

lemma across_self (h : i ≠ j) (t : Fin 2) (hv : v ∈ M.rootSpace (X j)) :
    M.spin (X i) (f i t) (M.spin (X i) (f i t) v) = -v := by
  rw [d.toDoubleAxes.cross_square h (d.mem i t) hv,d.length,neg_one_smul]

lemma across_mate (h : i ≠ j) {t p : Fin 2} (g : t ≠ p) (hv : v ∈ M.rootSpace (X j)) :
    M.spin (X i) (f i t) (M.spin (X i) (f i p) v) = 0 := by
  have ho : ⟪f i t,f i p⟫ = 0 :=
    (mul_eq_zero.mp ((d.dot i t p).trans (if_neg g))).resolve_left d.pos.ne'
  have ht (x : T) : M.spin (X i) (f i t + f i p) x =
      M.spin (X i) (f i t) x + M.spin (X i) (f i p) x :=
    (M.swing (X i) x).map_add _ _
  have he := d.toDoubleAxes.cross_square h
    ((M.rootSpace _).add_mem (d.mem i t) (d.mem i p)) hv
  rw [ht,ht,map_add,map_add,d.across_self h _ hv,d.across_self h _ hv,
    d.commute_on h p t hv,norm_add_sq_real,ho,mul_zero,add_zero,add_mul,d.length,d.length] at he
  apply smul_right_injective T (two_ne_zero (α := ℝ))
  dsimp only
  rw [smul_zero]
  linear_combination (norm := module) he

end ShortSix

end SymmetricPair
end
end PolarHeat
