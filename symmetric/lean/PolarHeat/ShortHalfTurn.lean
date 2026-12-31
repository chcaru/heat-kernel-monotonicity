/-
The half turn negates its own short direction and every transverse short vector but fixes its orthogonal mate.
-/
import PolarHeat.SixAxisSpin
import PolarHeat.OscillatorHalfTurn
import PolarHeat.StabilizerDerivation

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

open Real

def half (M : SymmetricPair T H) (X : Fin 3 → F) (f : Fin 3 → Fin 2 → T)
    (i : Fin 3) (t : Fin 2) := flow (M.gen (X i) (f i t)) π

omit d in
lemma half_mem (i : Fin 3) (t : Fin 2) : half M X f i t ∈ M.K := M.K_path (M.gen_mem ..) _

lemma half_self (i : Fin 3) (t : Fin 2) : M.action (half M X f i t) (f i t) = -f i t := by
  unfold half
  rw [← div_one π]
  apply M.action_reverse (M.gen_mem ..) one_pos
  change M.spin _ _ (M.spin _ _ _) = _
  rw [d.spin_self,map_neg,d.spin_axis,one_pow,neg_one_smul]

lemma half_orthogonal (i : Fin 3) {t p : Fin 2} (h : t ≠ p) :
    M.action (half M X f i t) (f i p) = f i p := by
  have he := M.ad_commute (M.gen_mem _ _) (d.spin_orthogonal i h)
  rw [Ring.lie_def,sub_eq_zero] at he
  have hc : Commute (M.gen (X i) (f i t)) (M.P (f i p)) := he
  apply M.inj
  rw [M.P_action (half_mem i t)]
  exact M.conj_fixed (half_mem i t).1 ((hc.smul_left π).exp_left)

lemma half_other [FiniteDimensional ℝ T] (h : i ≠ j) (t : Fin 2)
    (hv : v ∈ M.rootSpace (X j)) : M.action (half M X f i t) v = -v := by
  unfold half
  rw [← div_one π]
  apply M.action_reverse (M.gen_mem ..) one_pos
  change M.spin _ _ (M.spin _ _ _) = _
  rw [d.toDoubleAxes.cross_square h (d.mem i t) hv,d.length,one_pow]

end ShortSix

end SymmetricPair
end
end PolarHeat
