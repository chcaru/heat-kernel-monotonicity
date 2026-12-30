/-
A simultaneous bracket-invariant space is invariant under paired conjugation.
-/
import PolarHeat.AdjointComparison

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

lemma integrate_both [FiniteDimensional ℝ T] (a : T →L[ℝ] T)
    (p : T →L[ℝ] Op H) (q : T →L[ℝ] Op G)
    (A : Op H) (B : Op G) (h : ∀ v, p (a v) = ⁅A,p v⁆) (g : ∀ v, q (a v) = ⁅B,q v⁆)
    (x : T) (t : ℝ) : ∃ y, flow A t * p x * flow A (-t) = p y ∧
      flow B t * q x * flow B (-t) = q y :=
  ⟨_,integrate a p A h x t,integrate a q B g x t⟩

set_option maxHeartbeats 600000 in
theorem stable_flow (W : Submodule ℝ (Op H × Op G)) (A : Op H) (B : Op G)
    (h : ∀ Z ∈ W, (⁅A,Z.1⁆,⁅B,Z.2⁆) ∈ W) (X : Op H) (Y : Op G) (hx : (X,Y) ∈ W)
    (t : ℝ) : (flow A t * X * flow A (-t),flow B t * Y * flow B (-t)) ∈ W := by
  let a : W →L[ℝ] W := LinearMap.toContinuousLinearMap {
    toFun := fun Z => ⟨_,h _ Z.property⟩
    map_add' := fun x y => by
      apply Subtype.ext
      apply Prod.ext <;> exact Bracket.add_right _ _ _
    map_smul' := fun r x => by
      apply Subtype.ext
      apply Prod.ext <;> exact Bracket.smul_right _ _ _ }
  let p := (ContinuousLinearMap.fst ℝ (Op H) (Op G)).comp W.subtypeL
  let q := (ContinuousLinearMap.snd ℝ (Op H) (Op G)).comp W.subtypeL
  let z : W := ⟨_,hx⟩
  change (flow A t * p z * flow A (-t),flow B t * q z * flow B (-t)) ∈ W
  obtain ⟨y,hy,hz⟩ := integrate_both a p q A B (fun _ => rfl) (fun _ => rfl) z t
  rw [hy,hz]
  exact y.property

end CartanMatrix
end
end PolarHeat
