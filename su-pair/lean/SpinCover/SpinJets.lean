/-
Linearity and bilinearity of the first two invariant derivatives, transferred through the uniform limits.
-/
import SpinCover.SpinFiber

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

structure Jets (f : Space n) where
  first : Tangent n →ₗ[ℝ] Space n
  second : Tangent n →ₗ[ℝ] Tangent n →ₗ[ℝ] Space n
  one : ∀ X, first X = field X f
  two : ∀ X Y, second X Y = field X (field Y f)

theorem jet_limits {P : ℕ → Tangent n →ₗ[ℝ] Space n}
    {B : ℕ → Tangent n →ₗ[ℝ] Tangent n →ₗ[ℝ] Space n}
    (hp : ∀ X, Tendsto (fun m => P m X) atTop (𝓝 (field X f)))
    (hb : ∀ X Y, Tendsto (fun m => B m X Y) atTop (𝓝 (field X (field Y f)))) :
    Nonempty (Jets f) := by
  let D : Tangent n →ₗ[ℝ] Space n :=
    { toFun := fun X => field X f
      map_add' := fun X Y => tendsto_nhds_unique_of_eventuallyEq (hp (X+Y))
        ((hp X).add (hp Y)) (Eventually.of_forall fun m => (P m).map_add X Y)
      map_smul' := fun c X => tendsto_nhds_unique_of_eventuallyEq (hp (c • X))
        ((hp X).const_smul c) (Eventually.of_forall fun m => (P m).map_smul c X) }
  refine ⟨D,LinearMap.mk₂ ℝ (fun X Y => field X (field Y f)) ?_ ?_ ?_ ?_,
    fun _ => rfl,fun _ _ => rfl⟩
  · exact fun X Y Z => tendsto_nhds_unique_of_eventuallyEq (hb (X+Y) Z)
      ((hb X Z).add (hb Y Z)) (Eventually.of_forall fun m => (B m |>.flip Z).map_add X Y)
  · exact fun c X Y => tendsto_nhds_unique_of_eventuallyEq (hb (c • X) Y)
      ((hb X Y).const_smul c) (Eventually.of_forall fun m => (B m |>.flip Y).map_smul c X)
  · exact fun X Y Z => tendsto_nhds_unique_of_eventuallyEq (hb X (Y+Z))
      ((hb X Y).add (hb X Z)) (Eventually.of_forall fun m => (B m X).map_add Y Z)
  exact fun c X Y => tendsto_nhds_unique_of_eventuallyEq (hb X (c • Y))
    ((hb X Y).const_smul c) (Eventually.of_forall fun m => (B m X).map_smul c Y)

namespace Stable
variable {W : Sequence n} (p : Stable a W) (hn : 2 ≤ n) (he : Even n)
include p hn he

theorem jet (ht : 0 < t) : Nonempty (Jets (limit W t)) := by
  let w (m) : Level n m := ⟨W m t,(p.flow m).mem t⟩
  let A (m) := (tower n m).subtype.comp ((diffOp n m).flip (w m))
  let B (m) := ((LinearMap.mul ℝ _).compl₁₂ (diffOp n m) (diffOp n m))
  let C (m) := (B m).compr₂ ((tower n m).subtype.comp (LinearMap.applyₗ (R:=ℝ) (w m)))
  refine jet_limits (P:=A) (B:=C) ?_ ?_
  · intro X
    rw [p.field_limit hn he ht X]
    exact (p.diff (by omega) he X).tendsto hn he ht
  intro X Y
  have q := p.diff (by omega) he Y
  rw [p.field_limit hn he ht Y,q.field_limit hn he ht X]
  exact (q.diff (by omega) he X).tendsto hn he ht

end Stable

theorem Fundamental.jet (p : Fundamental a u) (hn : 2 ≤ n) (he : Even n) (ht : 0 < t) :
    Nonempty (Jets (u t)) := by
  obtain ⟨A⟩ := sample_exists a
  rw [p.tests.unique (A.tests hn he) ht]
  exact (A.stable hn he).jet hn he ht
end
end HeatKernel.Spin
