/-
Translations act transitively on all fibers. The single lifted flat contains the entire pole fiber.
-/
import PolarHeat.SheetTranslation

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {F : Submodule ℝ T} (h : M.Flat F)

open Set PolarQuotient Metric
variable [FiniteDimensional ℝ T] {r : ℝ} {a b c : M.Disk F r}

variable [CompactSpace X]

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

variable {h}
namespace Panel
variable {Q : Submodule ℤ F} (d : Panel h Q)

variable {u v w : M.Disk F d.r}

theorem translate_map {z : F} (hz : z ∈ M.periods h) (y : (d.model q).Space) :
    (d.model q).map (d.translate q hz y) = (d.model q).map y := by
  obtain ⟨a,rfl⟩ := (d.model q).onto y
  exact d.display_plus q a hz

theorem translate_inv {z : F} (hz : z ∈ M.periods h) (y : (d.model q).Space) :
    d.translate q ((M.periods h).neg_mem hz) (d.translate q hz y) = y := by
  obtain ⟨k,v,rfl⟩ := d.up_surj q y
  rw [d.translate_up,d.translate_up,add_neg_cancel_right]

def deck {z : F} (hz : z ∈ M.periods h) : (d.model q).Space ≃ₜ (d.model q).Space where
  toFun := d.translate q hz
  invFun := d.translate q ((M.periods h).neg_mem hz)
  left_inv := d.translate_inv q hz
  right_inv y := by
    obtain ⟨k,v,rfl⟩ := d.up_surj q y
    rw [d.translate_up,d.translate_up,neg_add_cancel_right]
  continuous_toFun := d.translate_cont q hz
  continuous_invFun := d.translate_cont q _

theorem fiber {x y : (d.model q).Space} (he : (d.model q).map x = (d.model q).map y) :
    ∃ z, ∃ hz : z ∈ M.periods h, d.translate q hz x = y := by
  obtain ⟨u,rfl⟩ := (d.model q).onto x
  obtain ⟨v,rfl⟩ := (d.model q).onto y
  obtain ⟨i,hi⟩ := d.plus_onto q (u := u) (v := v) he
  exact ⟨_,d.tr.periods i,(d.model q).lift_eq.mpr hi⟩

def axis (v : F) := d.up q ⟨1,M.fullK.component.one⟩ v

theorem axis_projects (v : F) : (d.model q).map (d.axis q v) = q.exp v := by
  rw [axis,d.project,pose]
  exact q.move_one _

theorem through {y : (d.model q).Space} (he : (d.model q).map y = q.o) :
    ∃ z ∈ M.periods h, d.axis q z = y := by
  obtain ⟨z,hz,e⟩ := d.fiber q (x := d.axis q 0) (y := y)
    (by rw [d.axis_projects,Submodule.coe_zero,q.zero,he])
  rw [axis,d.translate_up,zero_add] at e
  exact ⟨_,hz,e⟩
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
