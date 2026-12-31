/-
Borel sets on a sheet and on its projection. A branch needs continuity only where it is used.
-/
import PolarHeat.SheetPartition
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Filter Metric Bundle Set
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Sheets

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}

namespace Branches

variable (b : Branches p y) {s : Set Y} {z : Y} {i j : (p ⁻¹' {y})}

open MeasureTheory

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Measure X} {β : Measure Y}

lemma measurable (hp : Continuous p) (i : p ⁻¹' {y}) (hs : s ⊆ b.U)
    (hm : MeasurableSet s) : MeasurableSet (b.q i '' s) := by
  rw [b.slice i hs]
  exact (b.sheet i).measurableSet.inter (hm.preimage hp.measurable)

lemma inverse (i : p ⁻¹' {y}) (hs : s ⊆ b.U) (hm : MeasurableSet s)
    {A : Set X} (ha : MeasurableSet A) : MeasurableSet ((b.q i) ⁻¹' A ∩ s) := by
  have hq := (continuousOn_iff_continuous_restrict.mp ((b.regular i).mono hs)).measurable
  have h := (MeasurableEmbedding.subtype_coe hm).measurableSet_image' (ha.preimage hq)
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨⟨z,hz.2⟩,hz.1,rfl⟩,fun ⟨w,hw,e⟩ => e ▸ And.intro hw w.property⟩

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
lemma projects_on (i : p ⁻¹' {y}) (hs : s ⊆ b.U) :
    InjOn p (b.q i '' s) ∧ p '' (b.q i '' s) = s := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [b.projects i (hs hv),b.projects i (hs hw)] at he
    exact congrArg _ he
  · rw [image_image,Set.EqOn.image_eq (s:=s) (f₁:=fun z => p (b.q i z)) (f₂:=id) (fun z hz => b.projects i (hs hz)),image_id]

end Branches

end Sheets
end
end PolarHeat.Riemann
