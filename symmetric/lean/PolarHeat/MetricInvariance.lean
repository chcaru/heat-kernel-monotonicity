/-
Every isometry preserves the intrinsic kernel. This also proves the transported-kernel identity between different spaces.
-/
import PolarHeat.Canonical

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, MetricSpace (Z i)]
    {K F : ℝ → X → X → ℝ} {A : Prop} {D : ι → Prop}


theorem Canonical.pull [CompactSpace X] [CompactSpace Y] (e : X ≃ᵢ Y)
    {H : ℝ → Y → Y → ℝ} (h : Canonical H) :
    Canonical fun t x y => H t (e x) (e y) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  letI := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  let P : MetricProduct X (fun _ : Unit => Y) :=
    ⟨e.toEquiv.trans (Equiv.funUnique Unit Y).symm,by
      intro x y
      simp only [Fintype.sum_unique]
      exact (congrArg (· ^ 2) (e.dist_eq x y)).symm⟩
  have ht := Walk.tensor_heat P (F := fun _ => H) (fun _ => h)
  have he : Walk.tensor P (fun _ => H) = fun t x y => H t (e x) (e y) := by
    funext t x y
    rw [Walk.tensor,Fintype.prod_unique];rfl
  exact he ▸ ht

lemma Canonical.unique [CompactSpace X] (h : Canonical K) (f : Canonical F)
    {t : ℝ} (ht : 0 < t) : K t = F t := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact Walk.Heat.unique h f ht

lemma Canonical.invariant [CompactSpace X] (h : Canonical K) (e : X ≃ᵢ X)
    (t : ℝ) (ht : 0 < t) (a b : X) : K t (e a) (e b) = K t a b :=
  congrFun (congrFun ((h.pull e).unique h ht) a) b
end
end PolarHeat
