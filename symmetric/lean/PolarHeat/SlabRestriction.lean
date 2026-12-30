/-
Two contractions on fixed Banach spaces, uniform in the short time and trial order.
-/
import PolarHeat.HeatResponse
import PolarHeat.GraphTransfer

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

namespace Response
variable {X : Type} [MetricSpace X] [CompactSpace X] {t : ℝ}

abbrev Pair (X : Type) [MetricSpace X] := C(Slab 1 X,ℝ) × C(Slab 1 X,ℝ)

def restrict (ht : t ∈ Set.Ioc (0:ℝ) 1) : C(Slab t X,Slab 1 X) :=
  ⟨fun y => (⟨y.1, y.1.property.1,y.1.property.2.trans ht.2⟩,y.2),by fun_prop⟩

def endpoint (ht : t ∈ Set.Ioc (0:ℝ) 1) : C(X,Slab 1 X) :=
  ⟨fun y => (⟨t,ht.1.le,ht.2⟩,y),by fun_prop⟩

def part (ht : t ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) : Pair X →L[ℝ] C(Slab t X,ℝ) :=
  (t^n) • (ContinuousMap.compCLM ℝ ℝ (restrict ht)).comp (ContinuousLinearMap.snd ℝ _ _)

def last (ht : t ∈ Set.Ioc (0:ℝ) 1) : Pair X →L[ℝ] C(X,ℝ) :=
  (ContinuousMap.compCLM ℝ ℝ (endpoint ht)).comp (ContinuousLinearMap.fst ℝ _ _)

theorem part_bound (ht : t ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) (u : Pair X) :
    ‖part ht n u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro y
  change ‖(t^n) • u.2 (restrict ht y)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg ht.1.le n)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
    ((u.2.norm_coe_le_norm _).trans (by rw [Prod.norm_def];exact le_max_right ..))

theorem last_bound (ht : t ∈ Set.Ioc (0:ℝ) 1) (u : Pair X) : ‖last ht u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro y
  exact (u.1.norm_coe_le_norm (endpoint ht y)).trans (by rw [Prod.norm_def];exact le_max_left ..)

end Response
end
end PolarHeat.Riemann
