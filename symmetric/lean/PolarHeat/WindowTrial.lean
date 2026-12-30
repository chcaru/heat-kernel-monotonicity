/-
All the local trial bounds hold for a truncation supported in an injective exponential region.
-/
import PolarHeat.WindowEquation
import PolarHeat.CutoffResidual
import PolarHeat.LocalTrial

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

namespace Window

variable (w : Window E φ g U)
include w

open Real

theorem trial (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (hn : halfDim T < n) :
    ∃ R C, LocalTrial E (φ 0) (push φ U (cutoff g χ (n+1))) (push φ U (defectTerm g χ (n+1)))
      (halfDim T) R C n := by
  obtain ⟨C,hC,hb⟩ := c.size w.normalized (n+1)
  obtain ⟨R,hR,hr⟩ := c.residual_bounds w.normalized hn
  refine ⟨R,C,w.equation c hs _,?_,hR,hC,?_,?_,?_⟩
  · unfold halfDim;positivity
  · simp_rw [w.value w.origin]
    exact c.at_origin w.normalized _
  · filter_upwards [hb,self_mem_nhdsWithin] with t ht hp x
    change 0 < t at hp
    by_cases hx : x ∈ φ '' U
    · obtain ⟨a,ha,rfl⟩ := hx
      rw [w.value ha,w.distance a ha,mul_assoc]
      have hv := ht a
      rw [leader_eq] at hv
      exact hv
    rw [push,if_neg hx]
    exact ⟨le_rfl,by positivity⟩
  filter_upwards [hr] with t ht x
  by_cases hx : x ∈ φ '' U
  · obtain ⟨a,ha,rfl⟩ := hx
    rw [w.value ha,w.value ha]
    exact ht a
  simp only [push,if_neg hx,abs_zero,mul_zero,zero_add]
  exact ⟨zero_le_one,(exp_pos _).le⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem bump : ∃ b : ContDiffBump (0:T), tsupport (b : T → ℝ) ⊆ U := by
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (w.domain.mem_nhds w.origin)
  let b : ContDiffBump (0:T) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  exact ⟨b,by rw [b.tsupport_eq]; exact hd⟩
end Window
end
end PolarHeat.Riemann
