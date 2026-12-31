/-
The trial is a smooth C(X)-valued function on positive times and the pole patch.
-/
import PolarHeat.PositiveTrialGerm
import PolarHeat.FinitePacking

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [CompactSpace X]
include b

omit b in
def profile (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (a : E) (t : ℝ) : C(X,ℝ) :=
  Vary.pack (fun q : ℝ × E => trial G F r χ n q.2 q.1) (t,a)

omit [CompactSpace X] in
lemma profile_apply (ht : 0 < t) (ha : a ∈ S) (n : ℕ) :
    ⇑(profile G F r χ n a t) = trial G F r χ n a t :=
  Vary.pack_eq fun y => b.joint_trial ht ha y n 0

lemma profile_smooth (ht : 0 < t) (ha : a ∈ S) (n m : ℕ) :
    ContDiffAt ℝ m (fun q : ℝ × E => profile G F r χ n q.2 q.1) (t,a) :=
  (Vary.smooth (isOpen_Ioi.prod b.domain)
    (fun _ h y => b.joint_trial h.1 h.2 y n m)).contDiffAt
      ((isOpen_Ioi.prod b.domain).mem_nhds ⟨ht,ha⟩)

lemma profile_time (ht : 0 < t) (ha : a ∈ S) (n : ℕ) :
    DifferentiableAt ℝ (profile G F r χ n a) t :=
  ((b.profile_smooth ht ha n 1).differentiableAt (by simp)).comp t
    (differentiableAt_id.prodMk (differentiableAt_const a))

end Patch
end Moving
end
end PolarHeat.Riemann
