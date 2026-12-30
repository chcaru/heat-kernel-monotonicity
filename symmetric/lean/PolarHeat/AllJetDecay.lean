/-
Families with uniform Gaussian decay on all compact subsets for each derivative order.
-/
import PolarHeat.ChartDecay

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type}
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {V : Set G}
    {n : ℕ}

structure Fast (U : Set E) (D : Y → E → ℝ) (K : ℝ → Y → E → F) : Prop where
  smooth : ∀ t : ℝ, 0 < t → ∀ y, ContDiffOn ℝ ∞ (K t y) U
  rate : ∀ m : ℕ, Decay U D (fun t y => iteratedFDeriv ℝ m (K t y))

theorem Fast.base (k : Fast U D K) : Decay U D K := by
  intro P hP hs ε he
  filter_upwards [k.rate 0 P hP hs ε he] with t ht y p hp
  simpa using ht y p hp

theorem Fast.next (k : Fast U D K) (ho : IsOpen U) :
    Fast U D (Stencil.next K) := by
  constructor
  · intro t ht y
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := ∞) ho).mp
      (by simpa using k.smooth _ ht y) |>.2.2
  intro m P hP hs ε he
  filter_upwards [k.rate (m+1) P hP hs ε he] with t ht y p hp
  rw [Stencil.next,norm_iteratedFDeriv_fderiv]
  exact ht y p hp

theorem Fast.finite (k : Fast U D K) (ho : IsOpen U) (n : ℕ)
    (hP : IsCompact P) (hs : P ⊆ U) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, ∀ p ∈ P, ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i (K t y) U p‖ ≤ exp ((δ-D y p)/(4*t)) := by
  have hh := (eventually_all_finite (Set.finite_Iic n)).mpr
    (fun i _ => k.rate i P hP hs δ hd)
  filter_upwards [hh] with t ht y p hp i hi
  rw [iteratedFDerivWithin_of_isOpen _ ho (hs hp)]
  exact ht i hi y p hp
end Stencil
end
end PolarHeat.Geometry
