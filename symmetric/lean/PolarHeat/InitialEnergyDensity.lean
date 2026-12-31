/-
Continuity and zero set of the weighted integrand for the positive gradient energy.
-/
import PolarHeat.ClippedEnergyOrder

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

variable [FiniteDimensional ℝ V]

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

def Components (c : Coordinates k V) (G : ℝ → V → ℝ) :=
  ∀ i, ContinuousOn (fun z : ℝ × V => D (c.axis i) (G z.1) z.2) {z | 0 ≤ z.1}

theorem Components.integrand (h : Components c G) (R : κ → Factor V) (n : κ → ℕ) :
    ContinuousOn (fun z : ℝ × V => jac R n z.2 * density c (G z.1) z.2) {z | 0 ≤ z.1} := by
  refine ((jac_lip R n).continuous.comp continuous_snd).continuousOn.mul ?_
  unfold density half_square
  apply continuousOn_finsetSum
  intro i _
  exact ((continuousOn_const.sup (h i)).pow 2).div_const 2

theorem Components.at_time (h : Components c G) (R : κ → Factor V) (n : κ → ℕ)
    (ht : 0 ≤ t) : Continuous (fun x => jac R n x * density c (G t) x) := by
  exact (h.integrand R n).comp_continuous (f := fun x : V => (t,x)) (continuous_const.prodMk continuous_id)
    (fun _ => ht)

omit [FiniteDimensional ℝ V] in
lemma density_iff : density c f x = 0 ↔ ∀ i, D (c.axis i) f x ≤ 0 := by
  unfold density
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by unfold half_square; positivity)]
  simp [half_square]
end
end PolarHeat.Chamber
