/-
An isometry of the heat kernel preserves the Gram kernel on each distinct eigenspace.
-/
import PolarHeat.GramAction
import PolarHeat.OrbitEnergy

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

open MeasureTheory

variable {X : Type*} {K : ℝ → X → X → ℝ}
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    {D : Resolution K E}

namespace Resolution

/-- Auxiliary condition for a resolution by distinct eigenvalues with a real
orthonormal eigenbasis, using complex coefficients on each eigenspace. -/
structure RealLevels (D : Resolution K E) : Prop where
  distinct : Function.Injective D.rate
  real : ∀ i a b, (inner ℂ (D.ev i a) (D.ev i b)).im = 0

def shiftSeries (D : Resolution K E) (T : X → X) (a b : X) : HeatSeries ι where
  rate := D.rate
  coeff i := (inner ℂ (D.ev i (T a)) (D.ev i (T b))).re - (inner ℂ (D.ev i a) (D.ev i b)).re
  nonneg := D.nonneg
  finite := D.finite
  summable _ ht :=
    (((D.expansion _ ht (T a) (T b)).sub (D.expansion _ ht a b)).summable).congr
      (fun _ => (sub_mul ..).symm)

theorem RealLevels.gram (h : D.RealLevels) {T : X → X}
    (hT : ∀ t, 0 < t → ∀ a b, K t (T a) (T b) = K t a b) (i : ι) (a b : X) :
    inner ℂ (D.ev i (T a)) (D.ev i (T b)) = inner ℂ (D.ev i a) (D.ev i b) := by
  let S := D.shiftSeries T a b
  have he (t : ℝ) (ht : 0 < t) : S.value t = 0 := by
    have hh := (D.expansion _ ht (T a) (T b)).sub (D.expansion _ ht a b)
    rw [hT _ ht,sub_self] at hh
    exact (hh.congr_fun (fun _ => sub_mul ..)).tsum_eq
  have hm := S.zero_iff.mp he (D.rate i)
  let j : S.rate ⁻¹' {D.rate i} := ⟨i,rfl⟩
  rw [HeatSeries.mass,tsum_eq_single j] at hm
  · exact Complex.ext (sub_eq_zero.mp hm) ((h.real ..).trans (h.real ..).symm)
  intro k hk
  exact (hk (Subtype.ext (h.distinct k.2))).elim

end Resolution

theorem Dirichlet.span [MetricSpace X] [MeasurableSpace X]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {μ : Measure X} {e : X → F} {r : ℝ} (h : Dirichlet μ e r) :
    Submodule.span ℂ (Set.range e) = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro u hu
  have hz (a : X) : component e u a = 0 :=
    hu _ (Submodule.subset_span (Set.mem_range_self a))
  have hn := (h.norm u).2
  simp only [hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    integral_zero] at hn
  exact show u = 0 from norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm)
end
end PolarHeat
