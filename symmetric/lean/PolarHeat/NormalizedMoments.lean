/-
Keep the polar integration functional and its normalizing mass when extracting an entire heat level.
-/
import PolarHeat.WeightedFunctional

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

open MeasureTheory Module

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V} {f g : V → ℝ}

theorem Law.normalized_moments [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    {τ : Type} {D : Spectrum V τ} {e : ℝ} (d : Law L R D) (he : 0 < e)
    (h₀ : ∀ x,D.layer 0 x = 1) {n : ι → ℕ} (hn : Natural R n) [IsProbabilityMeasure μ]
    (b : Average L μ K) :
    ∃ T : (V → ℝ) →ₗ[ℝ] ℝ, Moments L R e (D.layer (rate e)) T (T 1) ∧
      ∀ f, Continuous f → T f = ∫ x,jac R n x*f x ∂μ := by
  obtain ⟨T,hT⟩ := linear_integral b (w := jac R n) (by unfold jac Factor.phase;fun_prop)
  obtain ⟨A,hA,hg⟩ := d.packet e
  have hG : Test L R e (D.layer (rate e)) := hg ▸
    (show Test L R e A.poly from ⟨hA.periodic,A.smooth,hA.equation⟩)
  refine ⟨T,?_,hT⟩
  have ht : T 1 = ∫ x,jac R n x*D.layer 0 x ∂μ := by rw [hT 1 continuous_const,funext h₀];rfl
  rw [ht]
  refine ⟨b.mass_pos d.toRadialLaw hn (d.heat 1 one_pos),?_,?_,?_⟩
  · rw [hT _ hG.2.1.continuous]
    exact b.mean_zero d.form hn hG he.ne'
  · intro f hf
    rw [hT _ (hf.2.1.continuous.mul hG.2.1.continuous)]
    simp only [Pi.mul_apply,← mul_assoc]
    exact b.coefficient d.toRadialLaw hn hf d.heat d.pole
  intro f g hf hs hc ha
  have h := b.green d.form hn (f := fun _ => 1) (fun _ _ _ => rfl) hf contDiff_const hs
  rw [hT _ hc,← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : Free R x
  · simp [ha x hx,show radialOp R (fun _ => 1) x = 0 by simp [radialOp,second]]
  simp [jac_zero d.form hn hx]
end
end PolarHeat.Harmonic
