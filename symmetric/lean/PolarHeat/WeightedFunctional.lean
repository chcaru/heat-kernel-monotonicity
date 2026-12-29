/-
Weighted integration, expressed on continuous functions and extended linearly for finite identities.
-/
import PolarHeat.SpectralMinimum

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

omit [InnerProductSpace ℝ V] in
lemma linear_integral (b : Average L μ K) [IsProbabilityMeasure μ] {w : V → ℝ}
    (hw : Continuous w) :
    ∃ T : (V → ℝ) →ₗ[ℝ] ℝ, ∀ f, Continuous f → T f = ∫ x,w x*f x ∂μ := by
  let P : Submodule ℝ (V → ℝ) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun {_ _} hu hv => Continuous.add hu hv
      smul_mem' := fun a _ hu => continuous_const.smul (show Continuous _ from hu) }
  let t : P →ₗ[ℝ] ℝ := {
    toFun f := ∫ x,w x*f.val x ∂μ
    map_add' f g := by
      have hf : Continuous f.val := f.property
      have hg : Continuous g.val := g.property
      simp only [Submodule.coe_add,Pi.add_apply,mul_add]
      exact integral_add (b.integrable (hw.mul hf)) (b.integrable (hw.mul hg))
    map_smul' a f := by
      simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      simp_rw [mul_left_comm _ a, integral_const_mul] }
  obtain ⟨T,hT⟩ := LinearMap.exists_extend t
  exact ⟨T,fun f hf => DFunLike.congr_fun hT (⟨f,hf⟩ : P)⟩

structure Moments [FiniteDimensional ℝ V] (L : Submodule ℤ V) (R : ι → Factor V)
    (e : ℝ) (G : V → ℝ) (T : (V → ℝ) →ₗ[ℝ] ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  mean : T G = 0
  start : ∀ f, Test L R e f → T (f * G) = f 0 * M
  equation : ∀ f g : V → ℝ, Periodic L f → ContDiff ℝ ∞ f → Continuous g →
    (∀ x, Free R x → radialOp R f x = g x) → T g = 0


theorem Law.moments [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    {τ : Type} {D : Spectrum V τ} {e : ℝ} (d : Law L R D) (he : 0 < e) :
    ∃ T M, Moments L R e (D.layer (rate e)) T M := by
  obtain ⟨n,hn⟩ := d.dimensions
  obtain ⟨μ,pr,K,b⟩ := exists_average L
  obtain ⟨T,hT⟩ := linear_integral b (w := jac R n) (by unfold jac Factor.phase;fun_prop)
  obtain ⟨A,hA,hg⟩ := d.packet e
  have hG : Test L R e (D.layer (rate e)) := hg ▸
    (show Test L R e A.poly from ⟨hA.periodic,A.smooth,hA.equation⟩)
  refine ⟨T,_,b.mass_pos d.toRadialLaw hn (d.heat 1 one_pos),?_,?_,?_⟩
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
