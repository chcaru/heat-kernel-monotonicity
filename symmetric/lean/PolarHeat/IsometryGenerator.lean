/-
An invertible moving frame in a whole neighborhood from parameter derivatives of isometries.
-/
import PolarHeat.IsometryFrame

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable (R : Reflections E X) (p : X)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

def actionMap (z : E × E) : E :=
  (chartAt E p) (R.motion p z.1 ((chartAt E p).symm z.2))

def generator (z : E) : E →L[ℝ] E :=
  (fderiv ℝ (R.actionMap p) (chartAt E p p,z)).comp (ContinuousLinearMap.inl ℝ E E)

theorem action_smooth : ContDiffAt ℝ ∞ (R.actionMap p) (chartAt E p p,chartAt E p p) := by
  let e := chartAt E p
  let a := e p
  have hs := mem_chart_source E p
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))
  have h₁ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.fst (a,a) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have h₂ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.snd (a,a) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have hi := (((R.point p).2.2.1 _) |>.comp (a,a) (he.comp (a,a) h₂))
  have h := ((Reflection.smooth R) _).comp (a,a) ((he.comp (a,a) h₁).prodMk hi)
  have hj : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (R.motion p a (e.symm a)) := by
    rw [R.stationary,e.left_inv hs]
    exact contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hs)
  exact contMDiffAt_iff_contDiffAt.mp (hj.comp
    (f := fun z : E × E => R.motion p z.1 (e.symm z.2)) (a,a) h)

theorem gen_smooth : ContDiffAt ℝ ∞ (R.generator p) (chartAt E p p) := by
  have ht := (R.action_smooth p).fderiv_right (m := ∞) (by simp)
  exact (ht.comp (f := fun z => (chartAt E p p,z)) _
    (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const

theorem invertible : (R.generator p (chartAt E p p)).IsInvertible := by
  let a := chartAt E p p
  have he : (R.actionMap p ∘ fun z => (z,a)) = (R.two p ∘ fun z => (z,a)) := by
    funext z
    simp only [Function.comp_apply,actionMap,motion,IsometryEquiv.mul_apply,two,a,
      (chartAt E p).left_inv (mem_chart_source E p),(R.point p).1]
  have ha : HasFDerivAt (fun z => (z,a)) (ContinuousLinearMap.inl ℝ E E) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const a a)
  have h := (R.action_smooth p).differentiableAt (by simp)
  have ht := (R.two_smooth p).differentiableAt (by simp)
  have hd := (h.hasFDerivAt.comp (f := fun z => (z,a)) a ha).fderiv
  rw [he] at hd
  have h' := hd.symm.trans (ht.hasFDerivAt.comp (f := fun z => (z,a)) a ha).fderiv
  have hi (v) : R.generator p a v = v + v :=
    (DFunLike.congr_fun h' v).trans (R.two_first p _)
  have hh : Function.Injective (R.generator p a).toLinearMap := by
    intro x y hh
    change R.generator p a x = R.generator p a y at hh
    rw [hi,hi,← two_smul ℝ,← two_smul ℝ] at hh
    rw [← sub_eq_zero,← smul_sub] at hh
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  let L := LinearEquiv.ofInjectiveOfFinrankEq _ hh rfl
  exact ⟨L.toContinuousLinearEquiv,rfl⟩

theorem near : ∀ᶠ z in 𝓝 (chartAt E p p), (R.generator p z).IsInvertible :=
  (R.gen_smooth p).continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds (R.invertible p))
end Reflections

end
end PolarHeat.Riemann
