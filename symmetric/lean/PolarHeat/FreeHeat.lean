/-
Linear evolution on the open regular set plus the normal condition from root reflections.
-/
import PolarHeat.PeriodicComparison

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {L : Submodule ℤ V} {G H : ℝ → V → ℝ} {t a δ : ℝ}


def scaledDiff (a : ℝ) (f g : V → ℝ) (x : V) := f x - a * g x

omit [FiniteDimensional ℝ V] in
lemma slope_sub {f g : V → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a : ℝ) (x v : V) :
    fderiv ℝ (scaledDiff a f g) x v = fderiv ℝ f x v - a * fderiv ℝ g x v := by
  have hd := (hf x).hasFDerivAt.sub ((hg x).hasFDerivAt.const_mul a)
  rw [show scaledDiff a f g = f - fun y => a * g y from rfl,hd.fderiv]
  rfl

omit [FiniteDimensional ℝ V] in
lemma hessian_sub {f g : V → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (a : ℝ) (x v : V) :
    second (scaledDiff a f g) x v v = second f x v v - a * second g x v v := by
  have he := fixed_second (show ContDiff ℝ 2 (scaledDiff a f g) from
    hf.sub (contDiff_const.mul hg)) x v v
  simp_rw [slope_sub (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))] at he
  exact he.unique ((fixed_second hf x v v).sub ((fixed_second hg x v v).const_mul a))

lemma radial_sub {f g : V → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (a : ℝ) (x : V) :
    radialOp R (scaledDiff a f g) x = radialOp R f x - a * radialOp R g x := by
  simp only [radialOp,slope_sub (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    hessian_sub hf hg,mul_sub,sum_sub_distrib,mul_add,mul_sum]
  rw [sub_add_sub_comm]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

structure Heat (R : ι → Factor V) (G : ℝ → V → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1}
  normal : ∀ t, 0 < t → ∀ i x, (R i).Singular x → fderiv ℝ (G t) x (R i).a = 0
  equation : ∀ t, 0 < t → ∀ x, Free R x →
    HasDerivAt (fun s => G s x) (radialOp R (G t) x) t

omit [FiniteDimensional ℝ V] in
lemma spatial_smooth (h : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1}) (ht : 0 < t) :
    ContDiff ℝ 2 (G t) := by
  have he : ContDiff ℝ ∞ (G t) := h.comp_contDiff (f := fun y => (t,y))
    (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  simpa using contDiff_infty.mp he 2


lemma Heat.sub (h : Heat R G) (k : Heat R H) (a : ℝ) :
    Heat R (fun t => scaledDiff a (G t) (H t)) := by
  refine ⟨h.smooth.sub (contDiffOn_const.mul k.smooth),?_,?_⟩
  · intro t ht i x hx
    rw [slope_sub ((spatial_smooth h.smooth ht).differentiable (by norm_num))
      ((spatial_smooth k.smooth ht).differentiable (by norm_num)),
      h.normal _ ht _ _ hx,k.normal _ ht _ _ hx,mul_zero,sub_zero]
  intro t ht x hx
  rw [radial_sub (spatial_smooth h.smooth ht) (spatial_smooth k.smooth ht)]
  exact (h.equation _ ht _ hx).sub ((k.equation _ ht _ hx).const_mul a)

lemma Heat.shift (h : Heat R G) (hc : Free R c) (hd : 0 < δ)
    (hz : 0 < z.1) : D clock (shifted G δ) z = generator R (shifted G δ) z := by
  have hs := smooth_shift h.smooth hd
  refine extend_equation hc hs ?_ ?_ hz
  · rintro i ⟨s,y⟩ hy
    rw [slice_grad hs]
    exact h.normal _ (shiftTime_pos hd s) i _ hy
  rintro ⟨s,y⟩ ht hx
  rw [slice_generator hs s hx]
  have he := (h.equation _ (shiftTime_pos hd s) y hx).comp s (shiftTime_deriv hd ht)
  rw [mul_one] at he
  exact (slice_time hs s y).unique he

theorem Heat.max (h : Heat R G) (hc : Free R c) (hl : CellCompact L)
    (hp : ∀ t, 0 < t → Periodic L (G t)) {ε : ℝ}
    (h0 : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, InCell L x → G s x ≤ ε)
    (ht : 0 < t) (x : V) : G t x ≤ ε := by
  obtain ⟨δ,hb,hδ,hdt⟩ := (h0.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < t from
    Ioo_mem_nhdsGT ht)).exists
  have hi (y) (hy : InCell L y) : shifted G δ (0,y) ≤ ε := by
    change G (shiftTime δ 0) y ≤ ε
    rw [shiftTime_eq hδ le_rfl,add_zero]
    exact hb _ hy
  have he := periodic_max hl (smooth_shift h.smooth hδ)
    (fun _ hz => h.shift hc hδ hz) (fun s _ => hp _ (shiftTime_pos hδ s))
    hi (sub_pos.mpr hdt) x
  simpa only [shifted,shiftTime_eq hδ (sub_pos.mpr hdt).le,add_sub_cancel] using he
end
end PolarHeat.PDE
