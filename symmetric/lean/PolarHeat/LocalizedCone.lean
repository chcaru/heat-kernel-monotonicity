/-
Localization on the correct side of the coroot cell and the smooth Laplacian of the cutoff.
-/
import PolarHeat.ConeCell

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

structure LocalData (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) where
  flow : StarFlow R G
  line : Line R q d
  a : Gauge R q
  χ : V → ℝ
  cut : Truncation χ
  fixed : ∀ A : V ≃ₗᵢ[ℝ] V, ∀ x, χ (A x) = χ x
  cell : ∀ x ∈ tsupport χ, W R q x ≠ 0 → InCell (corootSpan R) (q+x)
  equation : ∀ x ∈ tsupport χ, Free R q x → ∀ t, 0 < t →
    HasDerivAt (fun u => a.U G u x)
      (rationalOp R q (a.U G t) x + a.potential x * a.U G t x) t

theorem localize (h : StarFlow R G) (e : Line R q d) :
    Nonempty (LocalData R G q d) := by
  obtain ⟨a⟩ := Gauge.exists_gauge h.central h.weyl q
  obtain ⟨χ,hc,hf,he⟩ := radial_cut ((cone_cell h e).and (a.equation h))
  exact ⟨h,e,a,χ,hc,hf,fun x hx => (he x hx).1,fun x hx => (he x hx).2⟩

omit [FiniteDimensional ℝ V] in
lemma normal_local (hf : ContDiff ℝ ∞ f) (he : ∀ y, f (bounce a y) = f y)
    (hx : f =ᶠ[𝓝 x] fun _ => t) :
    normalQuot (liftV f) a (0,x) = 0 := by
  have hd : ContDiff ℝ ∞ (liftV f) := hf.comp contDiff_snd
  by_cases ha : ⟪a,x⟫ = 0
  · rw [normal_slice hd,bounce_fixed ha,show slice (liftV f) 0 = f from rfl]
    have hh : second f x a a = 0 := by
      rw [second,(hx.fderiv (𝕜 := ℝ)).fderiv_eq]
      simp
    simp [chord,moment,hh]
  apply (mul_eq_zero.mp _).resolve_left ha
  rw [normal_product hd (s := 0) he,show slice (liftV f) 0 = f from rfl,hx.fderiv_eq]
  simp

namespace LocalData
variable (m : LocalData R G q d)

def lap (x : V) := model R q (liftV m.χ) (0,x)

lemma sym : Sym R q (liftV m.χ) :=
  ⟨m.cut.smooth.comp contDiff_snd,fun i _ _ => m.fixed (bounce (R i).a)⟩

lemma lap_smooth : ContDiff ℝ ∞ m.lap :=
  (model_smooth m.sym.smooth R q).comp (contDiff_const.prodMk contDiff_id)

lemma lap_local (hx : m.χ =ᶠ[𝓝 x] fun _ => t) : m.lap x = 0 := by
  have he (v : V) : second m.χ x v v = 0 := by
    rw [second,(hx.fderiv (𝕜 := ℝ)).fderiv_eq]
    simp
  simp only [lap,model,euclidean,show slice (liftV m.χ) 0 = m.χ from rfl,
    he,Finset.sum_const_zero,zero_add]
  exact sum_eq_zero fun i _ => mul_eq_zero_of_right _
    (normal_local m.cut.smooth (m.fixed (bounce _)) hx)

lemma lap_free (hx : Free R q x) : m.lap x = rationalOp R q m.χ x :=
  m.sym.eq hx 0

end LocalData
end
end PolarHeat.Stratum
