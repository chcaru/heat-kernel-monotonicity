/-
A smooth representative of the normalized contracted wall product and its gradient.
-/
import PolarHeat.WallVector
import PolarHeat.ExtendSmooth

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

variable {ε : ℝ}

structure WallGerm (R : ι → Factor V) (q : V) (ε : ℝ) where
  val : V → ℝ
  smooth : ContDiff ℝ ∞ val
  unit : val 0 = 1
  grad : ∀ v, fderiv ℝ val 0 v = -⟪wallVector R q,v⟫ / (2*ε)
  germ : ∀ᶠ y in 𝓝 0, exp (wallLog R q ((-ε) • q + y)) =
    exp (wallLog R q ((-ε) • q)) * val y

theorem wall_germ (R : ι → Factor V) (q : V) (he : 0 < ε) :
    Nonempty (WallGerm R q ε) := by
  obtain ⟨g,hg,h⟩ := Geometry.extend (wall_log_near R q he)
  let x := (-ε) • q
  let B : V → ℝ := fun y => exp (g (x+y) - g x)
  have hb : ContDiff ℝ ∞ B :=
    ((hg.comp (contDiff_const.add contDiff_id)).sub contDiff_const).exp
  have hn : Tendsto (fun y : V => x+y) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using (show Continuous (fun y : V => x+y) by fun_prop).tendsto 0
  refine ⟨B,hb,by simp [B],?_,?_⟩
  · intro v
    have ht : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℝ => s • v) by fun_prop).tendsto 0
    have hd : HasDerivAt (fun s : ℝ => g (x + s • v))
        (-⟪wallVector R q,v⟫ / (2*ε)) 0 :=
      (wall_log_deriv R q v he).congr_of_eventuallyEq ((hn.comp ht).eventually h)
    apply (fixed_line (hb.differentiable (by simp) 0) v).unique
    simpa [B] using! (hd.sub_const (g x)).exp
  filter_upwards [hn.eventually h] with y hy
  change exp (wallLog R q (x+y)) = exp (wallLog R q x) * exp (g (x+y) - g x)
  rw [← exp_add,hy,h.eq_of_nhds,add_sub_cancel]
end
end PolarHeat.Stratum
