/-
A common bound for the value and the first two spatial derivatives on one product neighborhood.
-/
import PolarHeat.SpatialJetOperator

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace Spatial

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

def size (f : V → ℝ) (y : V) :=
  |f y| + ‖fderiv ℝ f y‖ + ‖fderiv ℝ (fderiv ℝ f) y‖

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
lemma Limit.bound [FiniteDimensional ℝ V] (h : Limit x G g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atStart x, ContDiffAt ℝ 2 (G p.1) p.2 ∧
      size (G p.1) p.2 ≤ C := by
  obtain ⟨A,ha⟩ := h.gradient
  obtain ⟨B,hb⟩ := h.hessian
  have ht := ((h.value.abs.add ha.norm).add (Tendsto.norm (E := V →L[ℝ] V →L[ℝ] ℝ) hb))
  exact ⟨_,show 0 < |g x| + ‖A‖ + ‖B‖ + 1 by positivity,
    h.regular.and (ht.eventually (ge_mem_nhds (lt_add_one _)))⟩

private lemma norm_field {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : ℝ) (A : V →L[ℝ] Y) : ‖t • A‖ = ‖t‖ * ‖A‖ := norm_smul t A

lemma size_scale (h : ContDiffAt ℝ 2 f x) (ht : 0 < t) :
    size (t • f) x = t * size f x := by
  have he : fderiv ℝ (t • f) =ᶠ[𝓝 x] t • fderiv ℝ f := by
    filter_upwards [h.eventually (by decide)] with y hy
    exact fderiv_const_smul (hy.differentiableAt (by decide)) _
  rw [size,size,he.self_of_nhds,he.fderiv_eq,fderiv_const_smul
    ((h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)]
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht,mul_add]
  congr 1
  exact (norm_field t (fderiv ℝ (fderiv ℝ f) x)).trans (by rw [Real.norm_eq_abs,abs_of_pos ht])

end Spatial
end
end PolarHeat.Riemann
