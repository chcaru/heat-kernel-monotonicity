/-
The torus integration cube is unchanged by including its boundary.
A continuous nonnegative test has positive integral if positive
at any point of the closed cube, even on a face.
-/
import FirstFoot.WeylCube

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def box (n : ℕ) : Set (Vec n) := Set.Icc 0 1

theorem cube_closed (n : ℕ) : cube n = volume.restrict (box n) := by
  rw [cube,← Measure.restrict_pi_pi,volume_pi]
  exact Measure.restrict_congr_set
    (Measure.univ_pi_Ioc_ae_eq_Icc (f := (0:Vec n)) (g := 1))

theorem cube_ae (n : ℕ) : ∀ᵐ x ∂cube n, x ∈ box n := by
  rw [cube_closed]
  exact ae_restrict_mem measurableSet_Icc

theorem cube_int {E : Type} [NormedAddCommGroup E]
    {f : Vec n → E} (hc : Continuous f) : Integrable f (cube n) := by
  rw [cube_closed]
  exact hc.integrableOn_Icc

theorem cube_pos {f : Vec n → ℝ} (hc : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hu : u ∈ box n) (hp : 0 < f u) : 0 < ∫ x, f x ∂cube n := by
  rw [integral_pos_iff_support_of_nonneg (show 0 ≤ f from hf) (cube_int hc),cube_closed,
    Measure.restrict_apply (measurableSet_support hc.measurable)]
  let U : Set (Vec n) := Set.univ.pi fun _ => Set.Ioo (0:ℝ) 1
  have ho : IsOpen U := isOpen_set_pi (Set.finite_univ) fun _ _ => isOpen_Ioo
  have he : closure U = box n := by
    rw [box,← Set.pi_univ_Icc]
    simp only [U,closure_pi_set,closure_Ioo zero_ne_one,Pi.zero_apply,Pi.one_apply]
  have hv : IsOpen (Function.support f) := isOpen_ne_fun hc continuous_const
  have hm : Function.support f ∈ 𝓝 u := hv.mem_nhds hp.ne'
  have hi : (Function.support f ∩ U).Nonempty := by
    rw [← he] at hu
    exact mem_closure_iff_nhds.mp hu _ hm
  exact lt_of_lt_of_le ((hv.inter ho).measure_pos volume hi)
    (measure_mono (Set.inter_subset_inter_right _ (he ▸ subset_closure : U ⊆ box n)))

end
end HeatKernel.FirstFoot.Weyl
