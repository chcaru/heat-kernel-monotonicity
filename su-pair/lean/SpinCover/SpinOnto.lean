/-
All rotations lift. For even n the model consists exactly of the regular actions of even products of real unit vectors.
-/
import SpinCover.SpinReduction

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

theorem last_identity (g : Base n) (j : Fin n) (h : ∀ i, i ≠ j → g.val (e i) = e i) :
    g = 1 := by
  let z := ⟪e j,g.val (e j)⟫_ℂ
  have hl : g.val (e j) = z • e j := by
    have he (i : Fin n) (hi : i ≠ j) : ⟪e i,g.val (e j)⟫_ℂ = 0 := by
      calc
        _ = ⟪g.val (e i),g.val (e j)⟫_ℂ := by rw [h i hi]
        _ = 0 := by rw [g.val.inner_map_map,e_inner,if_neg hi]
    refine ((base n).sum_repr _).symm.trans ?_
    rw [sum_eq_single j]
    · simp only [base,OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,z,e]
    · intro i _ hi
      rw [OrthonormalBasis.repr_apply_apply]
      simp only [base,EuclideanSpace.basisFun_apply,e,he i hi,zero_smul]
    simp
  let f (i : Fin n) := if i=j then z else 1
  have hf (i) : g.val (base n i) = f i • base n i := by
    simp only [base,EuclideanSpace.basisFun_apply]
    by_cases hi : i=j
    · exact hi.symm ▸ (show g.val (e j) = f j • e j by rw [hl,show f j = z from if_pos rfl])
    exact (h i hi).trans (by rw [show f i = 1 from if_neg hi,one_smul])
  have hd := (det_eigen (base n) f hf).symm.trans g.property.2
  have hz : z = 1 := by simpa [f] using hd
  apply Subtype.ext
  apply Polar.motion_eq (base n)
  intro i
  simpa [f,hz] using hf i

theorem lift (hn : 0 < n) (g : Base n) :
    ∃ x : GroupEl n, blade x ∈ products n ∧ cover x = g := by
  let j : Fin n := ⟨n-1,by omega⟩
  obtain ⟨U,hU,hu⟩ := initial g j j.val le_rfl
  have he := last_identity (cover U * g) j (fun i hi => hu i (by
    have : i.val ≠ n-1 := fun he => hi (Fin.ext he)
    change i.val < n-1
    omega))
  exact ⟨U⁻¹,by rw [map_inv];exact (products n).inv_mem hU,
    by rw [map_inv,inv_eq_of_mul_eq_one_right he]⟩

theorem cover_onto (hn : 0 < n) : Function.Surjective (cover (n:=n)) := by
  intro g
  obtain ⟨x,_,h⟩ := lift hn g
  exact ⟨x,h⟩

theorem generated (hn : 0 < n) (he : Even n) (g : GroupEl n) :
    blade g ∈ products n := by
  obtain ⟨x,hx,h⟩ := lift hn (cover g)
  obtain ⟨z,hz⟩ := has_deck hn
  have hu : cover (g*x⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
  rcases (kernel he hz).mp hu with h|h
  · rwa [mul_inv_eq_one.mp h]
  rw [mul_inv_eq_iff_eq_mul.mp h,map_mul]
  exact (products n).mul_mem (deck_member hn hz) hx
end
end HeatKernel.Spin
