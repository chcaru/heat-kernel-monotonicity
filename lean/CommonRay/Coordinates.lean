/-
Choose shortest traceless eigenvalue turns by a finite search.
Any two coordinates in a minimizing lift differ by at most one.
-/
import MatrixHeat.Diagonal

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open Radial (normSq minimal)
variable {u : Vec n}

theorem short_box (u : Vec n) :
    {v : Fin n → ℤ | (∑ i, v i) = 0 ∧ normSq (move u v) ≤ normSq u}.Finite := by
  let I (i : Fin n) := Set.Icc ⌈-√(normSq u)-u i⌉ ⌊√(normSq u)-u i⌋
  have hf : ∀ i, (I i).Finite := fun i => Set.finite_Icc _ _
  refine (Set.Finite.pi' hf).subset fun v hv i => ?_
  have hh : (u i + (v i:ℝ))^2 ≤ normSq u := le_trans
    (single_le_sum (f := fun j => (move u v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)) hv.2
  obtain ⟨hl,hr⟩ := abs_le.mp (abs_le_sqrt hh)
  exact ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩

theorem short_shift (hu : ∑ i, u i = 0) :
    ∃ v : Fin n → ℤ, minimal (move u v) := by
  let S := (short_box u).toFinset
  have hz : (0 : Fin n → ℤ) ∈ S := by
    simp [S,Set.Finite.mem_toFinset,normSq,move]
  obtain ⟨v,hv,hm⟩ := exists_min_image S (fun v => normSq (move u v)) ⟨0,hz⟩
  have hh := (Set.Finite.mem_toFinset (short_box u)).mp hv
  have hw : (∑ i, v i) = 0 := hh.1
  refine ⟨v,?_,fun w hw' => ?_⟩
  · simp only [move,sum_add_distrib,hu,← Int.cast_sum,hw,Int.cast_zero,zero_add]
  have he : (fun i => move u v i + (w i:ℝ)) = move u (v+w) := by
    ext i
    simp [move,add_assoc]
  rw [he]
  rcases le_total (normSq u) (normSq (move u (v+w))) with hl|hl
  · exact hh.2.trans hl
  exact hm (v+w) ((Set.Finite.mem_toFinset (short_box u)).mpr
    ⟨by simp [sum_add_distrib,hw,hw'],hl⟩)

theorem width_difference (hu : minimal u) (i j : Fin n) : u i ≤ u j + 1 := by
  by_cases h : i = j
  · rw [h]; linarith
  let w : Fin n → ℤ := fun l => (if j=l then 1 else 0) - (if i=l then 1 else 0)
  have hw : ∑ l, w l = 0 := by simp [w,sum_sub_distrib]
  have he (l : Fin n) : (u l + (w l:ℝ))^2 = (u l)^2 +
      (if j=l then 2*u j+1 else 0) + (if i=l then -2*u i+1 else 0) := by
    by_cases hi : i = l
    · subst l; simp [w,Ne.symm h]; ring
    by_cases hj : j = l
    · subst l; simp [w,h]; ring
    simp [w,hi,hj]
  have hm := hu.2 w hw
  simp [normSq,he,sum_add_distrib] at hm
  linarith

theorem has_width (hn : 0 < n) (hu : minimal u) : Width u := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ u ⟨⟨0,hn⟩,mem_univ _⟩
  exact ⟨u j + 1/2,fun i => ⟨by linarith [hj i (mem_univ i)],
    by linarith [width_difference hu i j]⟩⟩

theorem log_coordinates (g : SU n) : ∃ u, Coordinates g.val u ∧ minimal u := by
  obtain ⟨u,hz,U,hU⟩ := coordinates g.property
  obtain ⟨v,hv⟩ := short_shift hz
  have he : point (move u v) = point u := by
    unfold point
    congr 1
    exact funext fun i => Turns.same_phase.mpr ⟨v i,rfl⟩
  exact ⟨_,⟨hv.1,U,by rw [he];exact hU⟩,hv⟩

end
end HeatKernel.FirstFoot.CommonRay
