/-
A commuting idempotent close to an orthogonal projection is that projection.
-/
import ClassicalGroups.SlicePatch

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


theorem nearby_project (S : Finset (Fin n)) :
    ∀ᶠ X in 𝓝 (P S), X*X = X → P S*X = X*P S → X = P S := by
  have he : IsUnit (P S + P S - 1) := by
    have h : (P S+P S-1)*(P S+P S-1) = 1 := by
      rw [sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,project]
      abel
    exact ⟨⟨_,_,h,h⟩,rfl⟩
  have hc : Continuous fun X : Mat n => X + P S - 1 := by fun_prop
  filter_upwards [hc.continuousAt.eventually (Units.isOpen.mem_nhds he)] with X hx
  intro h hh
  apply sub_eq_zero.mp
  apply IsUnit.mul_left_cancel (show IsUnit (X+P S-1) from hx)
  rw [mul_zero,mul_sub,sub_mul,add_mul,h,hh,one_mul,sub_mul,add_mul,project,one_mul]
  abel

theorem orbit_offset (S : Finset (Fin n)) (hr : r ≠ 0) :
    ∀ᶠ Y in 𝓝 (0:Mat n), P S*Y=Y*P S →
      r • axis S + Y ∈ Orbit (r • axis S) → Y = 0 := by
  obtain ⟨_,hs,hl,hb,hi⟩ := projector_model S hr
  have he (Z : Mat n) : firstSpace n S.card r (r • axis S + Z) =
      P S + ((r:ℂ)*period)⁻¹ • Z := by
    have hh : firstSpace n S.card r (r • axis S) = P S := by rw [← affine_eq,hl _]
    rw [firstSpace,smul_add,add_right_comm]
    exact congrArg (· + _) hh
  have hc : Tendsto (fun Z => firstSpace n S.card r (r • axis S + Z))
      (𝓝 0) (𝓝 (P S)) := by
    have hh : Continuous (fun Z => firstSpace n S.card r (r • axis S + Z)) :=
      hs.continuous.comp (continuous_const.add continuous_id)
    simpa only [add_zero,← affine_eq,hl _] using hh.tendsto 0
  filter_upwards [hc.eventually (nearby_project S)] with Y hy
  intro hc' h
  have hi' : firstSpace n S.card r (r • axis S + Y) ∈ Grass n S.card := by
    rw [← hi] at h
    obtain ⟨Z,hz,hZ⟩ := h
    rw [← hZ,hl _]
    exact hz
  have hh := hy hi'.2.1 (by rw [he,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hc'])
  have ht := congrArg (affine n S.card r) hh
  rw [hb _,affine_eq] at ht
  exact add_left_cancel (ht.trans (add_zero _).symm)


theorem reach_iff (S : Finset (Fin n)) (hr : r ≠ 0) (hn : 0 < n) :
    ∀ᶠ Y : Mat n in 𝓝 0, reach S r Y ∈ Orbit (r • axis S) ↔ Tangent Y ∧ Off S Y := by
  have hc : Continuous (motor S r) := (motor S r).toContinuousLinearMap.continuous
  have hs : Continuous (sweep S r) :=
    (hc.mul continuous_const).sub (continuous_const.mul hc)
  have he : Tendsto (fun Y => Y - sweep S r Y) (𝓝 0) (𝓝 0) := by
    have he' : Continuous (fun Y => Y - sweep S r Y) := continuous_id.sub hs
    simpa [sweep] using he'.tendsto 0
  filter_upwards [he.eventually (orbit_offset S hr)] with Y hy
  constructor
  · intro hm
    have ht : Tangent Y := by
      obtain ⟨U,hU⟩ := hm
      rw [← reach_tangent S r hn,hU]
      exact tangent_conj _ ((MetricHeat.directions _).smul_mem _ (axis_tangent _ hn))
    rw [reach,ad_orbit] at hm
    have hh := hy (remains_comm S hr ht) hm
    rw [remains S hr ht] at hh
    have h1 := congrArg (fun Z => P S * Z * P S) hh
    have h2 := congrArg (fun Z => P Sᶜ * Z * P Sᶜ) hh
    refine ⟨ht,?_,?_⟩
    · simp only [mul_add,← mul_assoc,project,project_mul_compl,zero_mul,add_zero,mul_zero] at h1
      rwa [mul_assoc _ (P S),project] at h1
    simp only [mul_add,← mul_assoc,project,compl_mul_project,zero_mul,zero_add,mul_zero] at h2
    rwa [mul_assoc _ (P Sᶜ),project] at h2
  rintro ⟨ht,ho⟩
  rw [reach,ad_orbit,sweep_eq S hr ht,ho.double,sub_self,add_zero]
  exact orbit_self _
end
end HeatKernel.FirstFoot.Branches
