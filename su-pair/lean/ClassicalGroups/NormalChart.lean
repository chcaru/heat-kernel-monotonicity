/-
Analytic coordinates simultaneously straightening the tangent space and the critical orbit.
-/
import ClassicalGroups.RigidProjection

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


variable {p : Profile n} {C : Set (Mat n)}

/-- An ambient analytic local diffeomorphism taking the indicated subset to
the Hessian nullspace within the vector space of traceless skew matrices. -/
def Adapted (p : Profile n) (X : Mat n) (C : Set (Mat n)) : Prop :=
  ∃ f g : Mat n → Mat n, ContDiffAt ℝ ω f 0 ∧ ContDiffAt ℝ ω g X ∧ f 0 = X ∧
    (∀ᶠ Y in 𝓝 X, f (g Y) = Y) ∧
    ∀ᶠ Y in 𝓝 0, g (f Y) = Y ∧ (Tangent (f Y) ↔ Tangent Y) ∧
      (f Y ∈ C ↔ Y ∈ p.nullSpace X)

theorem Point.null_iff (h : Point (heat b t) S s r) :
    (centralHeat b t s).Radical (r • axis S) Y ↔ Tangent Y ∧ Off S Y := by
  obtain ⟨A,B,hc,ha,hb,_⟩ := h.signature
  exact ⟨fun hy => ⟨hy.1,hc.rad ha hb (fun _ => h.off_null) hy⟩,fun g => h.off_null g.1 g.2⟩

theorem Point.local_chart (h : Point (heat b t) S s r) :
    Adapted (centralHeat b t s) (r • axis S) (Orbit (r • axis S)) := by
  have hf := (reach_ana S r).contDiffAt (x := 0)
  have hd := reach_deriv S r
  have hs := hf.hasStrictFDerivAt' hd (by simp)
  refine ⟨reach S r,hs.localInverse _ _ _,hf,?_,reach_zero _ _,?_,?_⟩
  · rw [← reach_zero S r]
    exact hf.to_localInverse hd (by simp)
  · rw [← reach_zero S r]
    exact hs.eventually_right_inverse
  filter_upwards [hs.eventually_left_inverse,reach_iff S h.ne (Fin.pos b)] with Y hy he
  exact ⟨hy,reach_tangent S r (Fin.pos b) _,he.trans h.null_iff.symm⟩

theorem continuous_ad (U : unitary (Mat n)) : Continuous (ad U) :=
  (ad U).toContinuousLinearMap.continuous

theorem smooth_ad (U : unitary (Mat n)) : ContDiff ℝ ω (ad U) :=
  (ad U).toContinuousLinearMap.contDiff

theorem Adapted.conj (h : Adapted p X (Orbit X)) (hy : Y ∈ Orbit X) :
    Adapted p Y (Orbit Y) := by
  obtain ⟨U,rfl⟩ := hy
  obtain ⟨f,g,hf,hg,he,hr,hl⟩ := h
  have h0 : ContDiffAt ℝ ω f (ad (star U) 0) := by rwa [map_zero]
  have h1 : ContDiffAt ℝ ω g (ad (star U) (ad U X)) := by rwa [back]
  refine ⟨ad U ∘ f ∘ ad (star U),ad U ∘ g ∘ ad (star U),
    (smooth_ad _).contDiffAt.comp _ (h0.comp _ (smooth_ad _).contDiffAt),
    (smooth_ad _).contDiffAt.comp _ (h1.comp _ (smooth_ad _).contDiffAt),
    by simp [he],?_,?_⟩
  · have hh := (continuous_ad (star U)).tendsto (ad U X)
    rw [back] at hh
    filter_upwards [hh.eventually hr] with Z hz
    simp only [Function.comp_apply,back,hz,forth]
  have hh := (continuous_ad (star U)).tendsto 0
  rw [map_zero] at hh
  filter_upwards [hh.eventually hl] with Z hz
  rw [orbit_eq (show ad U X ∈ Orbit X from ⟨U,rfl⟩)]
  simp only [Function.comp_apply,back,hz.1,forth,ad_tangent,hz.2.1,ad_orbit,hz.2.2]
  simpa only [back,true_and] using! p.null_conj (star U) (ad U X) Z


theorem Adapted.localize (h : Adapted p X C) {D : Set (Mat n)}
    (e : ∀ᶠ Y in 𝓝 X, Y ∈ C ↔ Y ∈ D) : Adapted p X D := by
  obtain ⟨f,g,hf,hg,he,hr,hl⟩ := h
  refine ⟨f,g,hf,hg,he,hr,?_⟩
  have hh := hf.continuousAt.tendsto
  rw [he] at hh
  filter_upwards [hl,hh.eventually e] with Y hy hY
  exact ⟨hy.1,hy.2.1,hY.symm.trans hy.2.2⟩
end
end HeatKernel.FirstFoot.Branches
