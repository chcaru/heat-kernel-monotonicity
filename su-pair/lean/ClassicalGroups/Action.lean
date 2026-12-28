/-
Unitary conjugation on exponential coordinates.
-/
import ClassicalGroups.Selection

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}

def ad (U : unitary (Mat n)) : Mat n →ₗ[ℝ] Mat n where
  toFun X := U.val * X * star U.val
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' c X := by rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem ad_eq (U : unitary (Mat n)) (X : Mat n) : ad U X = U.val * X * star U.val := rfl

theorem back (U : unitary (Mat n)) (X : Mat n) : ad (star U) (ad U X) = X := by
  change star U.val * (U.val * X * star U.val) * star (star U.val) = X
  rw [star_star,← mul_assoc,← mul_assoc,Unitary.coe_star_mul_self,one_mul,
    mul_assoc,Unitary.coe_star_mul_self,mul_one]

theorem forth (U : unitary (Mat n)) (X : Mat n) : ad U (ad (star U) X) = X := by
  simpa only [star_star] using back (star U) X

theorem from_ad (U : unitary (Mat n)) (X : Mat n) : ad U X * U.val = U.val * X := by
  rw [ad_eq,mul_assoc,Unitary.coe_star_mul_self,mul_one]


theorem tangent_conj (U : unitary (Mat n)) (hx : Tangent X) :
    Tangent (ad U X) := by
  refine ⟨?_,by rw [ad_eq,trace_conj,hx.2]⟩
  rw [ad_eq,star_mul,star_mul,star_star,hx.1,neg_mul,mul_neg,mul_assoc]

theorem ad_mul (U : unitary (Mat n)) (X Y : Mat n) : ad U X * ad U Y = ad U (X*Y) := by
  simp only [ad_eq]
  rw [mul_assoc _ (star U.val),← mul_assoc (star U.val),← mul_assoc (star U.val),
    U.property.1,one_mul]
  simp only [mul_assoc]

theorem ad_product (U V : unitary (Mat n)) (X : Mat n) : ad U (ad V X) = ad (U*V) X := by
  change U.val * (V.val * X * star V.val) * star U.val =
    U.val * V.val * X * star (U.val * V.val)
  rw [star_mul]
  simp only [mul_assoc]

theorem ad_rank_le (U : unitary (Mat n)) (X : Mat n) : (ad U X).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)


theorem ad_one (U : unitary (Mat n)) : ad U 1 = 1 := by rw [ad_eq,mul_one,U.property.2]

theorem ad_C (U : unitary (Mat n)) (a : ℂ) (X : Mat n) :
    ad U (a • X) = a • ad U X := by
  rw [ad_eq,mul_smul_comm,smul_mul_assoc,ad_eq]

theorem ad_iff (U : unitary (Mat n)) (X Y : Mat n) :
    X = ad U Y ↔ X * U.val = U.val * Y := by
  constructor
  · rintro rfl
    exact from_ad U Y
  intro h
  rw [ad_eq,← h,mul_assoc,U.property.2,mul_one]

theorem ad_injective (U : unitary (Mat n)) : Function.Injective (ad U) :=
  Function.LeftInverse.injective (back U)

theorem ad_eq_zero (U : unitary (Mat n)) (X : Mat n) : ad U X = 0 ↔ X = 0 :=
  map_eq_zero_iff _ (ad_injective U)

theorem ad_tangent (U : unitary (Mat n)) (X : Mat n) :
    Tangent (ad U X) ↔ Tangent X :=
  ⟨fun h => by simpa only [back] using tangent_conj (star U) h,tangent_conj U⟩


def Orbit (X : Mat n) : Set (Mat n) := {Y | ∃ U : unitary (Mat n), Y = ad U X}

theorem orbit_self (X : Mat n) : X ∈ Orbit X :=
  ⟨1,by simp [ad_eq]⟩

theorem orbit_eq (h : Y ∈ Orbit X) : Orbit Y = Orbit X := by
  obtain ⟨U,rfl⟩ := h
  ext Z
  constructor
  · rintro ⟨V,rfl⟩
    exact ⟨V*U,ad_product _ _ _⟩
  rintro ⟨V,rfl⟩
  exact ⟨V*star U,by rw [← ad_product,back]⟩

theorem ad_orbit (U : unitary (Mat n)) (X Y : Mat n) :
    ad U Y ∈ Orbit X ↔ Y ∈ Orbit X := by
  constructor
  · rintro ⟨V,h⟩
    exact ⟨star U*V,by rw [← ad_product,← h,back]⟩
  rintro ⟨V,rfl⟩
  exact ⟨U*V,ad_product _ _ _⟩

theorem Orbit.cost (h : Y ∈ Orbit X) : Turns.cost Y = Turns.cost X := by
  obtain ⟨U,rfl⟩ := h
  exact cost_conj U X
end
end HeatKernel.FirstFoot.Branches
