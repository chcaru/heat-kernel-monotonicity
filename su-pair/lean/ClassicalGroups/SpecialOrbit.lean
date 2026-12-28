/-
Replacing a unitary change of basis by one of determinant one and exponentiating the orbit.
-/
import ClassicalGroups.CriticalPull

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}

open MetricHeat

variable {g a : SU n}


theorem det_star (U : unitary (Mat n)) : star U.val.det * U.val.det = 1 := by
  rw [← Matrix.det_conjTranspose,← Matrix.star_eq_conjTranspose,← Matrix.det_mul,
    U.property.1,Matrix.det_one]

theorem correct_det (hn : 0 < n) (U : unitary (Mat n)) :
    ∃ a : SU n, ∀ X : Mat n, a.val * X * star a.val = ad U X := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (star U.val.det) hn
  have hz : (c * conj c)^n = 1 := by
    rw [mul_pow,← map_pow,hc,show conj (star U.val.det) = U.val.det from star_star _,det_star]
  have he : c * star c = 1 := by
    rw [Complex.mul_conj] at hz
    have h : Complex.normSq c ^ n = 1 := by exact_mod_cast hz
    change c * conj c = 1
    rw [Complex.mul_conj,
      (pow_left_inj₀ (Complex.normSq_nonneg c) zero_le_one hn.ne').mp
        (h.trans (one_pow _).symm),Complex.ofReal_one]
  have h (X : Mat n) : c • U.val * X * star (c • U.val) = ad U X := by
    rw [star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,he,one_smul,ad_eq]
  refine ⟨⟨c • U.val,Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩⟩,h⟩
  · exact Matrix.mem_unitaryGroup_iff.mpr (by simpa only [mul_one,ad_one] using h 1)
  rw [Matrix.det_smul,Fintype.card_fin,hc,det_star]

theorem conj_iff (hn : 0 < n) (g a : SU n) : IsConj g a ↔ a.val ∈ Orbit g.val := by
  rw [isConj_iff]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨_,(Matrix.mem_specialUnitaryGroup_iff.mp u.property).1⟩,rfl⟩
  rintro ⟨U,hu⟩
  obtain ⟨u,h⟩ := correct_det hn U
  exact ⟨u,Subtype.ext ((h _).trans hu.symm)⟩

theorem push_ad (b : Fin n) (U : unitary (Mat n)) (X : Mat n) :
    push b (ad U X) = ad U (push b X) := by
  rw [push,push,scalar_eq,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,ad_exp,ad_C]

theorem push_orbit (b : Fin n) (X : Mat n) :
    push b '' Orbit X = Orbit (push b X) := by
  ext Y
  constructor
  · rintro ⟨_,⟨U,rfl⟩,rfl⟩
    exact ⟨U,push_ad _ _ _⟩
  rintro ⟨U,rfl⟩
  exact ⟨_,⟨U,rfl⟩,push_ad _ _ _⟩


def members (b : Fin n) (L : Law F S) (s : ℝ) :=
  {g : SU n | g.val ∈ push b '' sheet L s}

theorem single_class (b : Fin n) (L : Law F S) (s : ℝ) :
    ∃ g : SU n, members b L s = {a | IsConj g a} := by
  have hx : Tangent (L.r s • axis S) := sheet_tangent L (orbit_self _)
  refine ⟨patch b _ hx,?_⟩
  ext a
  simp only [members,Set.mem_setOf_eq,conj_iff (Fin.pos b),patch_val,sheet,push_orbit]

theorem sheet_coords (b : Fin n) (L : Law F S) :
    ∀ᶠ s in 𝓝 0, ∀ X ∈ sheet L s, NormalCoords b X :=
  sheet_small L (normal_coords b)

theorem members_iff {L : Law F S} (h : ∀ X ∈ sheet (F := F) (S := S) L s, NormalCoords b X)
    (hg : push b (pull b g.val) = g.val) :
    g ∈ members b L s ↔ pull b g.val ∈ sheet L s := by
  constructor
  · rintro ⟨X,hx,he⟩
    rwa [← he,(h _ hx).left.self_of_nhds]
  exact fun hx => ⟨_,hx,hg⟩
end
end HeatKernel.FirstFoot.Branches
