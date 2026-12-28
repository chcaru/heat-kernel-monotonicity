/-
The rank-k orthogonal-projector model of the complex Grassmannian.
-/
import ClassicalGroups.SpectralSizes

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


def Grass (n k : ℕ) := {X : Mat n | X.IsHermitian ∧ X * X = X ∧ X.rank = k}

theorem P_rank (S : Finset (Fin n)) : (P S).rank = S.card := by
  rw [P,Matrix.rank_diagonal,Fintype.card_subtype]
  congr 1
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem ad_rank (U : unitary (Mat n)) (X : Mat n) : (ad U X).rank = X.rank :=
  le_antisymm (ad_rank_le _ _) (by simpa only [back] using ad_rank_le (star U) (ad U X))

theorem projector_spectral (hx : X.IsHermitian) (h : X*X=X) :
    ∃ T : Finset (Fin n), X ∈ Orbit (P T) := by
  let U : unitary (Mat n) := hx.eigenvectorUnitary
  let d : Fin n → ℂ := RCLike.ofReal ∘ hx.eigenvalues
  have he : X = ad U (Matrix.diagonal d) := hx.spectral_theorem
  have he' : ad (star U) X = Matrix.diagonal d := by rw [he,back]
  have hs : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [← he',ad_mul,h]
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_diagonal_iff] at hs
  refine ⟨univ.filter fun i => d i ≠ 0,U,he.trans (congrArg _ ?_)⟩
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro i
  by_cases hi : d i = 0
  · simp [hi]
  simpa [hi] using mul_left_cancel₀ hi ((hs i).trans (mul_one _).symm)

theorem grassmannian (S : Finset (Fin n)) : Grass n S.card = Orbit (P S) := by
  ext X
  constructor
  · rintro ⟨hx,h,hr⟩
    obtain ⟨T,U,rfl⟩ := projector_spectral hx h
    rw [ad_rank,P_rank] at hr
    exact (ad_orbit _ _ _).mpr (P_orbit hr)
  rintro ⟨U,rfl⟩
  refine ⟨?_,by rw [ad_mul,project],by rw [ad_rank,P_rank]⟩
  change star (ad U (P S)) = _
  rw [ad_eq,star_mul,star_mul,star_star,project_star,mul_assoc]


def firstSpace (n k : ℕ) (r : ℝ) (X : Mat n) :=
  ((r:ℂ)*period)⁻¹ • X + ((k:ℂ)/n) • (1:Mat n)

theorem period_ne (hr : r ≠ 0) : (r:ℂ)*period ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) nonzero_period

theorem ad_affine (U : unitary (Mat n)) (k : ℕ) (r : ℝ) (X : Mat n) :
    ad U (affine n k r X) = affine n k r (ad U X) := by
  rw [affine,ad_C,map_sub,ad_C,ad_one,affine]

theorem axis_image (S : Finset (Fin n)) (r : ℝ) :
    affine n S.card r '' Grass n S.card = Orbit (r • axis S) := by
  rw [grassmannian,← affine_eq]
  ext X
  constructor
  · rintro ⟨Y,⟨U,rfl⟩,rfl⟩
    exact ⟨U,(ad_affine _ _ _ _).symm⟩
  rintro ⟨U,rfl⟩
  exact ⟨_,⟨U,rfl⟩,(ad_affine _ _ _ _).symm⟩

theorem projector_model (S : Finset (Fin n)) (hr : r ≠ 0) :
    ContDiff ℝ ∞ (affine n S.card r) ∧ ContDiff ℝ ∞ (firstSpace n S.card r) ∧
    Function.LeftInverse (firstSpace n S.card r) (affine n S.card r) ∧
    Function.RightInverse (firstSpace n S.card r) (affine n S.card r) ∧
    affine n S.card r '' Grass n S.card = Orbit (r • axis S) := by
  refine ⟨by unfold affine; fun_prop,by unfold firstSpace; fun_prop,?_,?_,axis_image _ _⟩
  · intro X
    rw [firstSpace,affine,inv_smul_smul₀ (period_ne hr),sub_add_cancel]
  intro X
  rw [affine,firstSpace,add_sub_cancel_right,smul_inv_smul₀ (period_ne hr)]
end
end HeatKernel.FirstFoot.Branches
