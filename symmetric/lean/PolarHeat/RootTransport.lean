/-
The stabilizer intertwines the Lie triples and carries root spaces to the corresponding transported root spaces.
-/
import PolarHeat.RestrictedWeights
import PolarHeat.PolarConjugation

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

theorem conj_bracket (hu : U ∈ M.G) (A B : H →L[ℝ] H) :
    conj U ⁅A,B⁆ = ⁅conj U A,conj U B⁆ := by
  rw [Ring.lie_def,Ring.lie_def,← M.conj_prod hu,← M.conj_prod hu]
  simp only [conj,mul_sub,sub_mul]

theorem jac_action (hu : U ∈ M.K) (v w z : T) :
    M.jac (M.action U v) (M.action U w) (M.action U z) = M.action U (M.jac v w z) := by
  apply M.inj
  rw [M.P_jac,M.P_action hu,M.P_action hu,M.P_action hu,M.P_action hu,M.P_jac]
  exact ((M.conj_bracket hu.1 ⁅M.P w,M.P z⁆ (M.P v)).trans
    (by rw [M.conj_bracket hu.1];rfl)).symm

def square (a : F) := fun p : F × F => ⟪a,p.1⟫ * ⟪a,p.2⟫

theorem square_ne {a : F} (ha : a ≠ 0) : square (F := F) a ≠ 0 := by
  intro he
  have hm := congrFun he (a,a)
  exact mul_ne_zero (inner_self_ne_zero.mpr ha) (inner_self_ne_zero.mpr ha) hm

theorem square_sign {a b : F} (ha : a ≠ 0) (he : square (F := F) b = square a) :
    b = a ∨ b = -a := by
  have hn := inner_self_ne_zero (𝕜 := ℝ) |>.mpr ha
  have hs : ⟪b,a⟫^2 = ⟪a,a⟫^2 := by rw [sq,sq]; exact congrFun he (a,a)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hp
  · left
    apply ext_inner_right ℝ
    intro v
    have hi : ⟪b,a⟫ * ⟪b,v⟫ = ⟪a,a⟫ * ⟪a,v⟫ := congrFun he (a,v)
    rw [hp] at hi
    exact mul_left_cancel₀ hn hi
  right
  apply ext_inner_right ℝ
  intro v
  have hi : ⟪b,a⟫ * ⟪b,v⟫ = ⟪a,a⟫ * ⟪a,v⟫ := congrFun he (a,v)
  rw [hp,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at hi
  rw [inner_neg_left]
  exact mul_left_cancel₀ hn hi

variable [FiniteDimensional ℝ T] {r : F ≃ₗᵢ[ℝ] F}

theorem carries (hu : U ∈ M.K) (hr : ∀ v : F, M.action U v = r v)
    {i : M.Root F} {z : T} (hz : z ∈ M.joint i.1) :
    M.action U z ∈ M.joint (square (F := F) (r (M.weight h i))) := by
  rw [M.mem_joint]
  intro v w
  obtain ⟨v,rfl⟩ := r.surjective v
  obtain ⟨w,rfl⟩ := r.surjective w
  rw [← hr,← hr,M.jac_action hu,M.root_eq h i hz,map_smul,square,
    r.inner_map_map,r.inner_map_map]

end SymmetricPair
end
end PolarHeat
