/-
The other sheet and the kernel over the identity.
-/
import SpinCover.SpinCompact

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

theorem blade_minus (hn : 0 < n) :
    ∃ z : Blades n, rep z = -1 := by
  apply (rep_range (T := realStructure n) _).mpr
  refine ⟨by simp,by simp,by simp,?_⟩
  change LinearMap.det (-(LinearMap.id : AlgebraSpace n →ₗ[ℂ] AlgebraSpace n)) = 1
  have he : Even (Module.finrank ℂ (AlgebraSpace n)) := by
    rw [finrank_euclideanSpace,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact even_two.pow_of_ne_zero hn.ne'
  rw [← neg_one_smul ℂ (LinearMap.id : AlgebraSpace n →ₗ[ℂ] AlgebraSpace n),
    LinearMap.det_smul,he.neg_one_pow,LinearMap.det_id,one_mul]

def Deck (z : GroupEl n) := cover z = 1 ∧ rep (blade z) = -1

theorem has_deck (hn : 0 < n) : ∃ z : GroupEl n, Deck z := by
  obtain ⟨a,ha⟩ := blade_minus hn
  have h : Rotates (1,a) := by
    refine ⟨fun i => ?_,fun x => ?_⟩ <;> simp [ha]
  exact ⟨⟨(1,a),h⟩,rfl,ha⟩

theorem Deck.ne {z : GroupEl n} (hz : Deck z) : z ≠ 1 := by
  intro h
  have he := hz.2
  rw [h,map_one,rep_one] at he
  have hs := congrArg (fun P : Op (AlgebraSpace n) => P (word (nil n)) (nil n)) he
  norm_num [word] at hs

theorem Deck.square {z : GroupEl n} (hz : Deck z) : z*z = 1 := by
  apply ext
  · simp [hz.1]
  simp [hz.2]

theorem Deck.central {z : GroupEl n} (hz : Deck z) (g : GroupEl n) : z*g = g*z := by
  apply ext
  · simp [hz.1]
  simp [hz.2]

theorem blade_scalar {a : Blades n} {c : ℂ} (h : rep a = c • (1 : Op (AlgebraSpace n))) :
    c = 1 ∨ c = -1 := by
  have hf := rep_fixed a
  rw [h,(realStructure n).twist_smul,(realStructure n).twist_one] at hf
  have hr := smul_left_injective ℂ (one_ne_zero (α := Op (AlgebraSpace n))) hf
  have hu := rep_left a
  rw [h,star_smul,star_one,← starRingEnd_apply,hr,smul_mul_assoc,mul_smul_comm,one_mul,
    smul_smul] at hu
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [one_pow,sq]
  exact smul_left_injective ℂ (one_ne_zero (α := Op (AlgebraSpace n)))
    (hu.trans (one_smul ℂ _).symm)

theorem kernel (hn : Even n) {z : GroupEl n} (hz : Deck z) {g : GroupEl n} :
    cover g = 1 ↔ g = 1 ∨ g = z := by
  refine ⟨fun he => ?_,fun h => h.elim (fun h => by rw [h,map_one]) (fun h => h ▸ hz.1)⟩
  have hl (i) : rep (blade g) * L i = L i * rep (blade g) := by
    simpa [he] using on_vectors g (e i)
  obtain ⟨c,hc⟩ := scalar hn _ hl (regular_right g)
  rcases blade_scalar hc with rfl | rfl
  · exact Or.inl (ext (he.trans (map_one cover).symm) (by rw [hc,one_smul,map_one,rep_one]))
  exact Or.inr (ext (he.trans hz.1.symm) (by rw [hc,neg_one_smul,hz.2]))
end
end HeatKernel.Spin
