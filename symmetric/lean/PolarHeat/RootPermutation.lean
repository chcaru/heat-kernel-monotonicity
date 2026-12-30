/-
A stabilizer action inducing an involution of the flat permutes the restricted roots up to sign, preserving multiplicity.
-/
import PolarHeat.RootTransport
import PolarHeat.RootFrame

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

variable [FiniteDimensional ℝ T] (i : M.Root F)

variable {r : F ≃ₗᵢ[ℝ] F}

theorem reflected_index (hu : U ∈ M.K) (hr : ∀ v : F, M.action U v = r v) :
    ∃ j : M.Root F, (M.weight h j = r (M.weight h i) ∨ M.weight h j = -r (M.weight h i)) ∧
      finrank ℝ (M.joint i.1) ≤ finrank ℝ (M.joint j.1) := by
  let a := r (M.weight h i)
  let χ := square (F := F) a
  have ha : a ≠ 0 := fun he => M.weight_ne h i (r.injective (he.trans (map_zero r).symm))
  have hi : Function.Injective (M.action U) := (M.rotate hu).injective
  have he : M.joint χ ≠ ⊥ := by
    obtain ⟨z,hz,hn⟩ := M.witness i
    have hm : M.action U z ∈ M.joint χ := M.carries h hu hr hz
    intro hb
    rw [hb,Submodule.mem_bot] at hm
    exact hn (hi (hm.trans (map_zero _).symm))
  let j : M.Root F := ⟨χ,square_ne ha,he⟩
  refine ⟨j,square_sign ha ?_,?_⟩
  · funext ⟨v,w⟩
    exact (M.weight_eq h j v w).symm
  let f : M.joint i.1 →ₗ[ℝ] M.joint j.1 :=
    (((M.action U).toLinearMap.domRestrict (M.joint i.1))).codRestrict _
      (fun z => M.carries h hu hr z.2)
  have hf : Function.Injective f := fun _ _ hz => Subtype.ext (hi (congrArg Subtype.val hz))
  exact LinearMap.finrank_le_finrank_of_injective hf

variable [Fintype (M.Root F)]

theorem invariant (hu : U ∈ M.K) (hr : ∀ v : F, M.action U v = r v)
    (hi : Function.Involutive r) : PDE.InvariantMass (M.roots h) r := by
  choose p hp hm using fun j : M.Root F => M.reflected_index h j hu hr
  have hin : Function.Involutive p := by
    intro j
    apply M.weight_simple h
    rcases hp (p j) with e|e <;> rcases hp j with f|f <;>
      simp only [e,f,map_neg,hi _,neg_neg] <;> tauto
  let e : M.Root F ≃ M.Root F := ⟨p,p,hin,hin⟩
  intro g hg
  apply Fintype.sum_equiv e
  intro j
  change (M.roots h j).m * g (r (M.roots h j).a) =
    (M.roots h (p j)).m * g (M.roots h (p j)).a
  have he : (M.roots h j).m = (M.roots h (p j)).m := by
    have hm' := hm (p j)
    rw [hin j] at hm'
    exact congrArg Nat.cast (le_antisymm (hm j) hm')
  rw [he]
  congr 1
  change g (r ((Real.pi:ℝ)⁻¹ • M.weight h j)) =
    g ((Real.pi:ℝ)⁻¹ • M.weight h (p j))
  rcases hp j with f|f
  · rw [f,map_smul]
  rw [f,map_smul,smul_neg,hg]

end SymmetricPair
end
end PolarHeat
