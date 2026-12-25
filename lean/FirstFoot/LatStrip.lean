/-
In a complete set of turn derivatives one can remove the exponential in each cluster.
-/
import FirstFoot.LatProduct

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {r : Orders n} {u : Vec n}

def Complete (r : Orders n) (u : Vec n) : Prop :=
  ∀ i k, k < r i → ∃ j, u j = u i ∧ r j = k

def functional (A : Table n) (i : Fin n) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun v := det (Function.update A i (v ∘ consecutive n))
  map_add' v w := Matrix.detRowAlternating.map_update_add A i
    (v ∘ consecutive n) (w ∘ consecutive n)
  map_smul' c v := Matrix.detRowAlternating.map_update_smul A i c (v ∘ consecutive n)

def partialRows (σ : ℕ) (r : Orders n) (u : Vec n) (t x : ℝ)
    (S : Finset (Fin n)) : Table n :=
  fun i => if i ∈ S then pureColumn σ (u i) t x (r i) ∘ consecutive n
    else column σ (u i) t x (r i) ∘ consecutive n

theorem strip_one (σ : ℕ) (hc : Complete r u) (t x : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hm : ∀ j ∈ S, r i ≤ r j) :
    det (partialRows σ r u t x S) = det (partialRows σ r u t x (S.erase i)) := by
  let A := partialRows σ r u t x S
  have hh := triangular σ (u i) t x (r i) (functional A i)
  have ht : ∀ k < r i, functional A i (column σ (u i) t x k) = 0 := by
    intro k hk
    obtain ⟨j,hj,hr⟩ := hc i k hk
    have hn : j ∉ S := fun h => hk.not_ge ((hm j h).trans_eq hr)
    have he : column σ (u i) t x k ∘ consecutive n = A j := by
      simp only [A,partialRows,if_neg hn,hj,hr]
    change det (Function.update A i _) = 0
    rw [he]
    exact Radial.repeated_row _ _ _ (ne_of_mem_of_not_mem hi hn).symm
  have hs : Function.update A i (column σ (u i) t x (r i) ∘ consecutive n) =
      partialRows σ r u t x (S.erase i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [partialRows]
    rw [Function.update_of_ne h]
    simp only [A,partialRows,mem_erase,ne_eq,h,not_false_eq_true,true_and]
  have he := hh ht
  change det (Function.update A i _) = det (Function.update A i _) at he
  rw [hs,show pureColumn σ (u i) t x (r i) ∘ consecutive n = A i by
    simp [A,partialRows,hi],Function.update_eq_self] at he
  exact he.symm

end Lattice

end
end HeatKernel.FirstFoot
