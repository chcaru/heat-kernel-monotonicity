/-
The same chain rule for the group sum of squares.
-/
import ClassicalGroups.RadialChain
import ClassicalGroups.BlockEigen

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {m : ℕ} {T : Anti E} {F : Coord m → ℝ} {u : Fin m → group T → ℝ}
  {Y : Op E}

omit [FiniteDimensional ℂ E] in
theorem regular_chain (hf : ContDiff ℝ 2 F) (hu : ∀ i, Regular 2 (u i)) :
    Regular 2 (fun P => F (fun i => u i P)) := by
  choose U hU he using hu
  refine ⟨fun A => F (fun i => U i A),hf.comp (contDiff_pi.mpr hU),fun P => ?_⟩
  simp only [he]

theorem second_along {f : group T → ℝ} (hf : Regular 2 f) (h : Y ∈ T.lie) (P : group T) :
    along h (along h f) P =
      deriv (fun s => deriv (fun t => f (P * ray h t)) s) 0 := by
  have he (s) := ((hf.lower (by norm_num : (1:WithTop ℕ∞) ≤ 2)).deriv h P s).deriv
  simp_rw [he]
  rfl

theorem group_chain_part (hf : ContDiff ℝ 2 F) (hu : ∀ i, Regular 2 (u i))
    (h : Y ∈ T.lie) (P : group T) :
    along h (along h (fun Q => F (fun i => u i Q))) P =
    (∑ i, dir F i (fun j => u j P) * along h (along h (u i)) P) +
      1 * ∑ i, ∑ j, second F i j (fun l => u l P) * (along h (u i) P * along h (u j) P) := by
  let U := fun s i => u i (P * ray h s)
  let V := fun s i => along h (u i) (P * ray h s)
  have hd (i) : HasDerivAt (fun s => 1 * V s i) (along h (along h (u i)) P) 0 := by
    simpa only [ray_zero,mul_one,one_mul,V] using
      (Regular.step (k := 1) (hu i) h).deriv h P 0
  have he := weighted_chain hf (fun _ => 1) U V 0
    (fun s i => ((hu i).lower (by norm_num : (1:WithTop ℕ∞) ≤ 2)).deriv h P s) _ hd
  rw [second_along (regular_chain hf hu)]
  simpa only [U,V,ray_zero,mul_one,one_mul] using he.deriv

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Op E}

theorem Axes.chain (h : Axes T X) (hf : ContDiff ℝ 2 F) (hu : ∀ i, Regular 2 (u i))
    (P : group T) : h.laplacian (fun Q => F (fun i => u i Q)) P =
      secondSum F (fun j => u j P) (fun i => h.laplacian (u i) P)
        (fun i j => h.gamma (u i) (u j) P) := by
  unfold laplacian
  simp_rw [group_chain_part hf hu]
  rw [chain_sum F _ _ (fun a i => along (h.tangent a) (along (h.tangent a) (u i)) P)
    (fun a i => along (h.tangent a) (u i) P)]
  simp only [one_mul,gamma]
end Polar
end
end HeatKernel.ClassicalGroups
