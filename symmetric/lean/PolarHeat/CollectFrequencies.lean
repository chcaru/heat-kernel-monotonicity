/-
Collect repeated frequencies, include both signs and discard zero coefficients.
-/
import PolarHeat.EvenAtoms

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

namespace Packet
variable (A : Packet V)


omit [InnerProductSpace ℝ V] in
theorem collect {τ : Type} (I : Finset τ) (a : τ → ℝ) (u : τ → V)
    (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∃ A : Packet V, ∀ g, Function.Even g → A.weight g = ∑ i ∈ I, a i * g (u i) := by
  classical
  let S := I.image u ∪ I.image fun i => -u i
  let b v := ∑ i ∈ I, a i / 2 * pairAt (u i) v
  have hb (v) : 0 ≤ b v :=
    sum_nonneg fun i hi => mul_nonneg (div_nonneg (ha _ hi) two_pos.le) (pair_nonneg ..)
  have he : Function.Even b := fun v => sum_congr rfl fun i _ =>
    congrArg _ (pair_even (u i) v)
  have ho (v) (hv : v ∉ S) : b v = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have h₁ : u i ≠ v := fun e => hv (mem_union_left _ (mem_image.mpr ⟨i,hi,e⟩))
    have h₂ : u i ≠ -v := fun e => hv (mem_union_right _ (mem_image.mpr ⟨i,hi,neg_eq_iff_eq_neg.mpr e⟩))
    simp [pairAt,h₁,h₂]
  let A : Packet V := {
    S := S.filter (fun v => b v ≠ 0)
    c := b
    even := he
    pos := fun v hv => lt_of_le_of_ne (hb v) (mem_filter.mp hv).2.symm
    outside := fun v hv => by
      by_cases h : v ∈ S
      · exact by_contra (fun e => hv (mem_filter.mpr ⟨h,e⟩))
      exact ho v h }
  refine ⟨A,fun g hg => ?_⟩
  have hs : A.weight g = ∑ v ∈ S, b v * g v :=
    sum_subset (filter_subset _ S) fun v _ hv => by rw [A.outside v hv,zero_mul]
  rw [hs]
  simp only [b,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hp : u i ∈ S := mem_union_left _ (mem_image_of_mem _ hi)
  have hn : -u i ∈ S := mem_union_right _ (mem_image_of_mem (fun i => -u i) hi)
  rw [← mul_sum,atoms hp hn,hg (u i)];ring

theorem cosines {τ : Type} (I : Finset τ) (a : τ → ℝ) (u : τ → V)
    (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∃ A : Packet V, ∀ x, A.poly x = ∑ i ∈ I, a i * wave (u i) x := by
  obtain ⟨P,h⟩ := collect I a u ha
  refine ⟨P,fun x => h (fun v => wave v x) ?_⟩
  intro v; simp [wave]

end Packet
end
end PolarHeat.Harmonic
