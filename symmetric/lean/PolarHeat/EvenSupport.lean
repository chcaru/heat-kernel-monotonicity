/-
Small integral weights of even sum have an even number of unit entries.
-/
import PolarHeat.MixedCandidates

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

lemma small_magnitude (hh : ∃ a : ℤ, s = a) (hs : |s| < 2) :
    |s| = (if s ≠ 0 then 1 else 0) ∧
    (if s ≠ 0 then 1 else 0) = s + 2 * (if s < 0 then 1 else 0) := by
  obtain ⟨a,rfl⟩ := hh
  have h : |a| < 2 := by exact_mod_cast hs
  have ht : a = -1 ∨ a = 0 ∨ a = 1 := by have := abs_lt.mp h;omega
  rcases ht with rfl|rfl|rfl <;> norm_num

lemma even_support (hx : integerOn (half f) x) (hl : ∀ i, magnitude f x i < 2) :
    ∃ p : Finset (Fin (n+1)), Even #p ∧ ∀ i, magnitude f x i = if i ∈ p then 1 else 0 := by
  obtain ⟨hc,z,hz⟩ := on_half.mp hx
  let p := univ.filter fun i => ⟪x,f i⟫ ≠ 0
  let q := univ.filter fun i => ⟪x,f i⟫ < 0
  have he (i) := small_magnitude (on_cube.mp hc i) (hl i)
  have hh : (#p:ℝ) = 2*(z:ℝ) + 2*(#q:ℝ) := by
    rw [show p = _ from rfl,show q = _ from rfl,← sum_boole,← sum_boole,← hz,mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (he i).2
  have hy : (#p:ℤ) = 2*z + 2*(#q:ℤ) := by exact_mod_cast hh
  exact ⟨p,Nat.even_iff.mpr (by omega),fun i => by simpa [p,magnitude] using (he i).1⟩

lemma double_lower (hi : 2 ≤ magnitude f x i) : twice i ≤ magnitude f x := by
  intro j
  rcases eq_or_ne i j with rfl|he
  · simpa [twice,unit] using hi
  simp [twice,unit,he,magnitude]

end
end PolarHeat.ClassicalType
