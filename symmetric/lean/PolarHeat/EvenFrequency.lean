/-
Every nonzero integer frequency of even sum dominates two units or a doubled unit.
-/
import PolarHeat.MiddlePrice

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

lemma abs_integer_one {t : ℝ} (hi : ∃ a : ℤ, t = a) (hn : t ≠ 0) : 1 ≤ |t| := by
  obtain ⟨a,rfl⟩ := hi
  have hp : 1 ≤ |a| := by have := abs_pos.mpr (show a ≠ 0 by exact_mod_cast hn); omega
  exact_mod_cast hp

lemma abs_ne_half {t : ℝ} (hi : ∃ a : ℤ, t = a) : |t| ≠ 1/2 := by
  intro h
  have hn : t ≠ 0 := by intro hz;rw [hz,abs_zero] at h;norm_num at h
  linarith [abs_integer_one hi hn]

lemma Chart.either (h : Chart r f) (hx : integerOn (half f) x) (hne : x ≠ 0) :
    (∃ i j, i ≠ j ∧ duad i j ≤ magnitude f x) ∨ ∃ i, twice i ≤ magnitude f x := by
  obtain ⟨ha,a,he⟩ := on_half.mp hx
  have hz : ∃ i, ⟪x,f i⟫ ≠ 0 := by
    by_contra! ht
    exact hne (h.coordinate_ext fun i => by simp [ht])
  obtain ⟨i,hi⟩ := hz
  by_cases ht : ∃ j, i ≠ j ∧ ⟪x,f j⟫ ≠ 0
  · obtain ⟨j,hij,hj⟩ := ht
    left
    refine ⟨i,j,hij,fun k => ?_⟩
    have bi := abs_integer_one (on_cube.mp ha _) hi
    have bj := abs_integer_one (on_cube.mp ha _) hj
    rcases eq_or_ne i k with rfl|e
    · simpa [duad,unit,hij.symm,magnitude] using bi
    rcases eq_or_ne j k with rfl|e'
    · simpa [duad,unit,hij,magnitude] using bj
    simp [duad,unit,e,e',magnitude]
  push Not at ht
  rw [sum_eq_single i (fun j _ hj => ht j hj.symm) (by simp)] at he
  have hh : (a:ℝ) ≠ 0 := fun ha => hi (by rw [he,ha,mul_zero])
  have hₐ := abs_integer_one ⟨a,rfl⟩ hh
  right
  refine ⟨i,fun j => ?_⟩
  by_cases hj : i = j
  · subst j
    simp [twice,unit,magnitude,he,abs_mul]
    linarith
  simp [twice,unit,hj,magnitude]

lemma extension_integral (hx : integerOn (extension f) x) (hi : integerOn (cube f) x) :
    integerOn (half f) x := on_extension.mpr ⟨hi,(on_extension.mp hx).2⟩

end
end PolarHeat.ClassicalType
