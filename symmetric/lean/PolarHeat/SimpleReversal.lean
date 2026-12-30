/-
A simple reflection preserves positivity except on its own ray, including a possible double.
-/
import PolarHeat.PositiveBase

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Oriented
variable (f : Oriented R q)
include f

theorem strip (ha : a ∈ base R q) (hx : x ∈ pos R q) :
    ∃ (n : ℕ) (y : V), x = (n:ℝ) • a + y ∧ ⟪y,a⟫ ≤ 0 ∧ (y = 0 ∨ 0 < ⟪y,q⟫) := by
  refine generate (q := q) (R := R) (P := fun x => ∃ (n : ℕ) (y : V),
    x = (n:ℝ) • a + y ∧ ⟪y,a⟫ ≤ 0 ∧ (y = 0 ∨ 0 < ⟪y,q⟫)) ?_ ?_ hx
  · intro b hb
    by_cases e : b = a
    · exact ⟨1,0,by simp [e]⟩
    exact ⟨0,b,by simp,f.obtuse hb ha e,Or.inr hb.1.2⟩
  rintro _ _ ⟨n,y,rfl,hy,py⟩ ⟨m,z,rfl,hz,pz⟩
  refine ⟨n+m,y+z,by rw [Nat.cast_add,add_smul];abel,?_,?_⟩
  · rw [inner_add_left]; exact add_nonpos hy hz
  rcases py with rfl|py
  · simpa
  rcases pz with rfl|pz
  · simp [py]
  exact Or.inr (by rw [inner_add_left];exact add_pos py pz)

theorem reversal (ha : a ∈ base R q) (hx : x ∈ pos R q) (hr : -reflect a x ∈ pos R q) :
    x = a ∨ x = (2:ℝ) • a := by
  obtain ⟨n,y,hy,ey,py⟩ := f.strip ha hx
  obtain ⟨m,z,hz,ez,pz⟩ := f.strip ha hr
  have he : y+z = (height a x - n - m) • a := by
    rw [reflect_eq] at hz
    rw [show y = x - (n:ℝ) • a by rw [hy];abel,
        show z = -(x-height a x • a) - (m:ℝ) • a by rw [hz];abel]
    module
  have hl : height a x - n - m ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (show 0 < ⟪a,a⟫ by rw [real_inner_self_eq_norm_sq];exact pow_pos (norm_pos_iff.mpr (f.ne ha.1.1)) _)
    rw [← real_inner_smul_left,← he,inner_add_left]
    exact add_nonpos ey ez
  have hp : y = 0 := by
    rcases py with e|py
    · exact e
    have hu : 0 ≤ ⟪z,q⟫ := pz.elim (fun e => by simp [e]) le_of_lt
    have hd := mul_nonpos_of_nonpos_of_nonneg hl ha.1.2.le
    rw [← real_inner_smul_left,← he,inner_add_left] at hd
    linarith
  rw [hp,add_zero] at hy
  have hn : n ≠ 0 := fun e => f.ne hx.1 (by simpa [e] using hy)
  rcases f.multiple ha.1.1 hn (hy ▸ hx.1) with rfl|rfl <;> simp [hy]

end Oriented

end
end PolarHeat.Dynkin
