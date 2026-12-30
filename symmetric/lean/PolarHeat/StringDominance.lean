/-
Use the nearer endpoint in the positive-root order after any Weyl transformation.
-/
import PolarHeat.OrbitOrder

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

lemma inside_height (hj : n < steps a v) : (n:ℝ) + 1 < height a v := by
  unfold steps at hj
  have ha : 0 < ⌊height a v⌋₊ := by omega
  have he := Nat.floor_le ((Nat.floor_pos.mp ha).trans' zero_le_one)
  exact lt_of_lt_of_le (by exact_mod_cast (show n + 1 < ⌊height a v⌋₊ by omega)) he

lemma step_integral (p : CentralForm R L) (hv : integerOn L v) (i : ι) (n : ℕ) :
    integerOn L (step (R i).a v n) := by
  intro x hx
  obtain ⟨k,hk⟩ := hv x hx
  obtain ⟨m,hm⟩ := p.upper i x hx
  exact ⟨k-(n+1)*m,by rw [step,inner_sub_left,real_inner_smul_left,hk,hm];push_cast;rfl⟩

variable [Fintype ι]

lemma Below.step_bound (h : Below R q v u) (p : CentralForm R L) (f : Oriented R q)
    (hv : integerOn L v) (i : ι) (hj : n < steps (R i).a v) :
    Below R q (step (R i).a v n) u := by
  intro g
  let a := (R i).a
  have ha : a ∈ roots R := ⟨i,.inl rfl⟩
  have h₁ : ∃ m : ℤ, (n:ℝ)+1 = m := ⟨(n:ℤ)+1,by simp⟩
  change u - g.val (step a v n) ∈ cone R q
  rcases f.sign (group.root f g ha) with hy|hy
  · rw [step,map_sub,map_smul,sub_sub_eq_add_sub,add_sub_right_comm]
    exact (cone R q).add_mem (h g) (cone_positive hy h₁ (by positivity))
  have he : u - g.val (reflect a v) ∈ cone R q := h (g * generator R i)
  have h₂ : ∃ m : ℤ, height a v - ((n:ℝ)+1) = m := by
    obtain ⟨j,hj⟩ := root_height p hv ha
    obtain ⟨k,hk⟩ := h₁
    exact ⟨j-k,by rw [hj,hk,Int.cast_sub]⟩
  have ht := cone_positive hy h₂ (sub_nonneg.mpr (inside_height hj).le)
  have hd : u - g.val (step a v n) = (u - g.val (reflect a v)) +
      (height a v - ((n:ℝ)+1)) • (-g.val a) := by
    rw [step,reflect_eq,map_sub,map_sub,map_smul,map_smul]
    module
  rw [hd]
  exact (cone R q).add_mem he ht

end
end PolarHeat.Harmonic
