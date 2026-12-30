/-
Uniform C² control at order two on every compact subset admitting ordinary interior expansions.
-/
import PolarHeat.SpatialCongruence

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

theorem off_bound [FiniteDimensional ℝ V] {S : Set V} (h : IsCompact S)
    (hS : ∀ y ∈ S, Nonempty (InteriorAt R y G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ S, ContDiffAt ℝ 2 (offError R G t) y ∧
      Spatial.size (offError R G t) y ≤ C * t^2 := by
  refine h.induction_on (p := fun s => ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ y ∈ s, ContDiffAt ℝ 2 (offError R G t) y ∧
        Spatial.size (offError R G t) y ≤ C * t^2)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro _ _ hs ⟨C,hC,hb⟩
    exact ⟨C,hC,hb.mono fun t ht y hy => ht y (hs hy)⟩
  · rintro _ _ ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
    refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
    filter_upwards [ha,hb] with t h₁ h₂ y hy
    rcases hy with hy|hy
    · exact ⟨(h₁ y hy).1,(h₁ y hy).2.trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _))⟩
    exact ⟨(h₂ y hy).1,(h₂ y hy).2.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _))⟩
  intro x hx
  obtain ⟨a⟩ := hS x hx
  obtain ⟨C,hC,hb⟩ := a.off_local
  obtain ⟨P,hP,U,hU,he⟩ := eventually_prod_iff.mp hb
  exact ⟨{y | U y},mem_nhdsWithin_of_mem_nhds hU,C,hC,hP.mono fun _ ht _ hy => he ht hy⟩

end
end PolarHeat.Riemann
