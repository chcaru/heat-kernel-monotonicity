/-
Every commuting subspace of transvections is contained in a self-centralizing flat.
-/
import PolarHeat.CommutingJacobi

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
variable {F : Submodule ℝ T}

theorem enlarge (hf : M.Abelian F) (hv : ∀ w ∈ F, Commute (M.P v) (M.P w)) :
    M.Abelian (F ⊔ ℝ ∙ v) := by
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_sup.mp hy
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hb
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hd
  rw [map_add,map_add,map_smul,map_smul]
  exact ((hf a ha c hc).add_right ((hv a ha).symm.smul_right t)).add_left
    (((hv c hc).add_right ((Commute.refl _).smul_right t)).smul_left s)

variable [FiniteDimensional ℝ T]

theorem extend (hf : M.Abelian F) : ∃ D, F ≤ D ∧ M.Flat D := by
  classical
  let P := fun n : ℕ => ∃ D : Submodule ℝ T, F ≤ D ∧ M.Abelian D ∧ finrank ℝ D = n
  obtain ⟨D,hf',hd,he⟩ := Nat.findGreatest_spec (P := P)
    (F.finrank_le) ⟨F,le_rfl,hf,rfl⟩
  refine ⟨D,hf',hd,fun v hv => ?_⟩
  let U := D ⊔ ℝ ∙ v
  have hu : P (finrank ℝ U) := ⟨U,hf'.trans le_sup_left,M.enlarge hd hv,rfl⟩
  have hl : finrank ℝ U ≤ finrank ℝ D := he.symm ▸ Nat.le_findGreatest U.finrank_le hu
  have hi : D = U := Submodule.eq_of_le_of_finrank_le le_sup_left hl
  exact (span_singleton_le_iff_mem _ _).mp (hi.symm ▸ (show ℝ ∙ v ≤ U from le_sup_right))

theorem flat_through (v : T) : ∃ F : Submodule ℝ T, v ∈ F ∧ M.Flat F := by
  have hv : M.Abelian (ℝ ∙ v) := by
    intro x hx y hy
    obtain ⟨s,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
    rw [map_smul,map_smul]
    exact ((Commute.refl _).smul_left s).smul_right t
  obtain ⟨D,hD,hf⟩ := M.extend hv
  exact ⟨D,(span_singleton_le_iff_mem _ _).mp hD,hf⟩

end SymmetricPair
end
end PolarHeat
