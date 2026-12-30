/-
Change the coordinates of a flat without changing its image or its periods.
-/
import PolarHeat.FlatShift
import PolarHeat.ManyPaths

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

namespace LocalFlats
variable (M : LocalFlats X L)

def pull (c : ∀ v, v ∈ Λ ↔ A v ∈ L) : LocalFlats X Λ where
  charts a := {g | ∃ f ∈ M.charts a, g = f ∘ A}
  r := M.r
  positive := M.positive
  unique := M.unique
  joining := M.joining
  center := by
    rintro a _ ⟨f,hf,rfl⟩
    simpa using M.center a f hf
  small := by
    rintro a _ ⟨f,hf,rfl⟩ x y he
    have hh : ‖A x-A y‖ = ‖x-y‖ := by rw [← map_sub,A.norm_map]
    exact (M.small a f hf _ _ (hh.trans_lt he)).trans hh
  around a b h := by
    obtain ⟨f,hf,y,hy,he⟩ := M.around a b h
    exact ⟨f ∘ A,⟨f,hf,rfl⟩,A.symm y,by simpa using hy,by simpa using he⟩
  period := by
    rintro a _ ⟨f,hf,rfl⟩ x z hz
    simp only [Function.comp_apply,map_sub]
    exact M.period a f hf _ _ ((c z).mp hz)
  overlap := by
    rintro a _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ x y he
    obtain ⟨z,hz,h⟩ := M.overlap a f hf g hg (A x) (A y) he
    obtain ⟨z,rfl⟩ := A.surjective z
    rw [← map_sub,A.norm_map,A.norm_map] at h
    exact ⟨z,(c z).mpr hz,h⟩

end LocalFlats

namespace Transvection
variable {M : LocalFlats X L} (T : Transvection M) (c : ∀ v, v ∈ Λ ↔ A v ∈ L)

def pull : Transvection (M.pull c) where
  pole := T.pole
  chart := T.chart ∘ A
  mem := ⟨T.chart,T.mem,rfl⟩
  S := T.S

theorem pull_complete (h : M.CompleteChart T.chart) :
    (M.pull c).CompleteChart (T.pull c).chart := by
  intro x
  refine ⟨_,h (A x),?_⟩
  funext y
  simp [pull]

end Transvection
end
end PolarHeat
