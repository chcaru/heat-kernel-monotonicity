/-
A finite two-orbit certificate entails the mass formula and positivity on active groups.
-/
import PolarHeat.GridCount

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

structure Checked (w τ a b : Row n) (D S T : List (Row n)) : Prop where
  odd : Odd w D
  inside : ∀ α ∈ D, α ∈ S ++ T ∨ -α ∈ S ++ T
  once : noRepeat (S ++ T)
  low : Closed w D S
  high : Closed w D T
  first : Rises w τ a D S
  last : Rises w τ b D T

variable {s t : Row n}

theorem Checked.closed (h : Checked w τ s t D S T) : Closed w D (S ++ T) := by
  intro β hb α ha
  rcases List.mem_append.mp hb with hb|hb
  · obtain ⟨he,hd⟩ := h.low _ hb _ ha
    exact ⟨he,hd.imp (fun e => List.mem_append_left _ e) (fun e => List.mem_append_left _ e)⟩
  obtain ⟨he,hd⟩ := h.high _ hb _ ha
  exact ⟨he,hd.imp (fun e => List.mem_append_right _ e) (fun e => List.mem_append_right _ e)⟩

namespace Model
variable (h : Model R q ρ w u D)
include h

theorem positive (hc : Closed w D B) (hr : Rises w τ s D B) (ha : α ∈ D)
    (hb : α ∈ B ∨ -α ∈ B) : 0 < mult R (combine u s) := by
  have he := h.frame.active.mpr (h.root ha)
  rcases hb with he'|he'
  · rwa [← h.uniform hc hr he']
  rwa [← h.uniform hc hr he',combine_neg,mult_neg]

theorem sum (hc : Checked w τ s t D S T) {g : V → ℝ} (hg : Function.Even g) :
    mass R g = mult R (combine u s) * total u S g + mult R (combine u t) * total u T g := by
  have he (x) (hx : x ∈ roots R) : linear u (S ++ T) (atom x) = 1 := by
    obtain ⟨β,hb,rfl|rfl⟩ := h.covers hc.odd hc.closed hc.inside hx
    · exact one h.toBasis hc.once hb
    rw [atom_neg]
    exact one h.toBasis hc.once hb
  rw [rows _ he hg,append,LinearMap.add_apply,
    factor (fun _ hv => h.uniform hc.low hc.first hv),
    factor (fun _ hv => h.uniform hc.high hc.last hv)]

end Model

end Grid

end
end PolarHeat.Dynkin
