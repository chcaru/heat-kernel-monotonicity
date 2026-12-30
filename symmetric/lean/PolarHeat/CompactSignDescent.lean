/-
A well-defined sign on a preconnected space is constant when computed on compact representatives.
-/
import PolarHeat.CompactSignFibres

open Filter Set
open scoped Topology

namespace PolarHeat.CartanMatrix
noncomputable section

variable {Z W Y : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace Y] [T2Space Y]
    {p : W → Y} {q : Z → Y} {f : Z → W → ℝ}

theorem positive_fibres (hp : Continuous p) (hq : Continuous q) (hf : Continuous (Function.uncurry f))
    (hs : ∀ z, ∃ w, p w = q z)
    (he : ∀ z w, p w = q z → f z w = 1 ∨ f z w = -1)
    (hu : ∀ z u w, p u = q z → p w = q z → f z u = f z w)
    (h₀ : ∃ z w, p w = q z ∧ f z w = 1) :
    ∀ z w, p w = q z → f z w = 1 := by
  let A := {z | ∃ w, p w = q z ∧ f z w = 1}
  have hc : IsClopen A := by
    have hh : Aᶜ = {z | ∃ w, p w = q z ∧ f z w = -1} := by
      ext z
      constructor
      · intro h
        obtain ⟨w,hw⟩ := hs z
        exact ⟨_,hw,(he z w hw).resolve_left (fun h₁ => h ⟨_,hw,h₁⟩)⟩
      rintro ⟨w,hw,h₁⟩ ⟨u,gu,g₁⟩
      linarith [hu z u w gu hw]
    exact ⟨closed_fibre hp hq hf _,
      isClosed_compl_iff.mp (by rw [hh];exact closed_fibre hp hq hf _)⟩
  intro z w h
  have hz : z ∈ A := (hc.eq_univ h₀).symm ▸ mem_univ z
  obtain ⟨u,g,hg⟩ := hz
  exact (hu z w u h g).trans hg

end
end PolarHeat.CartanMatrix
