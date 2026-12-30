/-
A fork is reduced with constant multiplicity, including the extra branch.
-/
import PolarHeat.SimpleGram

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n m l i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Prong
variable (h : Prong R q m l v b) (f : Frame R q)
include h f

theorem extra_data : ‖b‖^2 = ‖v 0‖^2 ∧ mult R b = mult R (v 0) ∧ (2:ℝ) • b ∉ roots R := by
  have hm : m ≤ m+l := by omega
  obtain ⟨hs,_,he,hd,_⟩ := f.pair_data h.extra.1.1 (h.vertex _ hm).1.1 h.touch
  obtain ⟨hs',he'⟩ := h.equal f hm
  exact ⟨hs.trans hs',he.trans he',hd⟩

theorem weight (hx : x ∈ base R q) : mult R x = mult R (v 0) := by
  rcases h.full _ hx with rfl|⟨i,hi,rfl⟩
  · exact (h.extra_data f).2.1
  exact (h.equal f hi).2

theorem reduced_at (hp : 0 < m+l) (hx : x ∈ base R q) : (2:ℝ) • x ∉ roots R := by
  rcases h.full _ hx with rfl|⟨i,hi,rfl⟩
  · exact (h.extra_data f).2.2
  exact h.reduced f hp hi

theorem uniform (hp : 0 < m+l) (hx : x ∈ roots R) : mult R x = mult R (v 0) := by
  refine f.orbit (P := fun y => mult R y = mult R (v 0)) (fun _ => h.weight f)
    (fun _ ha h2 => (h.reduced_at f hp ha h2).elim) ?_ ?_ hx
  · intro y hy
    rwa [mult_neg]
  intro y hy z _ hz
  rwa [f.invariant hy.1.1]

theorem side (he : ‖v 0‖^2 = 2*ρ) (hi : i ≤ m+l) :
    ⟪b,v i⟫ = if i = m then -ρ else 0 := by
  split
  · subst i
    have e := h.touch.metric (f.ne h.extra.1.1) (f.ne (h.vertex m hi).1.1)
    linarith [e.1,(h.extra_data f).1]
  exact h.away _ hi (by assumption)

end Prong

end
end PolarHeat.Dynkin
