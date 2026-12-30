/-
Existence and uniqueness of the highest root by height maximization.
-/
import PolarHeat.PositiveSupport
import PolarHeat.DominanceStrict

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

namespace Alcove

variable [Fintype ι]

/-- The order uses the integral simple-root monoid, also for nonreduced systems. -/
def Highest (R : ι → Factor V) (q x : V) :=
  x ∈ pos R q ∧ ∀ y ∈ pos R q, x-y ∈ cone R q

lemma raise (f : Oriented R q) (hx : x ∈ pos R q) (ha : a ∈ pos R q)
    (hn : ⟪x,a⟫ < 0) : x+a ∈ pos R q := by
  have e : x ≠ -a := by
    intro h
    have := hx.2
    rw [h,inner_neg_left] at this
    linarith [ha.2]
  have h := f.difference hx.1 (Dynkin.neg ha.1) e (by rw [inner_neg_right]; linarith)
  exact ⟨by rwa [sub_neg_eq_add] at h,by rw [inner_add_left];exact add_pos hx.2 ha.2⟩

lemma maximal_dominant (f : Oriented R q) (hx : x ∈ pos R q)
    (hm : ∀ y ∈ pos R q, ⟪y,q⟫ ≤ ⟪x,q⟫) : Dominant R q x := by
  intro a ha
  by_contra! hn
  have h := hm _ (raise f hx ha hn)
  rw [inner_add_left] at h
  linarith [ha.2]

lemma maximum (f : Dynkin.Frame R q) (hx : x ∈ pos R q)
    (hm : ∀ y ∈ pos R q, ⟪y,q⟫ ≤ ⟪x,q⟫) : Highest R q x := by
  have dx := maximal_dominant f.toOriented hx hm
  refine ⟨hx,?_⟩
  intro z hz
  by_contra he
  let s := {y | y ∈ pos R q ∧ x-y ∉ cone R q}
  have hs : s.Finite := Dynkin.finite.subset (fun _ h => h.1.1)
  obtain ⟨y,hy,hmax⟩ := hs.isCompact.exists_isMaxOn ⟨z,hz,he⟩
    (f := fun t => ⟪t,q⟫) (by fun_prop)
  have dy : Dominant R q y := by
    intro a ha
    by_contra! hn
    have h : y+a ∈ s := by
      refine ⟨raise f.toOriented hy.1 ha hn,fun h => hy.2 ?_⟩
      rw [← sub_sub] at h
      simpa using (cone R q).add_mem h (positive ha)
    have le : ⟪y+a,q⟫ ≤ ⟪y,q⟫ := hmax h
    rw [inner_add_left] at le
    linarith [ha.2]
  have hne : x ≠ y := fun e => hy.2 (by rw [e];simp)
  have hd := f.difference hx.1 hy.1.1 hne (acute f hx hy.1 dx dy)
  rcases f.sign hd with h|h
  · exact hy.2 (positive h)
  have ht := h.2
  rw [inner_neg_left,inner_sub_left] at ht
  linarith [hm _ hy.1]

theorem highest (f : Dynkin.Frame R q) : ∃! x, Highest R q x := by
  obtain ⟨a,ha⟩ := f.nonempty
  have hs : (pos R q).Finite := Dynkin.finite.subset (fun _ h => h.1)
  obtain ⟨x,hx,h⟩ := hs.isCompact.exists_isMaxOn ⟨a,ha.1⟩
    (f := fun u => ⟪u,q⟫) (by fun_prop)
  have hm := maximum f hx (fun _ hy => h hy)
  refine ⟨x,hm,fun y hy => ?_⟩
  have dx := maximal_dominant f.toOriented hx (fun _ hy => h hy)
  have hn := (height_dominant f.toOriented).nonneg (hy.2 x hx)
  have ha : ⟪y,q⟫ = ⟪x,q⟫ := by
    rw [inner_sub_right,real_inner_comm y q,real_inner_comm x q] at hn
    exact le_antisymm (h hy.1) (sub_nonneg.mp hn)
  have hd := maximal_dominant f.toOriented hy.1 (fun _ ht => ha.symm ▸ h ht)
  rcases le_total ‖y‖ ‖x‖ with le|le
  · exact dx.equal (hy.2 _ hx) le
  exact (hd.equal (hm.2 _ hy.1) le).symm

end Alcove

end
end PolarHeat.Harmonic
