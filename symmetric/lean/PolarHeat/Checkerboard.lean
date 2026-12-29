/-
All four-dimensional tests, and the unconditional conclusion
on each of the three types of lattice block.
-/
import PolarHeat.Leaves
import PolarHeat.Blocks

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Claw

def chamber {r : ℝ} {x a b c : V} (g : Claw r x a b c) :
    Chamber (Submodule.span ℤ ({x,a,b,c} : Set V)) := by
  let L := Submodule.span ℤ ({x,a,b,c} : Set V)
  have hx : x ∈ L := Submodule.subset_span (by simp)
  have ha : a ∈ L := Submodule.subset_span (by simp)
  have hb : b ∈ L := Submodule.subset_span (by simp)
  have hc : c ∈ L := Submodule.subset_span (by simp)
  have hs := L.add_mem (L.add_mem ha hb) hc
  have hu : axes x a b c 0 ∈ L := by
    change (2 : ℝ) • x - (a+b+c) ∈ L
    rw [two_smul]; exact L.sub_mem (L.add_mem hx hx) hs
  have hu' : ‖axes x a b c 0‖ ^ 2 = 2*r := g.lengths 0
  refine g.frame.simplex g.hp hu' (min_even g.hp (by simp [g.hx,g.ha,g.hb,g.hc]) g.integral)
    g.bound (support x a b c) ?_ ?_ ?_
  · exact ⟨Or.inr ⟨rfl,L.neg_mem hu⟩, reflect_root (c := -1) (by norm_num) g.hp
      (by simp) hu hu' g.integral⟩
  · exact ⟨Or.inl rfl, leaf one_ne_zero (by change a-b = (1 : ℝ) • (a-b); simp)
      (g.hxa.trans g.hxb.symm) (g.ha.trans g.hb.symm) (g.hac.trans g.hbc.symm)⟩
  · intro i
    refine ⟨Or.inl rfl, ?_⟩
    fin_cases i
    · refine reflect_root (c := 2) two_ne_zero g.hp ?_ (L.sub_mem hx hs) g.alt g.integral
      change (2 : ℝ) • x - (a+b+c) - (a+b+c) = (2 : ℝ) • (x - (a+b+c))
      module
    · refine reflect_root (c := 3) (by norm_num) g.hp ?_ hc g.hc g.integral
      change a+b+c - (a+b - (2 : ℝ) • c) = (3 : ℝ) • c
      module
    rw [show ({x,a,b,c} : Set V) = {x,b,c,a} by ext; simp; tauto]
    refine leaf (k := 2) two_ne_zero ?_ (g.hxb.trans g.hxc.symm) (g.hb.trans g.hc.symm) ?_
    · change a+b - (2 : ℝ) • c - (a-b) = (2 : ℝ) • (b-c)
      module
    rw [real_inner_comm a b, real_inner_comm a c, g.hab, g.hac]

end Claw

theorem Block.chamber {L : Submodule ℤ V} (h : Block L) : Nonempty (Chamber L) := by
  cases h with
  | line x hx => exact ⟨lineChamber x hx⟩
  | triangular r x y hp hx hy hxy => exact ⟨triangleChamber r x y hp hx hy hxy⟩
  | checkerboard r x a b c hp hx ha hb hc hxa hxb hxc hab hac hbc =>
    exact ⟨Claw.chamber (x := x) (a := a) (b := b) (c := c)
      ⟨hp,hx,ha,hb,hc,hxa,hxb,hxc,hab,hac,hbc⟩⟩
end
end PolarHeat
