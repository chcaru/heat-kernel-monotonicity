/-
The D₄ trivalent basis and the longer directions arising from
triality. All identities are at the original scale.
-/
import PolarHeat.Triangle

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Claw (r : ℝ) (x a b c : V) : Prop where
  hp : 0 < r
  hx : ‖x‖ ^ 2 = 2 * r
  ha : ‖a‖ ^ 2 = 2 * r
  hb : ‖b‖ ^ 2 = 2 * r
  hc : ‖c‖ ^ 2 = 2 * r
  hxa : ⟪x,a⟫ = r
  hxb : ⟪x,b⟫ = r
  hxc : ⟪x,c⟫ = r
  hab : ⟪a,b⟫ = 0
  hac : ⟪a,c⟫ = 0
  hbc : ⟪b,c⟫ = 0

namespace Claw

def axes (x a b c : V) : Fin (3+1) → V :=
  ![(2 : ℝ) • x - (a+b+c), a+b+c, a+b - (2 : ℝ) • c, a-b]

variable {r : ℝ} {x a b c : V} (g : Claw r x a b c)
include g

lemma integral : ∀ p ∈ ({x,a,b,c} : Set V), ∀ q ∈ ({x,a,b,c} : Set V),
    Multiple r ⟪p,q⟫ := by
  have e0 : Multiple r 0 := ⟨0,by simp⟩
  have e1 : Multiple r r := ⟨1,by simp⟩
  have e2 : Multiple r (2*r) := ⟨2,by simp⟩
  simp [real_inner_comm x a, real_inner_comm x b, real_inner_comm x c, real_inner_comm a b,
    real_inner_comm a c, real_inner_comm b c, g.hxa, g.hxb, g.hxc,
    g.hab, g.hac, g.hbc, g.hx, g.ha, g.hb, g.hc, e0, e1, e2]

lemma alt : ‖x - (a+b+c)‖ ^ 2 = 2 * r := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq,
    real_inner_comm x a, real_inner_comm x b, real_inner_comm x c, real_inner_comm a b,
    real_inner_comm a c, real_inner_comm b c, g.hxa, g.hxb, g.hxc,
    g.hab, g.hac, g.hbc, g.hx, g.ha, g.hb, g.hc]
  ring

lemma lengths (i : Fin (3+1)) :
    ‖axes x a b c i‖ ^ 2 = (![2,6,12,4] : Fin 4 → ℝ) i * r := by
  rw [← real_inner_self_eq_norm_sq]
  fin_cases i <;> dsimp [axes] <;> simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x a, real_inner_comm x b, real_inner_comm x c, real_inner_comm a b,
    real_inner_comm a c, real_inner_comm b c, g.hxa, g.hxb, g.hxc,
    g.hab, g.hac, g.hbc] <;> simp only [real_inner_self_eq_norm_sq, g.hx, g.ha, g.hb, g.hc] <;> ring

lemma frame : Frame (axes x a b c) := by
  constructor
  · intro i
    rw [g.lengths]
    refine mul_pos ?_ g.hp
    fin_cases i <;> norm_num
  intro i j he
  fin_cases i <;> fin_cases j <;> try exact (he rfl).elim
  all_goals
    dsimp [axes]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x a, real_inner_comm x b, real_inner_comm x c, real_inner_comm a b,
      real_inner_comm a c, real_inner_comm b c, g.hxa, g.hxb, g.hxc,
      g.hab, g.hac, g.hbc]
    simp only [real_inner_self_eq_norm_sq, g.ha, g.hb, g.hc]
    ring

end Claw
end
end PolarHeat
