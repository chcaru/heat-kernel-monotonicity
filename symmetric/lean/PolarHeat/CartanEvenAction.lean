/-
Matching triple products identify the action and detect both components of the even span.
-/
import PolarHeat.EvenCartanBrackets

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

variable {L R} (e : L.SameTriples R)
include e

lemma SameTriples.action {Z : Op H × Op G} (h : Z ∈ L.even R) (v : T) :
    ∃ w, ⁅Z.1,L.P v⁆ = L.P w ∧ ⁅Z.2,R.P v⁆ = R.P w := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    exact e x y v
  | zero => exact ⟨0,by rw [Prod.fst_zero,Bracket.zero_left,map_zero],
      by rw [Prod.snd_zero,Bracket.zero_left,map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,h₁,h₂⟩ := hx
    obtain ⟨b,g₁,g₂⟩ := hy
    exact ⟨a+b,by rw [Prod.fst_add,Bracket.add_left,h₁,g₁,map_add],
      by rw [Prod.snd_add,Bracket.add_left,h₂,g₂,map_add]⟩
  | smul t x _ hx =>
    obtain ⟨a,h₁,h₂⟩ := hx
    exact ⟨t • a,by rw [Prod.smul_fst,Bracket.smul_left,h₁,map_smul],
      by rw [Prod.smul_snd,Bracket.smul_left,h₂,map_smul]⟩

lemma SameTriples.detect (h : (A,0) ∈ L.even R) : A = 0 := by
  by_contra hn
  refine ((L.even_skew R h).positive hn).ne' (L.even_orthogonal R h ?_)
  intro v
  obtain ⟨w,hw,hz⟩ := e.action h v
  change ⁅(0 : Op G),R.P v⁆ = R.P w at hz
  rw [Bracket.zero_left] at hz
  have he : w = 0 := R.inj (by rw [← hz,map_zero])
  rw [he,map_zero] at hw
  exact hw

end System

end CartanMatrix
end
end PolarHeat
