/-
Integral orbit sums are periodic, Weyl invariant and pair the cotangent drift across every wall.
-/
import PolarHeat.ShiftedCotangent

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

variable [Fintype (group R)] {g h : V → ℝ}

variable {S : Set V} {A B C D : Functional V}

variable {θ : ℝ}

abbrev IntegralSum (R : ι → Factor V) [Fintype (group R)] (L : Submodule ℤ V)
    (A : Functional V) := PositiveSum R {u | integerOn L u} A

theorem Polynomial.integral [Fintype ι] (h : Polynomial R L q v A) : IntegralSum R L A := by
  obtain ⟨B,hb,rfl⟩ := h.triangular
  exact .add (.basic h.dual) (hb.mono fun _ hx => hx.1)

namespace IntegralSum

variable (hA : IntegralSum R L A)
include hA

lemma congr (p : CentralForm R L) (he : ∀ x, integerOn L x → g x = h x) : A g = A h :=
  hA.on_orbits (fun _ hx => average_congr fun _ hv => he _ (orbit_integral p hx hv))

lemma invariant (k : group R) (g : V → ℝ) : A (g ∘ k.val) = A g :=
  hA.on_orbits fun _ _ => average_comp k _ g

lemma periodic (p : CentralForm R L) (θ : ℝ) : Periodic L (evaluate A θ) := by
  intro x z hz
  apply hA.congr p
  intro v hv
  obtain ⟨n,hn⟩ := hv z hz
  rw [tone,tone,inner_sub_right,hn,mul_sub,sub_right_comm,mul_comm (2*π) (n:ℝ),
    Real.cos_sub_int_mul_two_pi]

lemma fixed (k : group R) (θ : ℝ) (x : V) :
    evaluate A θ (k.val x) = evaluate A θ x := by
  rw [evaluate,evaluate,← hA.invariant k (fun u => tone θ u (k.val x))]
  simp [Function.comp_def,tone,k.val.inner_map_map]

lemma row_rule (p : CentralForm R L) (i : ι) (hx : ¬(R i).Singular x) (θ : ℝ) :
    A (force θ (R i).a x) = A (fun v => string (R i).a v (shifted θ x)) := by
  let k := generator R i
  let f := force θ (R i).a x
  let g := fun v => string (R i).a v (shifted θ x)
  have he : A (f + f ∘ k.val) = A (g + g ∘ k.val) := hA.congr p
    (fun v hv => shift_pair θ (p.nonzero i) hx (hv _ (coroot_le.mp p.lower i)))
  rw [map_add,map_add,hA.invariant k f,hA.invariant k g] at he
  change A f = A g
  linarith

end IntegralSum

end
end PolarHeat.Harmonic
