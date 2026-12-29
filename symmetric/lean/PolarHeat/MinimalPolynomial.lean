/-
Every invariant packet at the energy floor becomes an eigenfunction after adding a nonnegative constant.
-/
import PolarHeat.FirstString

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def Test (L : Submodule ℤ V) (R : ι → Factor V) [FiniteDimensional ℝ V] (e : ℝ)
    (f : V → ℝ) : Prop :=
  Periodic L f ∧ ContDiff ℝ ∞ f ∧ ∀ x, Free R x → radialOp R f x = -rate e * f x

variable {A : Packet V} {e : ℝ}

lemma constant_remainder (f : Floor L R e) (q : CentralForm R L) (h : Weyl R)
    (hv : integerOn L v) (he : energy R v = e) (x : V) :
    action R v (atPoint x) = e * wave v x + remainder R v (fun _ => 1) := by
  have hz (i : ι) : row (R i).a v (atPoint x) = row (R i).a v (fun _ => 1) := by
    have h₀ := f.row q h hv he i (g := fun u => atPoint x u - 1) (by simp [atPoint,wave])
    simp only [row,sum_sub_distrib,sub_eq_zero] at h₀
    exact h₀
  simp only [action,he,remainder,hz];rfl

lemma constant_positive (R : ι → Factor V) (v : V) :
    0 ≤ remainder R v (fun _ => 1) :=
  sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (R i).nonneg (abs_nonneg _))
    (sum_nonneg fun _ _ => one_pos.le))

variable [FiniteDimensional ℝ V]

lemma test_offset (f : Floor L R e) (q : CentralForm R L) (h : Weyl R)
    (hp : Periodic L A.poly) (hs : A.Symmetric R)
    (he : ∀ v ∈ A.S, energy R v = e) (h₀ : 0 < e) :
    ∃ b : ℝ, 0 ≤ b ∧ Test L R e (fun x => A.poly x + b) := by
  let B := A.weight (fun v => remainder R v (fun _ => 1))
  refine ⟨B/e,div_nonneg (A.weight_nonneg fun _ _ => constant_positive ..) h₀.le,
    fun x z hz => congrArg (· + B/e) (hp x z hz),A.smooth.add contDiff_const,?_⟩
  intro x hx
  have hs₁ : (fun x => fderiv ℝ (fun y => A.poly y + B/e) x) = fderiv ℝ A.poly :=
    funext fun _ => fderiv_add_const _
  have h₂ : radialOp R (fun x => A.poly x + B/e) x = radialOp R A.poly x := by
    change fderiv ℝ (fun y => A.poly y + B/e) = _ at hs₁
    simp only [radialOp,second,hs₁]
  rw [h₂,A.radial q hp hs hx]
  have ha : A.weight (fun v => action R v (atPoint x)) = e * A.poly x + B :=
    (A.weight_congr (fun v hv => constant_remainder f q h (A.integrality hp hv) (he v hv) x)).trans
      ((A.augment _ _).trans (by rw [A.scale];rfl))
  rw [ha,rate]
  field_simp
end
end PolarHeat.Harmonic
