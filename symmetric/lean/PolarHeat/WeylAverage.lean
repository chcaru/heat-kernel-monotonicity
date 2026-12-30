/-
Average any real test on frequencies over the finite Weyl orbit, with stabilizers counted.
-/
import PolarHeat.WeylRepresentatives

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

abbrev Functional (V : Type) := (V → ℝ) →ₗ[ℝ] ℝ

def sizeInv (R : ι → Factor V) [Fintype (group R)] := (Fintype.card (group R) : ℝ)⁻¹

lemma sizeInv_pos : 0 < sizeInv R := by
  unfold sizeInv
  positivity

def average (R : ι → Factor V) [Fintype (group R)] (v : V) : Functional V where
  toFun g := sizeInv R * ∑ k : group R, g (k.val v)
  map_add' := by intro g h;simp [sum_add_distrib,mul_add]
  map_smul' := by
    intro c g
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,RingHom.id_apply]
    ring

lemma average_apply (v : V) (g : V → ℝ) :
    average R v g = sizeInv R * ∑ k : group R, g (k.val v) := rfl

lemma average_const (v : V) (c : ℝ) : average R v (fun _ => c) = c := by
  rw [average_apply,sum_const,card_univ, nsmul_eq_mul,sizeInv]
  exact inv_mul_cancel_left₀ (by positivity) _

lemma average_moved (k : group R) (u : V) : average R (k.val u) = average R u := by
  ext g
  exact congrArg (sizeInv R * ·)
    (Equiv.sum_comp (Equiv.mulRight k) (fun j : group R => g (j.val u)))

lemma average_comp (k : group R) (u : V) (g : V → ℝ) :
    average R u (g ∘ k.val) = average R u g :=
  congrArg (sizeInv R * ·) (Equiv.sum_comp (Equiv.mulLeft k) (fun j : group R => g (j.val u)))

lemma average_if (hg : ∀ k : group R, g (k.val u) = t) : average R u g = t := by
  rw [← average_const (R := R) u t,average_apply,average_apply]
  exact congrArg _ (sum_congr rfl fun k _ => hg k)

lemma average_orbit (hx : x ∈ orbit R u) : average R x = average R u := by
  obtain ⟨k,rfl⟩ := hx
  exact average_moved _ _

end
end PolarHeat.Harmonic
