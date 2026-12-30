/-
Testing a character on the generator is equivalent to divisibility by the degree.
-/
import PolarHeat.CyclicWeights

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}
open Harmonic Spacing
namespace Frame
variable (h : Frame r e)
include h

variable (lo : coroots e ≤ L) (hi : L ≤ weights e)
include lo hi

theorem congruence {c : ℤ} (hc : Charge e x c) :
    integerOn L x ↔ (index e L : ℤ) ∣ c := by
  let i : Fin n := ⟨0,by have := h.rank; omega⟩
  let a := stride L (e i)
  have hd := h.steps lo hi i
  have hp : 0 < (a:ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos (h.divides lo i)
      (show 0 < n by have := h.rank;omega)
  have hn := h.size
  have he : (a:ℝ) * index e L = n := by exact_mod_cast hd
  obtain ⟨b,hb⟩ := hc i
  have hx : ⟪x,(a:ℤ) • e i⟫ = (a:ℝ) * (b - c/(n:ℝ)) := by
    rw [real_inner_comm,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,Int.cast_natCast]
    exact congrArg ((a:ℝ) * ·) hb
  constructor
  · intro hu
    obtain ⟨t,ht⟩ := hu _ (step_mem L (e i))
    rw [hx] at ht
    refine ⟨(a:ℤ)*b-t,?_⟩
    have eq : (c:ℝ) = index e L * ((a:ℝ)*b-t) := by
      field_simp at ht
      apply mul_left_cancel₀ hp.ne'
      rw [← mul_assoc,he]
      linarith
    exact_mod_cast eq
  rintro ⟨t,rfl⟩ y hy
  obtain ⟨u,hu⟩ := (classify lo hi i).mp hy
  obtain ⟨z,hz⟩ := hc.root _ hu
  have ht : ⟪x,(a:ℤ) • e i⟫ = (a:ℝ)*b - t := by
    rw [hx,Int.cast_mul,Int.cast_natCast,mul_sub,← mul_div_assoc,← mul_assoc,he,
      mul_div_cancel_left₀ _ hn.ne']
  rw [inner_sub_right,← Int.cast_smul_eq_zsmul ℝ u,real_inner_smul_right,ht] at hz
  refine ⟨z + u*((a:ℤ)*b-t),?_⟩
  push_cast
  linarith

lemma frequency :
    integerOn L (omega r e s) ↔ index e L ∣ s.card :=
  (h.congruence lo hi (h.charge s)).trans Int.natCast_dvd_natCast

end Frame
end
end PolarHeat.TypeA
