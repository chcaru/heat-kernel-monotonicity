/-
Precisely one parity class survives, including negative dot products.
-/
import PolarHeat.SpinParity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {p q : Finset (Fin (n+1))}

lemma Chart.spin_select (h : Chart r f) (he : Even (n+1)) :
    integerOn (extension f) (signedSpin r f p) ↔ selected p := by
  rw [extension,on_extension,and_iff_right (h.signed_even _),h.signed_dot,selected]
  let a := (n+1)/2
  have ha : n+1 = 2*a := by have := Nat.even_iff.mp he;unfold a;omega
  have hb : ((n:ℝ)+1)/2 = a := by
    have hc : (n:ℝ)+1 = 2*a := by exact_mod_cast ha
    linarith
  rw [hb]
  change _ ↔ #p % 2 = a % 2
  constructor
  · rintro ⟨z,hz⟩
    have hc : (a:ℤ) - #p = 2*z := by exact_mod_cast (by linarith : (a:ℝ) - #p = 2*z)
    omega
  intro hp
  refine ⟨((a:ℤ)-#p)/2,?_⟩
  have hc : (a:ℤ) - #p = 2*(((a:ℤ)-#p)/2) := by omega
  have hd : (a:ℝ) - #p = 2*↑(((a:ℤ)-#p)/2) := by exact_mod_cast hc
  linarith

lemma selected_exists (n : ℕ) : ∃ p : Finset (Fin (n+1)), selected p := by
  by_cases he : (n+1)/2 % 2 = 0
  · exact ⟨∅,by simp [selected,he]⟩
  exact ⟨{0},by simp [selected];omega⟩

lemma Dispersion.spin_energy (h : Dispersion r s l m f R) (p : Finset (Fin (n+1))) :
    energy R (signedSpin r f p) = halfCost n r s l m := by
  rw [halfCost,eq_div_iff h.positive.ne',mul_comm,h.formula,h.signed_mag,price_half]

lemma Dispersion.half_bound (h : Dispersion r s l m f R)
    (hx : integerOn (even f) x) (hi : ¬integerOn (cube f) x) :
    halfCost n r s l m ≤ energy R x ∧
      (energy R x = halfCost n r s l m ↔ ∃ p, x = signedSpin r f p) := by
  have hv := (h.on_even.mp hx).resolve_left hi
  have hc (i) : 1/2 ≤ magnitude f x i := by
    obtain ⟨k,hk⟩ := on_cube.mp hv i
    rw [inner_sub_left,h.spin_value] at hk
    rw [magnitude,le_abs]
    rcases le_or_gt 0 k with he|he
    · left
      have ht : 0 ≤ (k:ℝ) := by exact_mod_cast he
      linarith
    right
    have ht : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  have hb := h.sharp (a := fun _ => 1/2) (by intro;norm_num) hc
  rw [price_half] at hb
  refine ⟨hb.1,fun he => h.spin_witness (fun i => congrFun (hb.2 he) i),?_⟩
  rintro ⟨p,rfl⟩
  exact h.spin_energy p

end
end PolarHeat.ClassicalType
