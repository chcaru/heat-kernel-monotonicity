/-
The first annulus has exactly n zeros. Indexing all zeros simultaneously gives the geometric ladders and their reciprocals.
-/
import ClassicalGroups.NegativeAxis

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

def factor (t : ℝ) := exp (-2*(π^2/t))

namespace Row

variable (R : Row n T) {w : ℂ}

theorem injective : Function.Injective R.zeroAt := by
  intro i j h
  exact R.lower.1.strict.injective (exp_injective
    (Complex.ofReal_injective (neg_injective h)))

theorem geometric (_ht : 0 < t) (e : π^2/t = T) (i : ℤ) :
    R.zeroAt (i-n) = (factor t:ℂ) * R.zeroAt i := by
  have h := R.lower.1.shift (i-n)
  rw [sub_add_cancel] at h
  have h' : R.X (i-n) = -2*T + R.X i := by linarith
  rw [zeroAt,zeroAt,h',exp_add,Complex.ofReal_mul,factor,e]
  ring

theorem reciprocals (i : ℕ) :
    R.zeroAt (-1-i) = -(R.α i:ℂ) ∧ R.zeroAt i = -(R.α i:ℂ)⁻¹ := by
  simp [zeroAt,R.reverse,α,exp_neg]

theorem inward (i : ℤ) : ‖R.zeroAt i‖ < 1 ↔ i < 0 := by
  rw [zeroAt,norm_neg,Complex.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]
  constructor
  · intro h
    exact R.lower.1.strict.lt_iff_lt.mp (h.trans R.zero_pos)
  intro hi
  have h := R.lower.1.strict.monotone (show i ≤ -1-0 by omega)
  rw [R.reverse] at h
  exact h.trans_lt (neg_neg_of_pos R.zero_pos)

theorem outward (_ht : 0 < t) (e : π^2/t = T) (i : ℤ) :
    factor t < ‖R.zeroAt i‖ ↔ -(n:ℤ) ≤ i := by
  rw [factor,e,zeroAt,norm_neg,Complex.norm_of_nonneg (exp_pos _).le,exp_lt_exp]
  have h := R.lower.1.shift i
  constructor
  · intro hi
    have hx : 0 < R.X (i+n) := by linarith
    by_contra! h'
    have hh := (R.inward (i+n)).mpr (by omega)
    rw [zeroAt,norm_neg,Complex.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff] at hh
    linarith
  intro hi
  have hx := R.zero_pos.trans_le (R.lower.1.strict.monotone (show 0 ≤ i+n by omega))
  linarith

theorem annular (ht : 0 < t) (e : π^2/t = T) :
    (factor t < ‖w‖ ∧ ‖w‖ < 1 ∧ G n t w = 0) ↔
      ∃ i : Fin n, w = -(R.α i.val:ℂ) := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    have hn : w ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans h1)
    obtain ⟨i,rfl⟩ := (R.zeros ht e hn).mp h3
    have hi := (R.inward i).mp h2
    have hj := (R.outward ht e i).mp h1
    let k : Fin n := ⟨(-1-i).toNat,by omega⟩
    exact ⟨k,by rw [← (R.reciprocals k.val).1,show -1-(k.val:ℤ) = i by dsimp [k]; omega]⟩
  · rintro ⟨i,rfl⟩
    rw [← (R.reciprocals i.val).1]
    exact ⟨(R.outward ht e _).mpr (by omega),(R.inward _).mpr (by omega),
      (R.zeros ht e (by simp [zeroAt])).mpr ⟨_,rfl⟩⟩

include R in
theorem count (ht : 0 < t) (e : π^2/t = T) :
    Nat.card {w : ℂ // factor t < ‖w‖ ∧ ‖w‖ < 1 ∧ G n t w = 0} = n := by
  let f : Fin n → {w : ℂ // factor t < ‖w‖ ∧ ‖w‖ < 1 ∧ G n t w = 0} :=
    fun i => ⟨_,(R.annular ht e).mpr ⟨i,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have he : -(R.α i.val:ℂ) = -(R.α j.val:ℂ) := congrArg Subtype.val h
      rw [← (R.reciprocals i.val).1,← (R.reciprocals j.val).1] at he
      have hh := R.injective he
      omega
    · rintro ⟨z,hz⟩
      obtain ⟨k,hk⟩ := (R.annular ht e).mp hz
      exact ⟨k,Subtype.ext hk.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_fin]

end Row
end
end HeatKernel.FirstFoot.Winding
