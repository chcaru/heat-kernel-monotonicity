/-
Interior frequencies of a shortest-energy string can only be zero.
-/
import PolarHeat.EnergySymmetry

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable {e : ℝ}

omit [Fintype ι] in
lemma subtract_root (q : CentralForm R L) (hv : integerOn L v) (i : ι) :
    integerOn L (v - (R i).a) := by
  intro z hz
  obtain ⟨k,hk⟩ := hv z hz
  obtain ⟨m,hm⟩ := q.upper i _ hz
  exact ⟨k-m,by rw [inner_sub_left,hk,hm,Int.cast_sub]⟩

lemma decrease (q : CentralForm R L) (h : Weyl R) (i : ι)
    (ha : 1 < height (R i).a v) : energy R (v - (R i).a) < energy R v := by
  let a := (R i).a
  let t := (height a v)⁻¹
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr (zero_lt_one.trans ha)).le,inv_le_one_of_one_le₀ ha.le⟩
  have he : (1-t) • v + t • reflect a v = v - a := by
    rw [reflect_eq,smul_sub,smul_smul,show t*height a v = 1 from inv_mul_cancel₀
      (zero_lt_one.trans ha).ne',one_smul]
    module
  have hh := linear_convex R v (reflect a v) ht
  rw [he,linear_invariant h] at hh
  have hn : 0 < ‖(R i).a‖^2 := pow_pos (norm_pos_iff.mpr (q.nonzero i)) 2
  rw [height_eq,lt_div_iff₀ hn] at ha
  rw [split_energy,split_energy,norm_sub_sq_real]
  change linearCost R (v-(R i).a) ≤ _ at hh
  linarith

lemma Floor.root (f : Floor L R e) (q : CentralForm R L) (h : Weyl R)
    (hv : integerOn L v) (he : energy R v = e) (i : ι)
    (ha : 1 < height (R i).a v) : v = (R i).a := by
  apply sub_eq_zero.mp
  by_contra hn
  exact ((decrease q h i ha).trans_eq he).not_ge (f _ (subtract_root q hv i) hn)

lemma Floor.row (f : Floor L R e) (q : CentralForm R L) (h : Weyl R)
    (hv : integerOn L v) (he : energy R v = e) (i : ι) {g : V → ℝ} (hg : g 0 = 0) :
    row (R i).a v g = 0 := by
  by_cases ha : height (R i).a v ≤ 1
  · exact row_zero ha g
  rw [f.root q h hv he i (not_le.mp ha)]
  have hs : steps (R i).a (R i).a = 1 := by
    apply steps_of_height
    rw [height_eq,real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (q.nonzero i)))]
    norm_num
  simp [Harmonic.row,hs,step,hg]
end
end PolarHeat.Harmonic
