/-
A wall reflection at an integral level permutes all incident roots together.
-/
import PolarHeat.StratumLine
import PolarHeat.MovedNormal
import PolarHeat.SignedCorootsSet

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

abbrev inc (q a : V) := sin (π * ⟪a,q⟫) = 0

lemma inc_zero (e : ⟪a,q⟫ = 0) : inc q a := by simp [inc,e]

lemma inc_wall (e : |⟪a,q⟫| = 1) : inc q a := by
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp e with e|e <;> simp [inc,e]

omit [Fintype ι] in
lemma inc_cases (e : Line R q d) (i : ι) :
    inc q (R i).a ↔ ⟪(R i).a,q⟫ = 0 ∨ |⟪(R i).a,q⟫| = 1 := by
  refine ⟨fun hi => ?_, Or.rec inc_zero inc_wall⟩
  by_contra! hh
  exact ClassicalType.Triple.active.sin ⟨abs_pos.mpr hh.1,(e.bounds i).lt_of_ne hh.2⟩ hi

lemma inc_int (h : inc q a) : ∃ k : ℤ, ⟪a,q⟫ = k := by
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp h
  exact ⟨k,mul_right_cancel₀ pi_ne_zero (by rwa [mul_comm _ π,eq_comm])⟩

lemma inc_neg (q a : V) : inc q (-a) ↔ inc q a := by simp [inc]

lemma bounce_fixed (h : ⟪a,x⟫ = 0) : bounce a x = x := by simp [bounce_apply,h]

omit [Fintype ι] in
lemma bounce_period (h : CentralForm R L) {i : ι} (hi : inc q (R i).a) :
    q - bounce (R i).a q ∈ L := by
  obtain ⟨k,hk⟩ := inc_int hi
  convert L.smul_mem k (coroot_le.mp h.lower i) using 1
  rw [bounce_apply,sub_sub_cancel,corootOf,← Int.cast_smul_eq_zsmul ℝ,smul_smul,hk]
  congr 1
  ring

omit [Fintype ι] in
lemma move_sine (h : CentralForm R L) {A : V ≃ₗᵢ[ℝ] V} (hp : q - A q ∈ L)
    {i j : ι} (hm : Matches A (R i) (R j)) (x : V) :
    |sin (π * ⟪(R j).a,q + A x⟫)| = |sin (π * ⟪(R i).a,q+x⟫)| := by
  obtain ⟨n,hn⟩ := h.upper j _ hp
  rw [show q + A x = A (q+x) + (q - A q) from by rw [map_add]; abel,
    inner_add_right,hn,mul_add,mul_comm Real.pi (n:ℝ),sin_add_int_mul_pi,abs_mul,
    abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  rw [← A.inner_map_map (R i).a (q+x)]
  rcases hm.2 with he|he <;> simp [he]

omit [Fintype ι] in
lemma move_inc (h : CentralForm R L) {A : V ≃ₗᵢ[ℝ] V} (hp : q - A q ∈ L)
    {i j : ι} (hm : Matches A (R i) (R j)) :
    inc q (R j).a ↔ inc q (R i).a := by
  have hh := move_sine h hp hm 0
  simp only [map_zero,add_zero] at hh
  unfold inc
  rw [← abs_eq_zero,hh,abs_eq_zero]
end
end PolarHeat.Stratum
