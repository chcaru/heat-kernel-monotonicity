/-
The leading frequencies of the conjugate polynomial are the negatives of the original orbit.
-/
import PolarHeat.EqualEnergyExtraction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

omit [Fintype ι] [Fintype (group R)] in
lemma exp_star (u : V) : star (exponential u) = exponential (-u) := by
  funext x
  change starRingEnd ℂ (exponential u x) = _
  rw [exponential,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    exponential,inner_neg_left,mul_neg,mul_neg,Complex.ofReal_neg,neg_mul]

omit [Fintype ι] [Fintype (group R)] in
lemma neg_orbit (h : v ∈ orbit R u) : -v ∈ orbit R (-u) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g,map_neg ..⟩

omit [Fintype ι] in
lemma orbit_star (u : V) : star (orbitSum R u) = orbitSum R (-u) := by
  rw [orbitSum,star_sum,orbitSum]
  exact sum_nbij' Neg.neg Neg.neg
    (fun v hv => in_orbit.mpr (neg_orbit (in_orbit.mp hv)))
    (fun v hv => in_orbit.mpr (by simpa using neg_orbit (in_orbit.mp hv)))
    (fun v _ => neg_neg v) (fun v _ => neg_neg v) (fun v _ => exp_star v)

variable {A : Functional V}

open Classical in
theorem Polynomial.extract_conj (h : Polynomial R L q v A) (p : CentralForm R L)
    (f : Oriented R q) (he : energy R v ≤ energy R u) :
    extract u (star (monic R v A)) = if u ∈ orbit R (-v) then 1 else 0 := by
  obtain ⟨s,hs,c,hc⟩ := h.expansion p f
  rw [hc,star_add,orbit_star,star_sum,map_add,extract_orbit,map_sum]
  refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
  have hi : u ∉ orbit R (-i.val) := by
    intro h'
    have hk := (hs i.property).2.2.2
    have ho := orbit_energy f.inv h'
    rw [energy_even] at ho
    exact he.not_gt (ho.trans_lt hk)
  rw [star_smul,orbit_star,(extract u).map_smul_of_tower,extract_orbit,if_neg hi,smul_zero]

end
end PolarHeat.Harmonic
