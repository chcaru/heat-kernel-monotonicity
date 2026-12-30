/-
At the first positive energy only the constant orbit can occur below the leading one.
-/
import PolarHeat.FirstOrbitLayer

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

namespace Family

variable (P : Family R L q)

omit [Fintype ι] in
lemma orbit_zero (R : ι → Factor V) [Finite (group R)] : orbitSum R (0:V) = fun _ => 1 := by
  classical
  have he : orbitSet R (0:V) = {0} := by
    ext v
    simp only [in_orbit,mem_singleton]
    exact ⟨fun ⟨k,h⟩ => h.symm.trans (map_zero k.val),fun h => h ▸ orbit_self _ _⟩
  funext x
  simp [orbitSum,he,exponential]

theorem minimum (p : CentralForm R L) (f : Oriented R q) (hu : MinimumWeight R L q u) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x, P.poly u x = orbitSum R u x + a := by
  obtain ⟨s,hs,c,hc⟩ := (P.spec _ hu.1).expansion p f
  have hz (i : s) : i.val = 0 := by
    have hi := hs i.property
    exact by_contra fun hn => hi.2.2.2.not_ge (hu.2.2 i.val ⟨hi.1,hi.2.1⟩ hn)
  refine ⟨∑ i : s, (c i:ℝ),sum_nonneg fun i _ => (c i).property,fun x => ?_⟩
  rw [poly,hc,Pi.add_apply,Finset.sum_apply,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hz i,orbit_zero,Pi.smul_apply]
  change (c i:ℝ) • (1:ℂ) = _
  rw [Complex.real_smul,mul_one]

end Family

end
end PolarHeat.Harmonic
