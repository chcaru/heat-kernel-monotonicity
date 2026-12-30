/-
The inactive coordinates kill exactly the sine product and leave the cubic cosine on the active triple.
-/
import PolarHeat.SpinCorrection
import PolarHeat.EdgeValues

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

lemma Chart.outside_angle (h : Chart r f) (hi : i ∉ ({0,j,k} : Finset _)) (u : ℝ) :
    spinAngle r f (track f j k u) i = 0 := by
  simp only [mem_insert,mem_singleton,not_or] at hi
  simp [spinAngle,h.track_entry,hi.1,hi.2.1,hi.2.2]

lemma Chart.spin_track (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) (u : ℝ) :
    spinCos r f (track f j k u) = -(cos (π*u))^3 := by
  have ht : ∏ i ∈ ({0,j,k} : Finset _),cos (spinAngle r f (track f j k u) i) =
      spinCos r f (track f j k u) := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    rw [h.outside_angle hi,cos_zero]
  rw [← ht]
  simp [spinAngle,h.track_entry,hj,hk,he,hj.symm,hk.symm,he.symm,
    show π*(1-u) = π-π*u by ring,cos_pi_sub]
  ring

lemma Chart.no_sine (h : Chart r f) (hn : 3 ≤ n) (hj : j ≠ 0) (hk : k ≠ 0)
    (he : j ≠ k) (u : ℝ) : spinSin r f (track f j k u) = 0 := by
  obtain ⟨i,hi,h₀⟩ := exists_mem_notMem_of_card_lt_card
    (show #({0,j,k} : Finset _) < #(univ : Finset (Fin (n+1))) by
      simp [hj.symm,hk.symm,he];omega)
  exact prod_eq_zero hi (by rw [h.outside_angle h₀,sin_zero])

lemma Chart.selected_track (h : Chart r f) (hn : 3 ≤ n) (hc : Even (n+1)) (hj : j ≠ 0)
    (hk : k ≠ 0) (he : j ≠ k) (u : ℝ) :
    spinSum r f (track f j k u) = 2^n * (-(cos (π*u))^3) := by
  rw [spin_sum_eq hc,h.spin_track hj hk he,h.no_sine hn hj hk he,add_zero]

end
end PolarHeat.ClassicalType
