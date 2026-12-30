/-
A nonconstant positive packet on a single orbit and its negative, with the constant allowed.
-/
import PolarHeat.OrbitCosines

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

namespace Packet
variable {A : Packet V}

theorem first_sum (h : A.Symmetric R) (hn : ∃ v ∈ A.S, v ≠ 0)
    (ho : ∀ v ∈ A.S, v ≠ 0 → v ∈ orbit R u ∨ v ∈ orbit R (-u)) :
    ∃ c b : ℝ, 0 < c ∧ ∀ x, A.poly x = c * (orbitSum R u x).re + b := by
  classical
  let B := A.S.filter (· ≠ 0)
  let M := ∑ v ∈ B, A.c v
  let N := ∑ v ∈ A.S.filter (· = 0), A.c v
  have hm : 0 < M := by
    obtain ⟨v,hv,hne⟩ := hn
    exact sum_pos (fun _ hh => A.pos _ (mem_filter.mp hh).1) ⟨v,mem_filter.mpr ⟨hv,hne⟩⟩
  refine ⟨M / ((orbitSet R u).card : ℝ), N,div_pos hm (orbit_pos u),fun x => ?_⟩
  rw [averaged h,orbit_real,← mul_assoc,div_mul_cancel₀ _ (orbit_pos (R := R) u).ne',weight,
    ← sum_filter_add_sum_filter_not A.S (· = 0),add_comm (∑ _ ∈ _, _)]
  congr 1
  · rw [show M = ∑ v ∈ B, A.c v from rfl,sum_mul]
    refine sum_congr rfl fun v hv => ?_
    rw [average_pm (ho _ (mem_filter.mp hv).1 (mem_filter.mp hv).2)]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2]
  have he : average R (0:V) (fun u => wave u x) = 1 := by
    simpa [average_apply,wave] using average_const (R := R) (0:V) 1
  rw [he,mul_one]

end Packet

end
end PolarHeat.Harmonic
