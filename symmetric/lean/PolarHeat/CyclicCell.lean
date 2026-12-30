/-
Nearest-point test for unsorted coordinates, with the precise extra period congruence.
-/
import PolarHeat.CyclicBisectors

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
namespace Frame
variable (h : Frame r e)
include h

variable (lo : coroots e ≤ L) (hi : L ≤ weights e)
include lo hi

theorem cell_iff_subsets :
    InCell L x ↔ (∀ i j, ⟪root r e i j,x⟫ ≤ 1) ∧
      ∀ s : Finset (Fin n), 0 < s.card → s.card < n → n / index e L ∣ s.card →
        (∑ i ∈ s, atIndex r e x i) ≤ (s.card:ℝ)*(n-s.card)/(2*n) := by
  constructor
  · intro hx
    exact ⟨h.q_width (cell_iff.mpr fun _ hz => (cell_iff.mp hx) _ (lo hz)),
      fun s _ _ hs => (h.vertex_bound _ _).mp (cell_iff.mp hx _ ((h.extra lo hi).mpr hs))⟩
  rintro ⟨hw,hv⟩
  refine cell_iff.mpr fun z hz => ?_
  obtain ⟨a,ha⟩ := exists_nat_gt (‖z‖^2/r)
  exact h.bisectors lo hi hw (fun s hp hn hm => (h.vertex_bound x s).mpr
    (hv s hp hn ((h.extra lo hi).mp hm))) a hz ((div_lt_iff₀ h.pos).mp ha).le

end Frame
end
end PolarHeat.TypeA
