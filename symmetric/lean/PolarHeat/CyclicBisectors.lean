/-
A descent in squared norm reduces every bisector to a root or a central vertex.
-/
import PolarHeat.CyclicExistence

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

lemma bisectors (hx : ∀ i j, ⟪root r e i j,x⟫ ≤ 1)
    (hv : ∀ s : Finset (Fin n), 0 < s.card → s.card < n → vertex e s ∈ L →
      2 * ⟪x,vertex e s⟫ ≤ ‖vertex e s‖^2)
    (a : ℕ) (hz : z ∈ L) (hb : ‖z‖^2 ≤ a*r) : 2 * ⟪x,z⟫ ≤ ‖z‖^2 := by
  have hp := h.pos
  induction a generalizing z with
  | zero =>
    have ht : z = 0 := norm_eq_zero.mp (by
      simp only [Nat.cast_zero,zero_mul] at hb
      nlinarith [norm_nonneg z])
    simp [ht]
  | succ a ih =>
    by_cases h₀ : z = 0
    · simp [h₀]
    by_cases hw : ∀ i j, ⟪root r e i j,z⟫ < 2
    · obtain ⟨s,ha,hs,rfl⟩ := h.subset_value (hi hz) (h.short (hi hz) hw) h₀
      exact hv _ ha hs hz
    push Not at hw
    obtain ⟨i,j,hz'⟩ := hw
    have hij : i ≠ j := by rintro rfl; norm_num [diff] at hz'
    have ht : 2*r ≤ ⟪z,e i-e j⟫ := by
      rw [real_inner_comm,inner_sub_left,h.value,h.value]
      rw [diff] at hz'
      nlinarith
    have he : ‖z-(e i-e j)‖^2 ≤ a*r := by
      rw [norm_sub_sq_real,h.length hij]
      rw [Nat.cast_succ] at hb
      linarith
    have hd := ih (L.sub_mem hz (lo (coroot e i j))) he
    have hq := cell_iff.mp (h.cell hx) _ (coroot e i j)
    rw [inner_sub_right,norm_sub_sq_real,h.length hij] at hd
    rw [h.length hij] at hq
    linarith

end Frame
end
end PolarHeat.TypeA
