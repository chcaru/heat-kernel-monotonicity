/-
The heat equation forces the fourth-order sign on every balanced slice.
-/
import ClassicalGroups.TraceCurvature

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


theorem Family.trace_time (F : Family n) (h : i ≠ j) :
    iteratedDeriv 2 (fun r => D (clock n) F.val (tip i r)) 0 =
      q n 1 * D (clock n) (F.A i j) 0 := by
  have he := D_line (F.A_smooth i j) 0 (clock n)
  have hd := D_line (smooth_D (F.G_smooth i) (column i)) 0 (clock n)
  have ha (x : ℝ) : (0:E n) + x • clock n = origin n x := by ext <;> simp [clock,origin]
  simp_rw [ha,F.one_second h] at hd
  simp_rw [ha] at he
  have hu := hd.unique (he.const_mul (q n 1))
  rw [← hu,Family.G,mixed (smooth_D F.smooth (column i)),funext (mixed F.smooth (clock n) (column i))]
  simpa only [zero_add,tip] using D2_line (smooth_D F.smooth (clock n)) 0 (column i)

theorem trace_sign (b : Fin n) {t : ℝ} (h : Central (heat b t)) (ht : Triple i j k) :
    (2*(n:ℝ)+1)*(heat b t).ha i j i i + n*(n-2:ℝ)*(heat b t).ha i j k k < 0 := by
  let F := heat b t
  have he : (fun r => (2*π)^2 * D (clock n) F.val (tip i r)) =ᶠ[𝓝 0]
      (fun r => time t 0 * ((F.X i j r + r * deriv (F.X i j) r) +
        (2*((n:ℝ)-1))*(curvature r * F.X i j r) + n*(n-2:ℝ)*F.Y i j k r)) := by
    filter_upwards [tip_admissible i] with r hr
    rw [← F.trace_tip ht,show (2*π)^2 * D (clock n) F.val (tip i r) =
      time t (tip i r).1 * F.trace (tip i r) from heat_radial (by have := h.hn;omega) b t hr]
    simp [tip,column]
  have hm := he.iteratedDeriv_eq 2
  have hf := F.ray_A i j i
  have hg := F.ray_A j k i
  have hc := curvature_analytic.contDiffAt (n := ((2:ℕ) : WithTop ℕ∞))
  have hs : ContDiff ℝ ∞ (F.X i j) := hf
  have hs' := (contDiff_infty_iff_deriv.mp hs).2
  have hu : ContDiff ℝ ∞ (F.Y i j k) := hg
  have ha := (contDiff_infty.mp hs 2).contDiffAt (x := 0)
  have ha' := (contDiff_infty.mp hs' 2).contDiffAt (x := 0)
  have hy := (contDiff_infty.mp hu 2).contDiffAt (x := 0)
  have hd : ContDiff ℝ ∞ (fun r => D (clock n) F.val (tip i r)) :=
    (smooth_D F.smooth _).comp (by unfold tip;fun_prop)
  rw [iteratedDeriv_const_mul _ (contDiff_infty.mp hd 2).contDiffAt,
    iteratedDeriv_const_mul _ (by fun_prop),F.trace_time ht.ij] at hm
  have heq := F.trace_value ht (h.zero i j ht.ij)
  simp only [F.trace_tip ht] at heq
  rw [heq] at hm
  have hn := mul_neg_of_pos_of_neg (sq_pos_of_pos (by positivity : 0 < 2*π))
    (mul_neg_of_pos_of_neg (one_pos ht.ij) (h.crossing i j ht.ij))
  exact neg_of_mul_neg_right (hm.symm.trans_lt hn) (time_pos t 0).le


structure Turning (F : Family n) : Prop extends Central F where
  balanced : ∀ {S : Finset (Fin n)} {i j : Fin n}, Cut S i j → 2*S.card = n →
    D (step S) (D (step S) (F.A i j)) 0 < 0

theorem heat_turn (b : Fin n) (h : Central (heat b t)) : Turning (heat b t) := by
  refine ⟨h,?_⟩
  intro S i j hs hh
  obtain ⟨k,hk⟩ := third_index (by have := h.hn;omega) hs.ne
  exact (heat b t).equal_neg h.hn hs hh hk (h.quartic i j hs.ne) (trace_sign b h hk)

theorem selected_turn : ∀ᶠ m : ℕ in atTop, Turning (chosen m) :=
  central.mono (fun _ h => heat_turn 0 h)
end
end HeatKernel.FirstFoot.Branches
