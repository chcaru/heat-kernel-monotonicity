/-
Local distances on short straight pieces imply the global upper
bound, by subdivision. A ray attaining it is a metric segment.
-/
import PolarHeat.LocalFlats

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*} [MetricSpace X] {L : Submodule ℤ V} {f : V → X} {a : X}

namespace LocalFlats

variable (M : LocalFlats X L) {x v : V}

lemma line (hf : f ∈ M.charts a) {s t : ℝ} (hst : s ≤ t) (h : (t-s) * ‖v‖ < M.r) :
    dist (f (x + s • v)) (f (x + t • v)) = (t-s) * ‖v‖ := by
  have he : ‖x + s • v - (x + t • v)‖ = (t-s) * ‖v‖ := by
    rw [norm_sub_rev,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hst)]
  exact (M.small _ _ hf _ _ (he.trans_lt h)).trans he

lemma ray (hf : f ∈ M.charts a) {s t : ℝ} (hst : s ≤ t) (h : (t-s) * ‖v‖ < M.r) :
    dist (f (s • v)) (f (t • v)) = (t-s) * ‖v‖ := by
  simpa only [zero_add] using M.line (x := 0) hf hst h

theorem short (hf : f ∈ M.charts a) (x y : V) : dist (f x) (f y) ≤ ‖x-y‖ := by
  let v := y-x
  obtain ⟨h,hp,-,hr⟩ := scale_step M.positive ‖v‖
  have he : ∀ t ∈ Set.Icc (0:ℝ) 1, dist (f x) (f (x + t • v)) ≤ t * ‖v‖ := by
    refine scaled_induction (P := fun t => dist (f x) (f (x + t • v)) ≤ t * ‖v‖) hp ?_ ?_
    · intro t ht ht'
      have hd : (t-0) * ‖v‖ < M.r := by
        rw [sub_zero]
        exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans_lt hr
      simpa using (M.line (x := x) hf ht.1 hd).le
    intro t _ _ _ h1
    have hd : (t-(t-h)) * ‖v‖ < M.r := by nlinarith [norm_nonneg v]
    have hh := M.line (x := x) hf (sub_le_self _ hp.le) hd
    refine (dist_triangle _ (f (x + (t-h) • v)) _).trans ?_
    linarith
  simpa only [v, one_smul, one_mul, add_sub_cancel, norm_sub_rev y x] using he 1 (by simp)

theorem realizes (hf : f ∈ M.charts a) (he : dist a (f v) = ‖v‖) :
    Segment (fun t : ℝ => f (t • v)) := by
  have hl (s t : ℝ) : dist (f (s • v)) (f (t • v)) ≤ |s-t| * ‖v‖ := by
    simpa only [← sub_smul,norm_smul,Real.norm_eq_abs] using M.short hf (s • v) (t • v)
  intro s hs t ht
  simp only [zero_smul,one_smul,M.center _ _ hf,he]
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm,abs_sub_comm]; exact this t ht s hs (le_of_not_ge h)
  refine (hl s t).antisymm ?_
  have hs' := hl 0 s
  have ht' := hl t 1
  rw [zero_smul,M.center _ _ hf,zero_sub,abs_neg,abs_of_nonneg hs.1] at hs'
  rw [one_smul,abs_of_nonpos (sub_nonpos.mpr ht.2)] at ht'
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [dist_triangle a (f (s • v)) (f v), dist_triangle (f (s • v)) (f (t • v)) (f v)]

end LocalFlats
end
end PolarHeat
