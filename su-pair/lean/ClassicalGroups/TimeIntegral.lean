/-
Differentiating the weak heat equation against a fixed continuous test
on the folded torus. Compact time strips provide domination.
-/
import ClassicalGroups.Flow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

open MeasureTheory

variable {r : ℕ}

theorem integral_time {f d : ℝ → Chamber r → ℝ} (hf : ∀ s, 0 < s → Continuous (f s))
    (hd : ∀ s, 0 < s → ∀ x, ContinuousAt (Function.uncurry d) (s,x))
    (h : ∀ s, 0 < s → ∀ x, HasDerivAt (fun t => f t x) (d s x) s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ u, f s u ∂cubeMeasure r) (∫ u, d t u ∂cubeMeasure r) t := by
  let S := Set.Icc (t/2) (t+1)
  have hs : S ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  have hp {s : ℝ} (he : s ∈ S) : 0 < s := (half_pos ht).trans_le he.1
  have hc : IsCompact (S ×ˢ (Set.univ : Set (Chamber r))) := isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := Function.uncurry d)
    (fun p hv => (hd _ (hp hv.1) p.2).continuousWithinAt)
  have hd' : Continuous (d t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hd t ht x).comp (x := x) (f := fun y => (t,y)) (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := cubeMeasure r)
    (F := f) (F' := d) (bound := fun _ => M) hs ?_ (integrable_cube (hf t ht))
    hd'.aestronglyMeasurable ?_ (integrable_const M) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (hf s hs).aestronglyMeasurable
  · exact ae_of_all _ fun u s h => hM (s,u) ⟨h,Set.mem_univ _⟩
  · exact ae_of_all _ fun u s hs => h s (hp hs) u

namespace Family

variable (G : Family)

theorem density_jacobian (u : Chamber r) :
    G.density u * delta (folded u)^2 = G.jacobian (unbox u) / π^r := by
  rw [density,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

theorem weyl_integral (f : Coord r → ℝ) :
    G.weyl f = (∫ u, G.jacobian (unbox u) * f (folded u) ∂cubeMeasure r) / π^r / G.mass r := by
  simp only [weyl,sample,← integral_div,← mul_assoc,density_jacobian, div_mul_eq_mul_div]

theorem pairing_eq (f : Coord r → ℝ) (K : Fin r → ℕ) :
    G.pairing f K =
      (∫ u, G.testMode K (unbox u) * (G.jacobian (unbox u) * f (folded u))
        ∂cubeMeasure r) / π^r / G.mass r := by
  rw [pairing,weyl_integral]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    change G.jacobian (unbox u) * (f (folded u) * G.character K (folded u)) =
      G.character K (folded u) * (G.jacobian (unbox u) * f (folded u))
    ring
end Family

end
end HeatKernel.ClassicalGroups
