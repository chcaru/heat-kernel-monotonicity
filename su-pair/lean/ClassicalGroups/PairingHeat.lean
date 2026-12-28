/-
A classical solution has exponentially evolving moments. The spatial
Green identity is used with Neumann endpoints at zero and π.
-/
import ClassicalGroups.TimeIntegral

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

open MeasureTheory

variable {r : ℕ} {t : ℝ} {F : ℝ → Coord r → ℝ}

theorem test_smooth (K : Fin r → ℕ) : ContDiff ℝ 2 (G.testMode K) :=
  AnalyticOnNhd.contDiff fun θ _ => G.testMode_analytic K θ

theorem test_ends (K : Fin r → ℕ) : Ends (G.testMode K) :=
  neumann (f := G.character K) (fun _ => (G.character_analytic _ _).differentiableAt)

theorem pairing_time (hf : G.Flow r F) (K : Fin r → ℕ) (ht : 0 < t) :
    HasDerivAt (fun s => G.pairing (F s) K)
      (-G.eigen K * G.pairing (F t) K) t := by
  let f := fun s u => G.testMode K (unbox u) * (G.jacobian (unbox u) * F s (folded u))
  let d := fun s u => G.testMode K (unbox u) * lap G.jacobian (F s ∘ coords) (unbox u)
  have htst := (G.test_smooth K).continuous.comp unbox_cont
  have hW := (G.jacobian_smooth (r := r)).continuous.comp unbox_cont
  have hc (s : ℝ) (hs : 0 < s) : Continuous (f s) :=
    htst.mul (hW.mul ((hf.spatial s hs).continuous.comp folded_cont))
  have hd (s : ℝ) (hs : 0 < s) (x : Chamber r) : ContinuousAt (Function.uncurry d) (s,x) :=
    (htst.comp continuous_snd).continuousAt.mul
      ((hf.joint s hs (unbox x)).comp (x := (s,x))
      (f := fun p : ℝ × Chamber r => (p.1,unbox p.2)) (by fun_prop))
  have hv := integral_time hc hd (fun s hs u => (hf.equation s hs (unbox u)).const_mul _) ht
  simp_rw [pairing_eq]
  apply ((hv.div_const (π^r)).div_const (G.mass r)).congr_deriv
  have hs := hf.spatial t ht
  have h := green G.jacobian_smooth (hs.comp coords_smooth) (G.test_smooth K)
    (neumann (hs.differentiable (by norm_num))) (G.test_ends K)
  have he : (∫ u, d t u ∂cubeMeasure r) =
      -G.eigen K * (∫ u, f t u ∂cubeMeasure r) := by
    refine h.trans ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    simp only [Function.comp_apply,(G.testMode_flux K).laplacian,f]
    change F t (folded u) * _ = _
    ring
  rw [he,mul_div_assoc,mul_div_assoc]


theorem solve_decay {v : ℝ → ℝ} {a c : ℝ}
    (hd : ∀ s, 0 < s → HasDerivAt v (-a * v s) s)
    (hc : Tendsto v (𝓝[>] 0) (𝓝 c)) (ht : 0 < t) : v t = exp (-a * t) * c := by
  let w := fun s => exp (a*s) * v s
  have h (s : ℝ) (hs : 0 < s) : HasDerivAt w 0 s := by
    apply ((((hasDerivAt_id' s).const_mul a).exp).fun_mul (hd _ hs)).congr_deriv
    ring
  have hc' : Tendsto w (𝓝[>] 0) (𝓝 c) := by
    have hh : Continuous (fun s => exp (a*s)) := by fun_prop
    simpa only [mul_zero,exp_zero,one_mul] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hh.tendsto 0)).mul hc
  have he : w t = c := by
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hc'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h x hx).deriv)
      ht hs
  rw [neg_mul,exp_neg,← he]
  exact (inv_mul_cancel_left₀ (exp_pos _).ne' _).symm

theorem flow_law (hf : G.Flow r F) (ht : 0 < t) : G.AtTime r t (F t) :=
  ⟨(hf.spatial t ht).continuous, hf.symmetric t ht,fun K =>
    solve_decay (v := fun s => G.pairing (F s) K) (fun _ hs => G.pairing_time hf K hs)
      (hf.source _ (G.character_cont K)) ht⟩

theorem flow_unique (hf : G.Flow r F) (ht : 0 < t) :
    Set.EqOn (F t) (G.radial t) (Set.Icc (0 : Coord r) 1) :=
  G.unique ht (G.flow_law hf ht)

theorem flow_angles (hf : G.Flow r F) (ht : 0 < t) :
    F t ∘ coords = G.angular t :=
  funext fun θ => G.flow_unique hf ht (coords_mem θ)
end Family
end
end HeatKernel.ClassicalGroups
