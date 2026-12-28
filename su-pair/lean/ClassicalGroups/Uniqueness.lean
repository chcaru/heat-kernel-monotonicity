/-
Uniqueness of a continuous symmetric density from the entire family of
Jacobi determinant tests. Includes coincidence and endpoint values.
-/
import ClassicalGroups.Spectral
import ClassicalGroups.Alternating

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

open MeasureTheory

variable {r : ℕ}

def pairing (f : Coord r → ℝ) (K : Fin r → ℕ) :=
  G.weyl (fun x => f x * G.character K x)

def tilted (f : Coord r → ℝ) (u : Chamber r) := G.density u * delta (folded u) * f (folded u)

theorem tilted_cont {f : Coord r → ℝ} (hf : Continuous f) : Continuous (G.tilted f) := by
  unfold tilted
  fun_prop

theorem tilted_alt {f : Coord r → ℝ} (hf : ∀ x (σ : Equiv.Perm (Fin r)), f (x ∘ σ) = f x) :
    Alternating (G.tilted f) := by
  intro u σ
  have hd : G.density (u ∘ σ) = G.density u := Equiv.prod_comp σ (fun i => G.weight (u i) / π)
  rw [tilted,tilted,hd, show folded (u ∘ σ) = folded u ∘ σ by rfl, hf, delta_perm]
  ring

theorem pairing_integral (f : Coord r → ℝ) (K : Fin r → ℕ) :
    (∫ u, G.tilted f u * G.alternant K (folded u) ∂cubeMeasure r) = G.pairing f K * G.mass r := by
  rw [pairing,weyl,div_mul_cancel₀ _ (G.mass_pos _).ne',sample]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [tilted,← character_delta]
  ring

theorem vanishes {D : Chamber r → ℝ} (hd : Alternating D) (hc : Continuous D)
    (h : ∀ K : Fin r → ℕ, (∫ u, D u * G.alternant K (folded u) ∂cubeMeasure r) = 0)
    (u : Chamber r) : D u = 0 := by
  refine hd.zero hc (fun K => ?_) u
  have hp : 0 < ∏ i, G.scale (K i) := prod_pos fun _ _ => G.scale_pos _
  apply (mul_eq_zero.mp _).resolve_left hp.ne'
  rw [← integral_const_mul]
  simp_rw [mul_left_comm (∏ i, G.scale (K i)) (D _), powers_alternant, mul_sum]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro L _
    simp_rw [mul_left_comm (D _) (∏ i, G.cutoff (K i) (L i))]
    rw [integral_const_mul,h,mul_zero]
  · intro L _
    have ha : Continuous (G.alternant L) := by
      simp_rw [show G.alternant L = fun x => G.character L x * delta x from
        funext fun x => (G.character_delta L x).symm]
      exact (G.character_cont _).mul delta_cont
    exact integrable_cube (by fun_prop)


theorem pairing_unique {f g : Coord r → ℝ} (hf : Continuous f) (hg : Continuous g)
    (af : ∀ x (σ : Equiv.Perm (Fin r)), f (x ∘ σ) = f x)
    (ag : ∀ x (σ : Equiv.Perm (Fin r)), g (x ∘ σ) = g x)
    (h : ∀ K, G.pairing f K = G.pairing g K) :
    Set.EqOn f g (Set.Icc (0 : Coord r) 1) := by
  let D := fun u => G.tilted f u - G.tilted g u
  have hd : Alternating D := by
    intro u σ
    unfold D
    rw [G.tilted_alt af,G.tilted_alt ag,mul_sub]
  have hc : Continuous D := (G.tilted_cont hf).sub (G.tilted_cont hg)
  have hh (K : Fin r → ℕ) : (∫ u, D u * G.alternant K (folded u) ∂cubeMeasure r) = 0 := by
    have ha : Continuous (G.alternant K) := by
      rw [show G.alternant K = fun x => G.character K x * delta x from
        funext fun x => (G.character_delta K x).symm]
      exact (G.character_cont _).mul delta_cont
    simp only [D,sub_mul]
    rw [integral_sub,G.pairing_integral, G.pairing_integral, h,sub_self]
    · exact integrable_cube ((G.tilted_cont hf).mul (ha.comp folded_cont))
    · exact integrable_cube ((G.tilted_cont hg).mul (ha.comp folded_cont))
  apply extend_cube hf hg
  intro x hx hi
  obtain ⟨u,rfl⟩ := folded_surj (x := x) ⟨fun i => (hi i).1.le, fun i => (hi i).2.le⟩
  have hn := G.density_pos (u := u) (fun i => angle_interior (hi i))
  exact mul_left_cancel₀ (mul_ne_zero hn.ne' (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
    (sub_eq_zero.mp (G.vanishes hd hc hh u))

/-- The spectral definition with the squared Vandermonde Weyl density.
Only the values on the closed cube enter the integral. -/
structure AtTime (r : ℕ) (t : ℝ) (f : Coord r → ℝ) : Prop where
  cont : Continuous f
  symm : ∀ x (σ : Equiv.Perm (Fin r)), f (x ∘ σ) = f x
  spectrum : ∀ K, G.pairing f K = exp (-G.eigen K * t) * G.character K 1

theorem at_time {t : ℝ} (r : ℕ) (ht : 0 < t) : G.AtTime r t (G.radial t) :=
  ⟨G.radial_continuous _ ht, G.radial_symmetric ht,fun K => G.radial_spectral K ht⟩

theorem unique {t : ℝ} (ht : 0 < t) {f : Coord r → ℝ} (hf : G.AtTime r t f) :
    Set.EqOn f (G.radial t) (Set.Icc (0 : Coord r) 1) :=
  G.pairing_unique hf.cont (G.radial_continuous _ ht) hf.symm (G.radial_symmetric ht)
    fun K => (hf.spectrum K).trans ((G.at_time r ht).spectrum K).symm
end Family
end
end HeatKernel.ClassicalGroups
