/-
Expectation identities for the Weyl probability density. Each Schur
polynomial is a finite combination of the determinant tests.
-/
import ClassicalGroups.Uniqueness

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

open MeasureTheory

variable {r : ℕ} {t : ℝ}

def expected (t : ℝ) (f : Coord r → ℝ) := G.weyl (fun x => G.radial t x * f x)

def law (t : ℝ) (u : Chamber r) :=
  G.density u * delta (folded u)^2 * G.radial t (folded u) / G.mass r

theorem law_cont (r : ℕ) (ht : 0 < t) : Continuous (G.law (r := r) t) := by
  have h := G.radial_continuous r ht
  unfold law
  fun_prop

theorem law_nn (ht : 0 < t) (u : Chamber r) : 0 ≤ G.law t u :=
  div_nonneg (mul_nonneg (mul_nonneg (G.density_nn _) (sq_nonneg _))
    (G.radial_pos ht (folded_mem u).1).le) (G.mass_pos _).le

theorem expected_eq (t : ℝ) (f : Coord r → ℝ) :
    G.expected t f = ∫ u, G.law t u * f (folded u) ∂cubeMeasure r := by
  rw [expected,weyl,sample,← integral_div]
  exact integral_congr_ae (ae_of_all _ fun u => by dsimp [law]; ring)

theorem expected_one (r : ℕ) (ht : 0 < t) : G.expected t (fun _ : Coord r => 1) = 1 := by
  simpa only [expected,mul_one] using G.radial_mass r ht

theorem expected_mul (t c : ℝ) (f : Coord r → ℝ) :
    G.expected t (fun x => c * f x) = c * G.expected t f := by
  simp only [expected_eq,mul_left_comm (G.law _ _) c,integral_const_mul]

theorem expected_const (r : ℕ) (ht : 0 < t) (c : ℝ) :
    G.expected t (fun _ : Coord r => c) = c := by
  simpa [expected_one G r ht] using G.expected_mul t c (fun _ : Coord r => 1)

theorem expected_sum {ι : Type*} (ht : 0 < t) (s : Finset ι) (f : ι → Coord r → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    G.expected t (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, G.expected t (f i) := by
  simp only [expected_eq,mul_sum]
  exact integral_finsetSum _ fun i hi =>
    integrable_cube ((G.law_cont r ht).mul ((hf i hi).comp folded_cont))

theorem schur_expansion (K : Fin r → ℕ) (x : Coord r) :
    (∏ i, G.scale (K i)) * schur K x =
      ∑ L ∈ Fintype.piFinset (fun i => range (K i+1)),
        (∏ i, G.cutoff (K i) (L i)) * G.character L x := by
  refine extend_distinct (continuous_const.mul (schur_continuous K))
    (continuous_finsetSum _ fun i _ => continuous_const.mul (G.character_cont i)) ?_ x
  intro y hy
  apply mul_right_cancel₀ (show delta y ≠ 0 from Matrix.det_vandermonde_ne_zero_iff.mpr hy)
  simp only [Pi.mul_apply,mul_assoc,schur_delta,Finset.sum_mul,character_delta,powers_alternant]

theorem expected_schur (K : Fin r → ℕ) (ht : 0 < t) :
    (∏ i, G.scale (K i)) * G.expected t (schur K) =
      ∑ L ∈ Fintype.piFinset (fun i => range (K i+1)),
        (∏ i, G.cutoff (K i) (L i)) * (exp (-G.eigen L * t) * G.character L 1) := by
  rw [← expected_mul]
  simp_rw [schur_expansion]
  rw [G.expected_sum ht _ (fun L x =>
    (∏ i, G.cutoff (K i) (L i)) * G.character L x) (fun i _ => continuous_const.mul
    (G.character_cont _))]
  exact sum_congr rfl fun L _ => by rw [expected_mul,expected, G.radial_spectral L ht]

theorem source_schur (K : Fin r → ℕ) :
    Tendsto (fun t => G.expected t (schur K)) (𝓝[>] 0) (𝓝 (schur K 1)) := by
  let a := ∏ i, G.scale (K i)
  have ha : 0 < a := prod_pos fun i _ => G.scale_pos _
  let H := fun s => ∑ L ∈ Fintype.piFinset (fun i => range (K i+1)),
        (∏ i, G.cutoff (K i) (L i)) * (exp (-G.eigen L * s) * G.character L 1)
  have h : Continuous (fun s => H s / a) := by unfold H; fun_prop
  have he : H 0 / a = schur K 1 := by
    simp only [H,mul_zero,exp_zero,one_mul,← schur_expansion, a]
    exact mul_div_cancel_left₀ _ ha.ne'
  rw [← he]
  apply (tendsto_nhdsWithin_of_tendsto_nhds (h.tendsto 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (div_eq_iff ha.ne').mpr ((G.expected_schur K hs).symm.trans (mul_comm ..))
end Family
end
end HeatKernel.ClassicalGroups
