/-
Probability measure for the Weyl radial problem. In angle coordinates
its density is proportional to the squared Vandermonde times the
one-body weights.
-/
import ClassicalGroups.Scalar
import ClassicalGroups.Integration

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

open MeasureTheory

variable {r : ℕ}

def folded (u : Chamber r) : Coord r := fun i => point (u i)

@[fun_prop] theorem folded_cont : Continuous (folded (r := r)) := by unfold folded; fun_prop

theorem folded_mem (u : Chamber r) : folded u ∈ Set.Icc (0 : Coord r) 1 :=
  ⟨fun _ => (point_mem _).1,fun _ => (point_mem _).2⟩

theorem folded_injective (r : ℕ) : Function.Injective (folded (r := r)) := by
  intro u v h
  exact funext fun i => Subtype.ext (point_strict.injOn (u i).property (v i).property
    (congrFun h i))

theorem folded_surj {x : Coord r} (hx : x ∈ Set.Icc (0 : Coord r) 1) :
    ∃ u : Chamber r, folded u = x := by
  choose u hu using fun i => point_surj (x := x i) ⟨hx.1 i,hx.2 i⟩
  exact ⟨u,funext hu⟩

@[fun_prop] theorem delta_cont : Continuous (delta (R := ℝ) (r := r)) := by
  unfold delta
  simp only [Matrix.det_vandermonde]
  fun_prop

namespace Family

variable (G : Family)

def density (u : Chamber r) := ∏ i, G.weight (u i) / π

def sample (f : Coord r → ℝ) := ∫ u, G.density u * f (folded u) ∂cubeMeasure r

def weyl (f : Coord r → ℝ) := G.sample (fun x => delta x ^ 2 * f x) / G.mass r

@[fun_prop] theorem density_cont : Continuous (G.density (r := r)) := by unfold density; fun_prop

theorem density_nn (u : Chamber r) : 0 ≤ G.density u :=
  prod_nonneg fun _ _ => div_nonneg (G.weight_nn _) pi_pos.le

theorem density_pos {u : Chamber r} (h : ∀ i, (u i).val ∈ Set.Ioo (0:ℝ) π) :
    0 < G.density u :=
  prod_pos fun i _ => div_pos (G.weight_pos (h i)) pi_pos

theorem sample_smul (c : ℝ) (f : Coord r → ℝ) :
    G.sample (fun x => c * f x) = c * G.sample f := by
  simp only [sample,mul_left_comm (G.density _) c,integral_const_mul]

theorem weyl_smul (c : ℝ) (f : Coord r → ℝ) :
    G.weyl (fun x => c * f x) = c * G.weyl f := by
  simp only [weyl,mul_left_comm (delta _ ^ 2) c,sample_smul,mul_div_assoc]

theorem wedge_weight (g : Fin r → ℝ → ℝ) (u : Chamber r) :
    wedge (fun j a => G.weight a / π * g j (point a)) u =
      G.density u * (Matrix.of fun i j => g i (folded u j)).det :=
  Matrix.det_mul_row (fun i => G.weight (u i) / π) _

theorem sample_pair {f g : Fin r → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) :
    G.sample (fun x => (Matrix.of fun i j => f i (x j)).det *
      (Matrix.of fun i j => g i (x j)).det) =
    (r.factorial:ℝ) * (Matrix.of fun i j => G.mean (fun y => f i y * g j y)).det := by
  have h := andreief (f := fun i a => f i (point a))
    (g := fun j a => G.weight a / π * g j (point a))
    (fun i => by fun_prop) (fun i => by fun_prop)
  simp only [wedge_weight] at h
  convert h using 1
  · apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    unfold wedge folded
    ring
  · congr 2
    ext i j
    rw [Matrix.of_apply,Matrix.of_apply,mean,← integral_div]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)


theorem sample_mass (r : ℕ) :
    G.sample (fun x : Coord r => delta x ^ 2) = G.mass r := by
  have h := G.sample_pair (f := fun i : Fin r => G.mode i) (g := fun i : Fin r => G.mode i)
    (fun i => G.mode_cont i) (fun i => G.mode_cont i)
  have hd : (Matrix.of fun i j : Fin r => G.mean fun y => G.mode i y * G.mode j y) =
      Matrix.diagonal (fun i : Fin r => G.mode i 1) := by
    ext i j
    rw [Matrix.of_apply,orthogonality,Matrix.diagonal_apply]
    by_cases he : i = j
    · subst i
      simp
    simp [he,show i.val ≠ j.val from fun hij => he (Fin.ext hij)]
  rw [hd,Matrix.det_diagonal] at h
  have e (x : Coord r) :
      (Matrix.of fun i j : Fin r => G.mode i (x j)).det = G.baseCoeff r * delta x := by
    rw [← character_base G x,character_delta,alternant]
  simp_rw [e,← sq,mul_pow] at h
  rw [G.sample_smul] at h
  rw [mass,eq_div_iff (pow_ne_zero _ (G.baseCoeff_pos r).ne'),mul_comm]
  exact h

theorem weyl_one (r : ℕ) : G.weyl (fun _ : Coord r => 1) = 1 := by
  simp only [weyl,mul_one,sample_mass,div_self (G.mass_pos r).ne']
end Family

end
end HeatKernel.ClassicalGroups
