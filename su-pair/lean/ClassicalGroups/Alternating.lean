/-
The alternating moment problem. Permuting the variables cancels the
sign in each summand of the determinant.
-/
import ClassicalGroups.Separation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

open MeasureTheory

variable {r : ℕ}

theorem change_perm (f : Chamber r → ℝ) (σ : Equiv.Perm (Fin r)) :
    (∫ u, f (u ∘ σ) ∂cubeMeasure r) = ∫ u, f u ∂cubeMeasure r := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin r => Angle)
    (fun _ => arcMeasure) σ.symm
  refine Eq.trans ?_ (h.integral_comp' f)
  apply integral_congr_ae
  refine ae_of_all _ fun u => congrArg f ?_
  funext i
  obtain ⟨j,rfl⟩ := σ.symm.surjective i
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  exact (Equiv.piCongrLeft_apply_apply (fun _ => Angle) σ.symm u j).symm

def Alternating (D : Chamber r → ℝ) :=
  ∀ u (σ : Equiv.Perm (Fin r)), D (u ∘ σ) = (↑(Equiv.Perm.sign σ) : ℤ) * D u

theorem Alternating.perm_power {D : Chamber r → ℝ} (h : Alternating D)
    (K : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    (∫ u, D u * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ j, folded u j ^ K (σ j)) ∂cubeMeasure r) =
    ∫ u, D u * ∏ j, folded u j ^ K j ∂cubeMeasure r := by
  rw [← change_perm _ σ]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [h]
  have hp : ∏ j, folded (u ∘ σ) j ^ K (σ j) = ∏ j, folded u j ^ K j :=
    Equiv.prod_comp σ (fun j => folded u j ^ K j)
  rw [hp]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]

theorem Alternating.integral_powers {D : Chamber r → ℝ} (h : Alternating D) (hc : Continuous D)
    (K : Fin r → ℕ) :
    (∫ u, D u * (Matrix.of fun i j => folded u j ^ K i).det ∂cubeMeasure r) =
      (r.factorial:ℝ) * ∫ u, D u * ∏ j, folded u j ^ K j ∂cubeMeasure r := by
  simp only [Matrix.det_apply,Matrix.of_apply,Units.smul_def,zsmul_eq_mul,mul_sum]
  rw [integral_finsetSum]
  · simp_rw [h.perm_power]
    rw [sum_const, card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  · intro σ _
    exact integrable_cube (by fun_prop)

theorem Alternating.zero {D : Chamber r → ℝ} (h : Alternating D) (hc : Continuous D)
    (hs : ∀ K : Fin r → ℕ, (∫ u, D u *
      (Matrix.of fun i j => folded u j ^ K i).det ∂cubeMeasure r) = 0)
    (u : Chamber r) : D u = 0 := by
  refine separate hc (fun K => ?_) u
  exact (mul_eq_zero.mp ((h.integral_powers hc K).symm.trans (hs K))).resolve_left (by positivity)


theorem perturb_inside {x : Coord r} (hx : x ∈ Set.Icc (0 : Coord r) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : Fin r) :
    perturb x s i ∈ Set.Ioo (0:ℝ) 1 := by
  have h : (i.val:ℝ) + 1 < r + (1:ℝ) := by exact_mod_cast Nat.succ_lt_succ i.isLt
  have hb : 0 < (i.val+1:ℝ)/(r+1) := by positivity
  have hc := (div_lt_one (by positivity : (0:ℝ) < r+1)).mpr h
  unfold perturb
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (hx.1 i))
      (mul_pos hs.1 hb)
  · have hh := mul_lt_mul_of_pos_left hc hs.1
    have hl := mul_le_mul_of_nonneg_left (show x i ≤ 1 from hx.2 i) (sub_nonneg.mpr hs.2.le)
    linarith

theorem extend_cube {f g : Coord r → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Function.Injective x → (∀ i, x i ∈ Set.Ioo (0:ℝ) 1) → f x = g x) :
    Set.EqOn f g (Set.Icc (0 : Coord r) 1) := by
  intro x hx
  apply tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto _).comp (limit_perturb x))
    ((hg.tendsto _).comp (limit_perturb x))
  filter_upwards [perturb_distinct x, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs hu
  exact h _ hs (perturb_inside hx hu)

theorem angle_interior {u : Angle} (hu : point u ∈ Set.Ioo (0:ℝ) 1) :
    u.val ∈ Set.Ioo (0:ℝ) π := by
  rcases u.property.1.eq_or_lt with h|hl
  · simp [← h] at hu
  rcases u.property.2.eq_or_lt with h|hr
  · simp [h] at hu
  exact ⟨hl,hr⟩
end
end HeatKernel.ClassicalGroups
