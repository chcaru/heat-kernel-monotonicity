/-
Newton interpolation and the alternating numerator. The formula is
polynomial and thus needs no assumption about distinct nodes.
-/
import ClassicalGroups.Schur

open Finset Real Filter
open scoped Topology Matrix

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ} {R : Type*} [CommRing R]

def nodes : {r : ℕ} → (Fin r → R) → Matrix (Fin r) (Fin r) R
  | 0, _ => Matrix.of Fin.elim0
  | r+1, x => Matrix.of <| Fin.cons (α := fun _ => Fin (r+1) → R) (fun _ => 1)
      (fun i => Fin.cons (α := fun _ => R) 0
        (fun j => nodes (Fin.tail x) i j * (x j.succ - x 0)))

theorem interpolate (x : Fin r → R) (k : ℕ) (j : Fin r) :
    ∑ i, basis x k i * nodes x i j = x j^k := by
  induction r generalizing k with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [nodes]
    | succ j =>
      simp only [nodes,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,basis_zero,
        basis_succ,mul_one,Finset.sum_mul]
      rw [Finset.sum_comm]
      have H (l : ℕ) :
          ∑ i, x 0^(k-1-l) * basis (Fin.tail x) l i *
              (nodes (Fin.tail x) i j * (x j.succ - x 0)) =
          (x j.succ ^ l * x 0^(k-1-l)) * (x j.succ - x 0) := by
        conv_rhs =>
          arg 1
          arg 1
          change (Fin.tail x j)^l
          rw [← ih]
        rw [Finset.sum_mul,Finset.sum_mul]
        exact sum_congr rfl fun i _ => by ring
      simp_rw [H]
      rw [← Finset.sum_mul,geom_sum₂_mul]
      ring

def delta (x : Fin r → R) := (Matrix.vandermonde x).det

theorem det_nodes (x : Fin r → R) : (nodes x).det = delta x := by
  have h : (Matrix.of (basis x ∘ Fin.val)) * nodes x = (Matrix.vandermonde x)ᵀ := by
    ext i j
    exact interpolate x i.val j
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose,
    show (Matrix.of (basis x ∘ Fin.val)).det = 1 from schur_unit x,one_mul] at this
  exact this

theorem schur_delta (K : Fin r → ℕ) (x : Fin r → R) :
    schur K x * delta x = (Matrix.of fun i j => x j ^ K i).det := by
  rw [schur,← det_nodes,← Matrix.det_mul]
  congr 1
  ext i j
  exact interpolate x _ j

theorem delta_perm (x : Fin r → R) (σ : Equiv.Perm (Fin r)) :
    delta (x ∘ σ) = (↑(Equiv.Perm.sign σ) : ℤ) * delta x :=
  Matrix.det_permute σ (Matrix.vandermonde x)


def perturb (x : Fin r → ℝ) (s : ℝ) (i : Fin r) := (1-s) * x i + s * ((i.val+1:ℝ)/(r+1))

theorem limit_perturb (x : Fin r → ℝ) : Tendsto (perturb x) (𝓝[>] 0) (𝓝 x) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have h : Continuous (perturb x) := by unfold perturb; fun_prop
  simpa [show perturb x 0 = x from funext fun i => by simp [perturb]] using h.tendsto 0

theorem perturb_distinct (x : Fin r → ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective (perturb x s) := by
  suffices ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → perturb x s i ≠ perturb x s j from
    this.mono fun _ h i j he => by_contra fun hi => h i j hi he
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : x i = x j
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) he
    unfold perturb
    rw [h]
    intro hc
    have := (div_left_inj' (by positivity : (r:ℝ)+1 ≠ 0)).mp
      (mul_left_cancel₀ hs.ne' (add_left_cancel hc))
    exact he (Fin.ext (by exact_mod_cast add_right_cancel this))
  have hl := (tendsto_pi_nhds.mp (limit_perturb x) i).sub
    (tendsto_pi_nhds.mp (limit_perturb x) j)
  exact (hl.eventually_ne (sub_ne_zero.mpr h)).mono fun _ hh _ => sub_ne_zero.mp hh

theorem extend_distinct {f g : (Fin r → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Function.Injective x → f x = g x) (x : Fin r → ℝ) : f x = g x :=
  tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto _).comp (limit_perturb x))
    ((hg.tendsto _).comp (limit_perturb x)) ((perturb_distinct x).mono fun _ hs => h _ hs)

theorem schur_continuous (K : Fin r → ℕ) : Continuous (schur K (R := ℝ)) := by
  apply Continuous.matrix_det
  exact continuous_matrix fun _ _ => basis_continuous _ _

theorem schur_perm (K : Fin r → ℕ) (x : Fin r → ℝ) (σ : Equiv.Perm (Fin r)) :
    schur K (x ∘ σ) = schur K x := by
  refine extend_distinct (f := fun y => schur K (y ∘ σ))
    ((schur_continuous K).comp (continuous_pi fun i => continuous_apply (σ i)))
    (schur_continuous K) ?_ x
  intro y hy
  apply mul_right_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr (hy.comp σ.injective))
  change schur K (y ∘ σ) * delta (y ∘ σ) = schur K y * delta (y ∘ σ)
  rw [schur_delta,delta_perm,mul_left_comm,schur_delta]
  exact Matrix.det_permute' σ (Matrix.of fun i j => y j ^ K i)
end
end HeatKernel.ClassicalGroups
