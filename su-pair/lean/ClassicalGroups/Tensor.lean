/-
Tensorization of the angular equation and the determinantal product
rule. The weights and the one-variable functions may vanish.
-/
import ClassicalGroups.Flux

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ}

def tensor (f : Fin r → ℝ → ℝ) (x : Coord r) := ∏ i, f i (x i)

def bump (f g : Fin r → ℝ → ℝ) (x : Coord r) :=
  ∑ i, (∏ j ∈ univ.erase i, f j (x j)) * g i (x i)

def blockDet (f : Fin r → ℝ → ℝ) (x : Coord r) :=
  (Matrix.of fun i j => f i (x j)).det

def bumpDet (f g : Fin r → ℝ → ℝ) (x : Coord r) :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    bump (f ∘ σ) (g ∘ σ) x

theorem block_eq (f : Fin r → ℝ → ℝ) (x : Coord r) :
    blockDet f x = ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      tensor (f ∘ σ) x := by
  simp only [blockDet,Matrix.det_apply,Matrix.of_apply,Units.smul_def,zsmul_eq_mul,
    tensor,Function.comp_apply]

theorem slice_tensor (f : Fin r → ℝ → ℝ) (x : Coord r) (i : Fin r) :
    slice (tensor f) x i = fun u => (∏ j ∈ univ.erase i, f j (x j)) * f i u := by
  funext u
  unfold slice tensor
  rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

variable {w : ℝ → ℝ} {f g : Fin r → ℝ → ℝ}

theorem flux_tensor (h : ∀ i u, FluxAt w (f i) (w u * g i u) u) :
    FluxEq (tensor (fun _ => w)) (tensor f) (fun x => tensor (fun _ => w) x * bump f g x) := by
  intro x
  let W := tensor (r := r) (fun _ => w)
  refine ⟨fun i => W x * ((∏ j ∈ univ.erase i, f j (x j)) * g i (x i)), ?_, by rw [← mul_sum]; rfl⟩
  intro i
  rw [slice_tensor,slice_tensor,show W x = (∏ j ∈ univ.erase i, w (x j)) * w (x i)
    from (prod_erase_mul _ (fun j => w (x j)) (mem_univ i)).symm]
  dsimp only
  rw [show ∀ a b c d : ℝ, a * b * (c * d) = a * (c * (b * d)) from fun _ _ _ _ => by ring]
  exact ((h i (x i)).smul _).scale _

theorem flux_block (h : ∀ i u, FluxAt w (f i) (w u * g i u) u) :
    FluxEq (tensor (fun _ => w)) (blockDet f)
      (fun x => tensor (fun _ => w) x * bumpDet f g x) := by
  have hh := FluxEq.sum (s := univ (α := Equiv.Perm (Fin r))) fun σ =>
    (flux_tensor (f := f ∘ σ) (g := g ∘ σ) (fun i u => h (σ i) u)).smul
      ((Equiv.Perm.sign σ : ℤ) : ℝ)
  convert hh using 1
  · exact funext (block_eq f)
  · funext x
    rw [bumpDet,mul_sum]
    exact sum_congr rfl fun σ _ => mul_left_comm ..

theorem bump_eigen (f : Fin r → ℝ → ℝ) (a : Coord r) (x : Coord r) :
    bump f (fun i u => a i * f i u) x = (∑ i, a i) * tensor f x := by
  rw [bump,tensor,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,prod_erase_mul _ _ (mem_univ i)]

theorem bumpDet_eigen (f : Fin r → ℝ → ℝ) (a : Coord r) (x : Coord r) :
    bumpDet f (fun i u => a i * f i u) x = (∑ i, a i) * blockDet f x := by
  rw [bumpDet,block_eq,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm (∑ i, a i),← Equiv.sum_comp σ a]
  exact congrArg (_ * ·) (bump_eigen (f ∘ σ) (a ∘ σ) x)

theorem time_block {F : ℝ → Fin r → ℝ → ℝ} {t : ℝ}
    (h : ∀ i u, HasDerivAt (fun s => F s i u) (g i u) t) (x : Coord r) :
    HasDerivAt (fun s => blockDet (F s) x) (bumpDet (F t) g x) t := by
  simp only [block_eq,bumpDet]
  apply HasDerivAt.fun_sum
  intro σ _
  have hh := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => F s (σ i) (x i))
    (f' := fun i => g (σ i) (x i)) (x := t) (fun i _ => h (σ i) (x i))
  exact hh.const_mul _
end
end HeatKernel.ClassicalGroups
