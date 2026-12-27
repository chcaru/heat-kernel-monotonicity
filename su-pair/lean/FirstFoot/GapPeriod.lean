/-
A maximal inversion over the infinite row is detected in one finite family.
The displacement can have nonzero additive period.
-/
import FirstFoot.GapInversion

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

variable {n : ℕ} {P : ℝ} {w : ℤ → ℝ}

def indices (n : ℕ) := Ico (0:ℤ) n ×ˢ Ico (0:ℤ) n

def value (w : ℤ → ℝ) (p : ℤ × ℤ) := w p.1-w (p.1+p.2)

theorem member (hn : 0 < n) (i j : ℤ) : (i%n,(j-i)%n) ∈ indices n := by
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne',Int.emod_lt_of_pos _ hn'⟩,
    mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne',Int.emod_lt_of_pos _ hn'⟩⟩

def Affine (n : ℕ) (P : ℝ) (w : ℤ → ℝ) : Prop :=
  ∀ i j : ℤ, w (i+j*n) = w i+j*P

theorem Affine.reduce (hw : Affine n P w) (hn : 0 < n) (hp : 0 ≤ P)
    {i j : ℤ} (hij : i ≤ j) :
    w i-w j ≤ value w (i%n,(j-i)%n) := by
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have h : 0 ≤ (((j-i)/n:ℤ):ℝ) := by
    exact_mod_cast Int.ediv_nonneg (sub_nonneg.mpr hij) hn'.le
  have h₁ := hw (i%n) (i/n)
  have h₂ := hw (i%n+(j-i)%n) (i/n+(j-i)/n)
  rw [show i%(n:ℤ)+i/n*n = i by rw [Int.emod_def];ring] at h₁
  rw [show i%(n:ℤ)+(j-i)%n+(i/n+(j-i)/n)*n = j by
    rw [Int.emod_def, Int.emod_def]; ring,Int.cast_add] at h₂
  dsimp only [value]
  linarith only [h₁,h₂,mul_nonneg h hp]

theorem affine_step {X Y : ℤ → ℝ} {t u : ℝ}
    (hx : OrderedLift n t X) (hy : OrderedLift n u Y) :
    Affine n (2*(u-t)) (step X Y) := by
  intro i j
  rw [step, step, hy.shift_int,hx.shift_int]
  ring

end GapOrder

end
end HeatKernel.FirstFoot
