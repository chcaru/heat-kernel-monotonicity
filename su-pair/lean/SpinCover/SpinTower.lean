/-
The filtered algebra of matrix polynomials and its finite-dimensional levels.
-/
import SpinCover.SpinFields

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev Coeff (n : ℕ) := ℝ × (PairOp n →L[ℝ] ℝ)

def affine : Coeff n →ₗ[ℝ] Space n where
  toFun l := ⟨fun g => l.1 + l.2 (embed g),continuous_const.add (l.2.continuous.comp embed_cont)⟩
  map_add' l k := ContinuousMap.ext fun g => by
    change l.1 + k.1 + (l.2 (embed g) + k.2 (embed g)) = l.1 + l.2 (embed g) + (k.1 + k.2 (embed g))
    abel
  map_smul' c l := ContinuousMap.ext fun g => smul_add c l.1 (l.2 (embed g)) |>.symm

@[simp] theorem affine_eval (l : Coeff n) (g : GroupEl n) :
    affine l g = l.1 + l.2 (embed g) := rfl

def tower (n m : ℕ) : Submodule ℝ (Space n) := (LinearMap.range affine)^m

instance level_finite (n m : ℕ) : FiniteDimensional ℝ ↥(tower n m) := by
  have h : (LinearMap.range (affine (n:=n))).FG :=
    (Submodule.fg_top _).mp Module.Finite.fg_top
  exact Module.Finite.of_fg (h.pow m)

theorem tower_succ (n m : ℕ) : tower n (m+1) = tower n m * LinearMap.range affine :=
  pow_succ _ m

theorem tower_join {m k : ℕ} {f g : Space n} (hf : f ∈ tower n m) (hg : g ∈ tower n k) :
    f*g ∈ tower n (m+k) := by
  rw [tower,pow_add]
  exact Submodule.mul_mem_mul hf hg

theorem affine_mem (l : Coeff n) : affine l ∈ tower n 1 := by
  rw [tower,pow_one]
  exact ⟨l,rfl⟩

theorem tower_mono (n : ℕ) : Monotone (tower n) := by
  have hone : (1 : Space n) ∈ tower n 1 := by
    convert affine_mem ((1,0) : Coeff n)
    exact ContinuousMap.ext (fun _ => (add_zero _).symm)
  exact monotone_nat_of_le_succ fun _ f hf => by simpa only [mul_one] using tower_join hf hone

theorem tower_const (m : ℕ) (c : ℝ) : algebraMap ℝ (Space n) c ∈ tower n m := by
  apply tower_mono n (Nat.zero_le m)
  rw [tower,pow_zero,Submodule.mem_one]
  exact ⟨c,rfl⟩

theorem tower_one (n m : ℕ) : (1 : Space n) ∈ tower n m := by
  simpa only [map_one] using tower_const (n:=n) m 1

theorem tower_induction {Q : ℕ → Space n → Prop}
    (hc : ∀ c, Q 0 (algebraMap ℝ (Space n) c))
    (ha : ∀ c, Q 1 (affine c))
    (hadd : ∀ m f g, Q m f → Q m g → Q m (f+g))
    (hmul : ∀ m f g, f ∈ tower n m → g ∈ tower n 1 → Q m f → Q 1 g → Q (m+1) (f*g))
    {m : ℕ} {f : Space n} (hf : f ∈ tower n m) : Q m f := by
  induction m generalizing f with
  | zero =>
    rw [tower,pow_zero,Submodule.mem_one] at hf
    obtain ⟨c,rfl⟩ := hf
    exact hc c
  | succ m ih =>
    rw [tower_succ] at hf
    refine Submodule.mul_induction_on hf ?_ (hadd _)
    rintro f h g ⟨c,rfl⟩
    exact hmul m f _ h (affine_mem _) (ih h) (ha c)

theorem Change.stable (φ : Change n) {m : ℕ} {f : Space n} (hf : f ∈ tower n m) :
    φ.pull f ∈ tower n m := by
  refine tower_induction (Q := fun k g => φ.pull g ∈ tower n k)
    (tower_const 0) (fun c => ?_) (fun k f g a b => ?_) (fun _ _ _ _ _ a b => ?_) hf
  · convert affine_mem (c.1,c.2.comp φ.linear) using 1
    exact ContinuousMap.ext (fun g => by rw [φ.eval,affine_eval,φ.represents];rfl)
  · rw [map_add]
    exact (tower n k).add_mem a b
  exact tower_join a b
end
end HeatKernel.Spin
