/-
Explicit integral witnesses and the first mixed level.
-/
import PolarHeat.EvenFrequencyMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

def plus (r : ℝ) (f : Fin (n+1) → V) (i j) := rescale r (f i) + rescale r (f j)
def minus (r : ℝ) (f : Fin (n+1) → V) (i j) := rescale r (f i) - rescale r (f j)
def dbl (r : ℝ) (f : Fin (n+1) → V) (i) := (2:ℝ) • rescale r (f i)

namespace Chart
variable (h : Chart r f)
include h

lemma plus_value (i j k) : ⟪plus r f i j,f k⟫ = duad i j k := by
  simp [plus,inner_add_left,h.dual,duad,unit]

lemma dbl_value (i k) : ⟪dbl r f i,f k⟫ = twice i k := by
  simp [dbl,real_inner_smul_left,h.dual,twice,unit]

lemma plus_mem (i j) : integerOn (half f) (plus r f i j) := by
  rw [on_half,on_cube]
  simp only [h.plus_value,duad,unit,Pi.add_apply]
  refine ⟨fun k => ⟨(if i = k then 1 else 0) + (if j = k then 1 else 0),by simp⟩,1,?_⟩
  simp [sum_add_distrib]
  norm_num

lemma plus_nonzero (he : i ≠ j) : plus r f i j ≠ 0 := by
  intro hz
  have hf := h.plus_value i j i
  simp [hz,duad,unit,he.symm] at hf

lemma mag_plus (i j) : magnitude f (plus r f i j) = duad i j := by
  ext1 k
  rw [magnitude,h.plus_value,abs_of_nonneg]
  simp [duad,unit]
  split_ifs <;> norm_num

lemma mag_dbl (i) : magnitude f (dbl r f i) = twice i := by
  ext1 k
  rw [magnitude,h.dbl_value,abs_of_nonneg]
  simp [twice,unit]
  split_ifs <;> norm_num

end Chart

lemma Dispersion.mid_attained (h : Dispersion r s l m f R) (hn : 1 ≤ n) :
    Attained (half f) R (mixedCost n r s l m) := by
  have he : (0 : Fin (n+1)) ≠ 1 := by
    rw [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_one'];simp [Nat.mod_eq_of_lt (by omega : 1 < n+1)]
  refine ⟨fun _ hx h₀ => (h.mid_bound hx h₀).1,plus r f 0 1,h.plus_mem _ _,
    h.plus_nonzero he,?_⟩
  exact (h.mid_bound (h.plus_mem _ _) (h.plus_nonzero he)).2.mpr ⟨0,1,he,h.mag_plus _ _⟩

end
end PolarHeat.ClassicalType
