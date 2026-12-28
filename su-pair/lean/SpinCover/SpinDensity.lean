/-
Density of the polynomial test algebra and determination of continuous heat densities.
-/
import SpinCover.SpinLimit

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def polynomials (n : ℕ) : Subalgebra ℝ (Space n) where
  carrier := {f | ∃ m, f ∈ tower n m}
  add_mem' := by
    rintro f g ⟨m,hf⟩ ⟨k,hg⟩
    exact ⟨max m k,(tower n _).add_mem (tower_mono n (le_max_left _ _) hf)
      (tower_mono n (le_max_right _ _) hg)⟩
  mul_mem' := by
    rintro f g ⟨m,hf⟩ ⟨k,hg⟩
    exact ⟨m+k,tower_join hf hg⟩
  zero_mem' := ⟨0,(tower n 0).zero_mem⟩
  one_mem' := ⟨0,tower_one n 0⟩
  algebraMap_mem' c := ⟨0,tower_const _ c⟩

theorem separates (n : ℕ) : (polynomials n).SeparatesPoints := by
  intro g h hne
  have ne : embed g - embed h ≠ 0 := sub_ne_zero.mpr (fun e => hne (faithful e))
  obtain ⟨l,hl⟩ := SeparatingDual.exists_ne_zero (R:=ℝ) ne
  refine ⟨_,⟨affine (0,l),⟨1,affine_mem _⟩,rfl⟩,?_⟩
  rw [map_sub] at hl
  simpa only [affine_eval,zero_add] using sub_ne_zero.mp hl

theorem dense (n : ℕ) : Dense (polynomials n : Set (Space n)) := by
  rw [dense_iff_closure_eq,← Subalgebra.topologicalClosure_coe,
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ (separates n)]
  rfl

theorem extend {P : Space n → Prop} (hp : IsClosed {f | P f}) (h : ∀ m, ∀ f ∈ tower n m, P f)
    (f : Space n) : P f :=
  (hp.closure_subset_iff (s := (polynomials n : Set (Space n)))).mpr
    (fun g hg => by obtain ⟨k,hk⟩ := hg; exact h k g hk) (dense n f)

theorem determine (he : ∀ m, ∀ v ∈ tower n m, pairing f v = pairing h v) : f = h := by
  have hh := extend (P:= fun v => pairing f v = pairing h v)
    (isClosed_eq (productForm f).continuous (productForm h).continuous) he (f-h)
  apply sub_eq_zero.mp
  apply energy_zero
  rw [energy,map_sub pairing,LinearMap.sub_apply,hh,sub_self]
end
end HeatKernel.Spin
