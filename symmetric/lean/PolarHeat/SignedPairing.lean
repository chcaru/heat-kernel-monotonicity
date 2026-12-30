/-
Tests on generators for the integer and half-integer period lattices.
-/
import PolarHeat.EvenMinimum
import PolarHeat.SignedWeights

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

lemma on_extension : integerOn (L ⊔ Submodule.span ℤ {y}) x ↔
    integerOn L x ∧ ∃ k : ℤ, ⟪x,y⟫ = k := by
  refine ⟨fun h => ⟨fun z hz => h z (Submodule.mem_sup_left hz),
    h y (Submodule.mem_sup_right (Submodule.subset_span rfl))⟩,?_⟩
  rintro ⟨h,k,hk⟩ z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨a,ha⟩ := h u hu
  exact ⟨a+i*k,by rw [inner_add_right,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,
    ha,hk,Int.cast_add,Int.cast_mul]⟩

lemma on_cube : integerOn (cube f) x ↔ ∀ i, ∃ a : ℤ, ⟪x,f i⟫ = a := by
  refine ⟨fun h i => h _ (unit_mem f i),fun h _ hz => TypeA.integral_span ?_ hz⟩
  rintro _ ⟨i,rfl⟩
  exact h i

lemma on_half : integerOn (half f) x ↔ integerOn (cube f) x ∧
    ∃ k : ℤ, ∑ i, ⟪x,f i⟫ = 2*k := by
  rw [half,on_extension,real_inner_smul_right,inner_sum]
  exact and_congr_right' (exists_congr fun k => by constructor <;> intro <;> linarith)

lemma Chart.on_even (h : Chart r f) :
    integerOn (even f) x ↔ integerOn (cube f) x ∨ integerOn (cube f) (x-spinor r f) := by
  constructor
  · intro g
    obtain ⟨a,ha⟩ := g _ (sum_mem f 0 0)
    rw [inner_add_right] at ha
    by_cases he : a = a/2*2
    · left
      apply on_cube.mpr
      intro i
      obtain ⟨b,hb⟩ := g _ (diff_mem f i 0)
      refine ⟨b+a/2,?_⟩
      rw [inner_sub_right] at hb
      have hh : (a:ℝ) = ((a/2:ℤ):ℝ)*2 := by exact_mod_cast he
      rw [Int.cast_add];linarith
    right
    apply on_cube.mpr
    intro i
    obtain ⟨b,hb⟩ := g _ (diff_mem f i 0)
    refine ⟨b+a/2,?_⟩
    rw [inner_sub_right] at hb
    have hh : (a:ℝ) = ((a/2:ℤ):ℝ)*2+1 := by
      exact_mod_cast (show a = a/2*2+1 by omega)
    rw [inner_sub_left,h.spin_value,Int.cast_add];linarith
  rintro (g|g)
  · exact fun _ hz => g _ (even_le _ hz)
  intro z hz
  apply TypeA.integral_span _ hz
  rintro _ ⟨i,j,rfl⟩
  obtain ⟨a,ha⟩ := on_cube.mp g i
  obtain ⟨b,hb⟩ := on_cube.mp g j
  rw [inner_sub_left,h.spin_value] at ha hb
  refine ⟨a+b+1,?_⟩
  rw [inner_add_right,Int.cast_add,Int.cast_add,Int.cast_one];linarith

end
end PolarHeat.ClassicalType
