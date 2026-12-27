/-
Translation invariance of the unit-cube integral for functions
with unit periods. All n coordinates, including the omitted one,
are translated at once.
-/
import FirstFoot.WeylSolution
import Mathlib.MeasureTheory.Group.FundamentalDomain

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open scoped Pointwise

def integerMap (n : ℕ) : (Fin n → ℤ) →+ Vec n where
  toFun k i := k i
  map_zero' := by ext; simp
  map_add' k l := by ext; simp

def tile (n : ℕ) : Set (Vec n) := Set.univ.pi fun _ => Set.Ioc (0:ℝ) 1

def Periodic (f : Vec n → ℂ) : Prop :=
  ∀ (k : Fin n → ℤ) (x : Vec n), f (integerMap n k + x) = f x

theorem tile_unique (x : Vec n) :
    ∃! g : (integerMap n).range, g +ᵥ x ∈ tile n := by
  let k := fun i => 1 - ⌈x i⌉
  refine ⟨⟨integerMap n k,AddMonoidHom.mem_range.mpr ⟨k,rfl⟩⟩,?_,?_⟩
  · change integerMap n k + x ∈ tile n
    intro i _
    change 0 < (k i:ℝ) + x i ∧ (k i:ℝ) + x i ≤ 1
    simp only [k,Int.cast_sub,Int.cast_one]
    constructor <;> linarith [Int.le_ceil (x i),Int.ceil_lt_add_one (x i)]
  rintro ⟨y,hy⟩ h
  obtain ⟨l,rfl⟩ := AddMonoidHom.mem_range.mp hy
  change integerMap n l + x ∈ tile n at h
  apply Subtype.ext
  change integerMap n l = integerMap n k
  congr 1
  funext i
  have hi : 0 < (l i:ℝ) + x i ∧ (l i:ℝ) + x i ≤ 1 := h i (Set.mem_univ _)
  have he : ⌈x i⌉ = 1 - l i := by
    rw [Int.ceil_eq_iff,Int.cast_sub,Int.cast_one]
    constructor <;> linarith
  simp [k,he]

theorem tile_domain (n : ℕ) : IsAddFundamentalDomain (integerMap n).range (tile n) volume :=
  IsAddFundamentalDomain.mk' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet
    tile_unique

theorem translate {f : Vec n → ℂ} (h : Periodic f) (u : Vec n) :
    (∫ x, f (u + x) ∂cube n) = ∫ x, f x ∂cube n := by
  let G := (integerMap n).range
  haveI : Countable ↥G := (Set.countable_range (integerMap n)).to_subtype
  haveI : VAddInvariantMeasure G (Vec n) volume :=
    ⟨fun g s _ => measure_preimage_add _ _ _⟩
  have hi : ∀ (g : G) x, f (g +ᵥ x) = f x := by
    rintro ⟨v,hv⟩ x
    obtain ⟨k,rfl⟩ := AddMonoidHom.mem_range.mp hv
    exact h k x
  have hc : cube n = volume.restrict (tile n) := by
    rw [cube,← Measure.restrict_pi_pi,volume_pi]
    rfl
  rw [hc,← (measurePreserving_add_left volume u).setIntegral_image_emb
    (measurableEmbedding_const_vadd u)]
  exact ((tile_domain n).vadd_of_comm u).setIntegral_eq (tile_domain n) hi

end
end HeatKernel.FirstFoot.Torus
