/-
Signed-coordinate root families. All axes have squared length r, with reciprocal axes for the roots.
-/
import PolarHeat.FullA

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


def even (f : Fin (n+1) → V) := Submodule.span ℤ {z | ∃ i j, z = f i + f j}

def half (f : Fin (n+1) → V) := cube f ⊔ Submodule.span ℤ {(1/2:ℝ) • ∑ i,f i}

def entry (r : ℝ) (f : Fin (n+1) → V) (x : V) (i) := ⟪rescale r (f i),x⟫

structure Chart (r : ℝ) (f : Fin (n+1) → V) : Prop extends Square f r where
  spans : space f = ⊤

def Rows (R : ι → Factor V) (d : Fin (n+1) → V) (s l m : ℝ) : Prop :=
  ∀ g : V → ℝ, Function.Even g →
    mass R g = s * (∑ i, g (d i)) + l * (∑ i, g ((2:ℝ) • d i)) +
      m/2 * ∑ i, ∑ j, if i = j then 0 else pair g (d i) (d j)

structure Data (r s l m : ℝ) (f : Fin (n+1) → V)
    (R : ι → Factor V) (L : Submodule ℤ V) : Prop extends Chart r f where
  short : 0 ≤ s
  long : 0 ≤ l
  middle : 0 < m
  rows : Rows R (rescale r ∘ f) s l m
  lo : even f ≤ L
  hi : L ≤ half f
  doubled : 0 < l → cube f ≤ L
  single : 0 < s → L ≤ cube f

lemma Data.box (d : Data r s l m f R L) (h : L = cube f) : PositiveForm R L := by
  rw [h]
  exact PositiveForm.box f r d.toSquare d.spans ⟨s,l,m,d.short,d.long,d.middle.le,d.rows⟩

namespace Chart
variable (h : Chart r f)
include h

lemma kronecker (i j) : entry r f (f j) i = if i = j then 1 else 0 := h.dual i j

lemma value (x : V) (i) : ⟪f i,x⟫ = r * entry r f x i := by
  rw [entry,rescale,real_inner_smul_left,mul_inv_cancel_left₀ h.positive.ne']

lemma pairing (x y : V) : ⟪x,y⟫ = r * ∑ i, entry r f x i * entry r f y i := by
  rw [h.hf.form (show x ∈ space f by rw [h.spans];trivial),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [h.size,← Square.coord,h.value y]
  unfold entry
  ring

lemma squares (x : V) : ‖x‖^2 = r * ∑ i, entry r f x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,h.pairing]
  simp only [sq]

lemma ext (he : ∀ i, entry r f x i = entry r f y i) : x = y := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [h.pairing]
  have ht (i) : entry r f (x-y) i = 0 :=
    (inner_sub_right ..).trans (sub_eq_zero.mpr (he i))
  simp [ht]

lemma cube_entry (hz : z ∈ cube f) (i) : ∃ k : ℤ, entry r f z i = k := by
  refine TypeA.integral_span ?_ hz
  rintro _ ⟨j,rfl⟩
  exact ⟨if i = j then 1 else 0,by simp [h.dual]⟩

end Chart
end
end PolarHeat.ClassicalType
