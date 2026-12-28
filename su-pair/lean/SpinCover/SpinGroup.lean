/-
The real spin group in the regular Clifford representation. An element acts by left multiplication (it commutes with all right multiplications), and normalizes the vector space by an oriented orthogonal transformation.
-/
import SpinCover.SpinVector

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev Base (n : ℕ) := ↥(group (realForm n))
abbrev Blades (n : ℕ) := ↥(group (realStructure n))
abbrev Pair (n : ℕ) := Base n × Blades n

def Rotates (g : Pair n) :=
  (∀ i, rep g.2 * R i = R i * rep g.2) ∧
    ∀ x : Plane n, rep g.2 * gamma x = gamma (rep g.1 x) * rep g.2

theorem switch (g : Blades n) {A B : Op (AlgebraSpace n)}
    (h : rep g * A = B * rep g) : rep g⁻¹ * B = A * rep g⁻¹ := by
  have hh := congrArg (fun U => star (rep g)*U*star (rep g)) h
  change star (rep g)*(rep g*A)*star (rep g) = star (rep g)*(B*rep g)*star (rep g) at hh
  rw [← mul_assoc,rep_left,one_mul,← mul_assoc (star (rep g)),mul_assoc _ (rep g),
    rep_right,mul_one] at hh
  rw [rep_inv]
  exact hh.symm

def spinGroup (n : ℕ) : Subgroup (Pair n) where
  carrier := {g | Rotates g}
  one_mem' := by
    refine ⟨fun i => ?_,fun x => ?_⟩ <;> simp
  mul_mem' := by
    rintro ⟨g,a⟩ ⟨h,b⟩ ⟨ha,ha'⟩ ⟨hb,hb'⟩
    constructor
    · intro i
      change rep (a*b) * R i = R i * rep (a*b)
      rw [rep_mul,mul_assoc,hb,← mul_assoc,ha,mul_assoc]
    intro x
    change rep (a*b) * gamma x = gamma (rep g (rep h x)) * rep (a*b)
    rw [rep_mul,mul_assoc,hb',← mul_assoc,ha',mul_assoc]
  inv_mem' := by
    rintro ⟨g,a⟩ ⟨ha,ha'⟩
    constructor
    · intro i
      exact switch a (ha i)
    intro x
    have hh : rep g (rep g⁻¹ x) = x := g.val.apply_symm_apply _
    have h : rep a * gamma (rep g⁻¹ x) = gamma (rep g (rep g⁻¹ x)) * rep a := ha' _
    rw [hh] at h
    exact switch a h

abbrev GroupEl (n : ℕ) := ↥(spinGroup n)

def cover : GroupEl n →* Base n where
  toFun g := g.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def blade : GroupEl n →* Blades n where
  toFun g := g.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem regular_right (g : GroupEl n) (i) : rep (blade g) * R i = R i * rep (blade g) :=
  g.property.1 i

theorem on_vectors (g : GroupEl n) (x : Plane n) :
    rep (blade g) * gamma x = gamma (rep (cover g) x) * rep (blade g) := g.property.2 x
end
end HeatKernel.Spin
