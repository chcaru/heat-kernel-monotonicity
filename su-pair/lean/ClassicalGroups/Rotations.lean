/-
The torus in a compatible frame and its additive coordinates. Every
relative group element lies on a shortest-angle torus arc.
-/
import ClassicalGroups.Motions

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U V : Motion E} {r e : ℕ}

theorem phase_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ) :
    ∃ U : Motion E, ∀ i, U (b i) = cis (a i) • b i := by
  classical
  let c := fun i => cis (a i) • b i
  have hc : Orthonormal ℂ c := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simp only [c,inner_smul_left,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : i = j
    · subst j
      simp [← cis_neg,← cis_add]
    simp [h]
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range c) := by
    have h : ⊤ = Submodule.span ℂ (Set.range b) := by
      rw [← OrthonormalBasis.coe_toBasis,Module.Basis.span_eq]
    rw [h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have ne : cis (a i) ≠ 0 := Complex.exp_ne_zero _
    have he := (Submodule.span ℂ (Set.range c)).smul_mem (cis (a i))⁻¹
      (Submodule.subset_span (Set.mem_range_self i))
    exact (inv_smul_smul₀ ne (b i)) ▸ he
  let b' := OrthonormalBasis.mk hc hs
  refine ⟨b.equiv b' (Equiv.refl ι),fun i => ?_⟩
  rw [OrthonormalBasis.equiv_apply_basis]
  simp [b',c]

namespace Frame

variable (b : Frame T r e)

def turn (θ : Coord r) : Motion E := (phase_basis b.b (doubled e θ)).choose

theorem turn_diag (θ : Coord r) : Diagonal b (b.turn θ) θ :=
  (phase_basis b.b (doubled e θ)).choose_spec

def rotate (θ : Coord r) : group T := ⟨b.turn θ, (b.turn_diag θ).mem⟩

@[simp] theorem rotate_apply (θ : Coord r) (i) :
    (b.rotate θ).val (b.b i) = cis (doubled e θ i) • b.b i :=
  b.turn_diag θ i

theorem rotate_eq {g : group T} {θ : Coord r} (h : Diagonal b g.val θ) : b.rotate θ = g :=
  Subtype.ext (motion_eq b.b fun i => (b.rotate_apply θ i).trans (h i).symm)

@[simp] theorem rotate_zero : b.rotate 0 = 1 := by
  apply b.rotate_eq
  rintro ((i|i)|j) <;> simp [doubled]

theorem rotate_add (θ ξ : Coord r) : b.rotate (θ+ξ) = b.rotate θ * b.rotate ξ := by
  apply b.rotate_eq
  intro i
  have he : doubled e (θ+ξ) i = doubled e θ i + doubled e ξ i := by
    rcases i with (i|i)|j <;> simp [doubled]
    ring
  change (b.rotate θ).val ((b.rotate ξ).val (b.b i)) = _
  rw [rotate_apply,map_smul,rotate_apply,he,cis_add,smul_smul,mul_comm]

@[simp] theorem rotate_neg (θ : Coord r) : b.rotate (-θ) = (b.rotate θ)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← rotate_add,neg_add_cancel,rotate_zero])

theorem rotate_sub (θ ξ : Coord r) : b.rotate (θ-ξ) = (b.rotate ξ)⁻¹ * b.rotate θ := by
  rw [sub_eq_neg_add,rotate_add,rotate_neg]

end Frame


theorem turn_exists [FiniteDimensional ℂ E] (hr : 0 < r) (he : e ≤ 1)
    (hn : Module.finrank ℂ E = 2*r+e) (g : group T) :
    ∃ (b : Frame T r e) (θ : Coord r), Principal θ ∧ b.rotate θ = g := by
  obtain ⟨b,θ,hp,hd⟩ := diagonal g.property.1 g.property.2 hr he hn
  exact ⟨b,θ,hp,b.rotate_eq hd⟩
end Polar
end
end HeatKernel.ClassicalGroups
