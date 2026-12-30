/-
The two separate edge slopes and their residual after summing the full tied eigenspace.
-/
import PolarHeat.TieLevel
import PolarHeat.ExtensionRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable {τ : Type} {D : Spectrum V τ}
variable [DiscreteTopology (even (n := 2) f)] [IsZLattice ℝ (even (n := 2) f)]

lemma tied_derivative (h : Family (n := 2) r 3 0 1 f R) (p : Law (even f) R D)
    (h₀ : ∀ x, D.layer 0 x = 1) :
    HasDerivAt (fun u => D.layer (rate (minimum 2 r 1 3)) (track f 1 2 u))
      ((63-66)*π*√3/2) (1/3) := by
  have he := ((third_cube.const_mul 84).add
    (((first_cos.const_mul 3).add_const 1).const_mul (44/4)))
  rw [grassmannian_level h p h₀]
  convert! he using 1
  · ext1 u
    simp only [unitVector,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
      track,(edge h.toChart u).1,(edge h.toChart u).2]
    ring
  ring

theorem tie_rise (h : Family (n := 2) r 3 0 1 f R) (p : Law (even f) R D)
    (h₀ : ∀ x, D.layer 0 x = 1) : NormalRise (even f) D.profile := by
  have ha := (weights h).attained
  have hg : TypeA.Leading D (minimum 2 r 1 3) (D.layer (rate (minimum 2 r 1 3))) :=
    ⟨ha.positive,p.first ha.lower,p.nonconstant ha,0,1,one_pos,fun _ => by ring⟩
  have ht := h.foot (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have he : ((63:ℝ)-66)*π*√3/2 ≠ 0 := by norm_num
  exact track_rise p hg ht he (tied_derivative h p h₀)

end
end PolarHeat.ClassicalType.Band
