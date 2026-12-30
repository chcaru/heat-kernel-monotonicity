/-
All pole coefficients including every equality of resonant levels, with one common functional.
-/
import PolarHeat.ZonalNorm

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

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable [FiniteDimensional ℝ V] [DiscreteTopology (even f)] [IsZLattice ℝ (even f)]
    {τ : Type} {D : Spectrum V τ}

open MeasureTheory

structure Pole (r s : ℝ) (f : Fin (n+1) → V) {τ : Type} (D : Spectrum V τ)
    (T : (V → ℝ) →ₗ[ℝ] ℝ) : Prop where
  pos : 0 < T 1
  norm : ∀ J B, Aligned J → Aligned B →
    T (tensor r s f J * tensor r s f B) = gram s J B * T 1
  coefficient : ∀ J, Aligned J → ∀ e : ℝ,
    T (tensor r s f J * D.layer (rate e)) =
      if level r s J = rate e then T 1 else 0

theorem projection (h : Weights r 0 s f R) (hs : 0 < s) (d : Law (even f) R D)
    (h₀ : ∀ x, D.layer 0 x = 1) :
    ∃ T, Pole r s f D T := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨N,hn⟩ := d.dimensions
  obtain ⟨μ,hμ,K,a⟩ := exists_average (even f)
  obtain ⟨T,ht⟩ := linear_integral a (w := jac R N) (by unfold jac Factor.phase; fun_prop)
  have hT : T 1 = ∫ x, jac R N x * D.layer 0 x ∂μ := by
    rw [ht 1 continuous_const,funext h₀];rfl
  refine ⟨T,hT.symm ▸ a.mass_pos d.toRadialLaw hn (d.heat 1 one_pos),
    fun _ _ => tensor_norm h hs d.form a hn ht,?_⟩
  intro J hJ e
  obtain ⟨A,hA,he⟩ := d.packet e
  have hg : Test (even f) R e (D.layer (rate e)) := by
    rw [← he]
    exact ⟨hA.periodic,A.smooth,hA.equation⟩
  rw [ht _ ((tensor_smooth _ _ _ _).continuous.mul hg.2.1.continuous)]
  simp only [Pi.mul_apply,← mul_assoc]
  split
  · rename_i h'
    have hf := tensor_test h hs d.form.toSimple hJ h'.symm
    rw [a.coefficient d.toRadialLaw hn hf d.heat d.pole,tensor_zero hs,one_mul,hT]
  rename_i h'
  exact cross_zero a d.form hn (tensor_test h hs d.form.toSimple hJ (scale r s J))
    hg (by rwa [scale])

end Spheres
end
end PolarHeat.ClassicalType
