/-
Dual orthogonal axes in the paper's normalization and the rank-one Cartan entry.
-/
import PolarHeat.AxialRoots
import PolarHeat.IrreducibleTable

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n : ℕ} {ρ : ℝ} {d : Fin (n+1) → V}

def dualAxes (ρ : ℝ) (d : Fin (n+1) → V) (i) := ρ⁻¹ • d i

theorem recover (hp : 0 < ρ) (d : Fin (n+1) → V) (i) :
    rescale ρ⁻¹ (dualAxes ρ d i) = d i := by
  rw [rescale,dualAxes,inv_inv,smul_inv_smul₀ hp.ne']

theorem chart (hp : 0 < ρ) (hs : ∀ i, ‖d i‖^2 = ρ)
    (ho : ∀ i j, i ≠ j → ⟪d i,d j⟫ = 0) (hf : space d = ⊤) :
    ClassicalType.Chart ρ⁻¹ (dualAxes ρ d) := by
  have he (i) : ‖dualAxes ρ d i‖^2 = ρ⁻¹ := by
    rw [dualAxes,norm_smul,mul_pow,Real.norm_of_nonneg (by positivity),hs]
    field_simp
  refine ⟨⟨⟨fun i => by rw [he];positivity,?_⟩,he⟩,?_⟩
  · intro i j hn
    rw [dualAxes,dualAxes,real_inner_smul_left,real_inner_smul_right,ho i j hn,mul_zero,mul_zero]
  apply top_unique
  rw [← hf,space,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  rw [← recover hp d i]
  exact (space _).smul_mem _ (space_mem _ i)

theorem Frame.line (f : Frame R q) (ha : a ∈ base R q) (full : ∀ x ∈ base R q, x = a) :
    Nonempty (Cartan R) := by
  let d : Fin 1 → V := fun _ => a
  let ρ := ‖a‖^2
  have hp : 0 < ρ := pow_pos (norm_pos_iff.mpr (f.ne ha.1.1)) _
  have hd : space d = ⊤ := by
    apply top_unique
    rw [← f.span,Submodule.span_le]
    exact fun x hx => full x hx ▸ space_mem d 0
  have hc : ClassicalType.Chart (n := 0) ρ⁻¹ (dualAxes ρ d) := chart hp (fun _ => rfl)
    (fun i j hn => (hn (by omega)).elim) hd
  refine ⟨.line (s := mult R a) (l := mult R ((2:ℝ) • a))
    ⟨hc,f.active.mpr ha.1.1,f.nonneg _,?_⟩⟩
  intro g hg
  rw [recover hp]
  exact f.axial_mass ha full g hg

end
end PolarHeat.Dynkin
