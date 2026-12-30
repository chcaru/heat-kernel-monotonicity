/-
A strict late radial derivative on the displayed order-three segment.
-/
import PolarHeat.SixValue
import PolarHeat.CyclicTransfer
import PolarHeat.CyclicTable

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

namespace Six

variable {v : Fin 6 → V} (h : Frame r v)
include h

theorem derivative :
    HasDerivAt (fun u : ℝ => (elementary r v 3 (u • assemble v values)).re)
      (2*π / √3) 1 := by
  have hd := HasDerivAt.fun_sum (u := triples) (fun s _ => radial_derivative (total s))
  rw [← mul_sum,radial_value,show -2*π*(-1/√3) = 2*π/√3 by ring] at hd
  simp only [elementary_real,Harmonic.wave,real_inner_smul_right,eval h]
  exact hd

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
omit h in
theorem rise (g : Family r m v R) (law : Law L R D) (hd : index v L = 3) :
    InCell L (assemble v values) ∧
    ∀ᶠ t in atTop, 0 < fderiv ℝ (D.profile t) (assemble v values) (assemble v values) := by
  have f := g.model law.form
  refine ⟨cell g.toFrame f.lo f.hi hd,?_⟩
  rcases g.terms law with ⟨_,he⟩|⟨hu,-⟩
  · rw [hd] at he
    exact he.radial (by positivity) (derivative g.toFrame)
  unfold LargeDegree at hu
  omega

end Six
end
end PolarHeat.TypeA
