/-
Divisibility of the fundamental pairing detects the full order of the generator.
-/
import PolarHeat.ExceptionalQuotient

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Diagram
variable (h : Diagram r a) (c : Certified T)
include h c

theorem pair (i j) :
    ⟪fundamental T r a i,weights T a j⟫ = (T.M i j:ℝ) / T.δ := by
  rw [fundamental,weight,rescale,real_inner_smul_left,h.gram_dual c.checked c.orbits]
  have hr := h.pos
  have hp : 0 < (T.δ:ℝ) := by exact_mod_cast c.checked.δpos
  field_simp

theorem divisible (e : T.Residues) (b : ℤ)
    (hb : b • weights T a T.first ∈ lattice a) : T.δ ∣ b := by
  obtain ⟨k,hk⟩ := (h.frame c.checked c.orbits).dual_int T.first _ hb
  change ⟪fundamental T r a T.first, b • weights T a T.first⟫ = _ at hk
  rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,h.pair c,← mul_div_assoc,
    div_eq_iff (show (T.δ:ℝ) ≠ 0 by exact_mod_cast c.checked.δpos.ne')] at hk
  have ht : b * T.M T.first T.first = k * T.δ := by exact_mod_cast hk
  have hu := dvd_mul_of_dvd_right e.generator b
  rw [mul_sub,mul_one,ht] at hu
  exact (dvd_sub_right (dvd_mul_left T.δ k)).mp hu

end Diagram

end
end PolarHeat.Exceptional
