/-
The limiting logarithmic derivative at the exceptional foot, in the unscaled chord direction.
-/
import PolarHeat.ExceptionalRationalTotals
import PolarHeat.ExceptionalStratum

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

variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

theorem Certified.first_slope (c : Certified T) (d : Diagram r a) (h : Restricted r m a R)
    (H : Riemann.StarFlow R G) :
    let w := weights T a
    let q := T.e.point w
    let v := chord T w
    let z := ((T.e.c:ℝ)*T.e.b)⁻¹ * (m * earlySum T.e T.roots / 2)
    z ≠ 0 ∧ Tendsto (fun t => fderiv ℝ (G t) q v / G t q) (𝓝[>] 0) (𝓝 z) := by
  have hb : (T.e.b : ℝ) ≠ 0 := by exact_mod_cast c.checked.edge.bpos.ne'
  have hc : (T.e.c : ℝ) ≠ 0 := by exact_mod_cast c.checked.edge.cpos.ne'
  have hh := d.toData c.checked c.orbits (d.central h H.central)
  have he := c.line d h H.central
  have ht := Stratum.first_log H he (by rw [real_inner_comm];exact hh.orthogonal c.checked)
  have hs := (d.frame c.checked c.orbits).short_sum (d.rows h c.checked c.orbits) T.e
  refine ⟨mul_ne_zero (inv_ne_zero (mul_ne_zero hc hb))
    (div_ne_zero (mul_ne_zero h.positive.ne' c.short) two_ne_zero),?_⟩
  rw [← hs,mul_div_cancel_left₀ _ two_ne_zero,c.checked.chord_eq]
  simpa only [map_smul,smul_eq_mul,mul_div_assoc] using!
    ht.const_mul ((T.e.c:ℝ)*T.e.b)⁻¹

end
end PolarHeat.Exceptional
