/-
All the weights are strictly positive by the bracket identity and ordered lifts alone.
-/
import FirstFoot.FreeWindow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pinning.Window

open IntegerLaw Laurent RayCount Contour Sampling

variable {m n r : ℕ} {T a b : ℝ} (w : Window m n r T)

theorem interlacing (A : Deformation w.P) (hb : 0 < b) (hw : w.minor A.B b) :
    ∃ U : ℤ → ℝ, Gaps w.X U ∧ Splits U w.c (field w.c A.B) := by
  have hx : Tails w.X := w.hx.summable_odds w.ht
  have hy : Tails w.Y := w.hy.summable_odds w.ht
  have hz : Tails w.Z := w.hz.summable_odds w.ht
  have hp : 0 < (hx.law w.c).mass 0 := (hx.active _).mass_zero
  have hh := coefficient_bracket (c := w.c) (b := b) hx hy hz (rapid A) hw
  obtain ⟨u,hu⟩ := opposite_multiplier hy hz w.hy w.hz w.size w.c (b*(hx.law w.c).mass 0)
  exact from_bracket hx w.hx w.ht (entire (rapid A) w.c).neg (field_rolls w.c A.B)
    (field_centered w.c A)
    (fun x => (boundary A w.c x (.inl (Complex.ofReal_im x))).1)
    (fun x => (boundary A w.c _ (.inr (im x π))).1) hh
    (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hp).ne') hu
    (fun _ => opposite_pos hy hz (mul_pos hb hp) w.c _)

theorem strict_weight (A : Deformation w.P) (hb : 0 < b) (hw : w.minor A.B b) (i : ℤ) :
    0 < weight w.X w.c A.B i := by
  obtain ⟨_,hg,h⟩ := w.interlacing A hb hw
  exact h.strict_weight hg w.hx w.ht w.hi i

end Pinning.Window

end
end HeatKernel.FirstFoot
