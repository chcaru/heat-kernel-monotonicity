/-
Euler–Lagrange identity and conservation of the kinetic energy along the vector field.
-/
import PolarHeat.EnergyDerivative

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


theorem euler_lagrange (h : Regular g z.1) :
    fderiv ℝ (momentum g) z (spray g z) = force g z := by
  rw [momentum_d h.1]
  have he : g z.1 ((g z.1).inverse (correction g z)) = correction g z :=
    DFunLike.congr_fun h.2.invertible.self_comp_inverse (correction g z)
  change g z.1 ((g z.1).inverse (correction g z)) + fderiv ℝ g z.1 z.2 z.2 = _
  rw [he,correction,sub_add_cancel]

lemma conserved (h : Regular g z.1) :
    fderiv ℝ (energy g) z (spray g z) = 0 := by
  have he := energy_d h.1 (spray g z)
  rw [euler_lagrange h] at he
  have hd := energy_split h (spray g z)
  change _ = force g z z.2 + momentum g z (spray g z).2 at hd
  linarith


lemma interval_affine {f : ℝ → ℝ} {c : ℝ} (h : ∀ t : I, HasDerivWithinAt f c I (t:ℝ))
    (t : I) : f t = f 0 + (t:ℝ) * c := by
  let F := fun s => f s - s*c
  have hd : ∀ x ∈ I, HasDerivWithinAt F 0 I x := by
    intro x hx
    have hh := (h ⟨x,hx⟩).sub (((hasDerivAt_id' x).mul_const c).hasDerivWithinAt)
    simpa [F,Pi.sub_def] using hh
  have hz := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (by simp) (show (0:ℝ) ∈ I by simp) t.property
  have he : F t - F 0 = 0 := norm_le_zero_iff.mp (by simpa using hz)
  simp only [F,zero_mul,sub_zero] at he
  linarith

end
end PolarHeat.Geometry
