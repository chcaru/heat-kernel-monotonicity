/-
Bootstrap a classical solution of the spray to smoothness on any open regular interval.
-/
import PolarHeat.SprayRegular
import PolarHeat.SpraySubinterval

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace GeodesicFamily

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

variable {f : ℝ → E × E} {a b : ℝ}

lemma smooth_solution {c : ℝ} (hf : ∀ᶠ t in 𝓝 c,
    HasDerivAt f (spray g (f t)) t ∧ Regular g (f t).1) : ContDiffAt ℝ ∞ f c := by
  obtain ⟨W,hW,ho,hc⟩ := _root_.mem_nhds_iff.mp hf
  have hd : DifferentiableOn ℝ f W := fun t ht =>
    (hW ht).1.differentiableAt.differentiableWithinAt
  suffices hh : ContDiffOn ℝ ∞ f W from hh.contDiffAt (ho.mem_nhds hc)
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨hd,by simp,?_⟩
    apply ContDiffOn.congr (f:=spray g ∘ f)
    · intro t ht
      obtain ⟨hr,hp⟩ := (hW ht).2
      exact ((spray_smooth (z:=f t) hr hp).of_le (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp_contDiffWithinAt t (ih t ht)
    exact fun _ ht => (hW ht).1.deriv

end GeodesicFamily
end
end PolarHeat.Geometry
