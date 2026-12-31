/-
Directional integration by parts with a compactly supported scalar test and a locally Lipschitz vector field.
-/
import PolarHeat.LocalRademacher

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℝ}

local notation "ι" => Fin (Module.finrank ℝ V)
local notation "e" => stdOrthonormalBasis ℝ V
open Stratum

def traceTerm (A : V → V) (v x : V) := deriv (fun s : ℝ => ⟪A (x+s • v),v⟫) 0

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma lip_pair (ha : LocallyLipschitz A) (v : V) : LocallyLipschitz (fun x => ⟪A x,v⟫) := by
  have hd : ContDiff ℝ 1 (fun x : V => ⟪x,v⟫) := contDiff_id.inner ℝ contDiff_const
  exact hd.locallyLipschitz.comp ha

lemma flux_direction (ha : LocallyLipschitz A) (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) (v : V) :
    let g := fun x => fderiv ℝ f x v * ⟪A x,v⟫ + f x * traceTerm A v x
    Integrable g ∧ (∫ x, g x) = 0 := by
  have hl := lip_pair ha v
  apply lip_integral (lip_mul hf.locallyLipschitz hl) hk.mul_right v
  filter_upwards [ae_deriv hl] with x hx
  have he := fixed_line hx v
  have hh := (fixed_line (hf.differentiable one_ne_zero x) v).fun_mul he
  simpa only [zero_smul,add_zero,traceTerm,he.deriv] using! hh

end
end PolarHeat.Chamber
