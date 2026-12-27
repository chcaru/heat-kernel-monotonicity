/-
Differentiate the translation identity on the compact cube to
compute the multiplier of every second directional derivative.
-/
import FirstFoot.TorusFrequency
import FirstFoot.TorusIntegral

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem coefficient_deriv (q : Fin n → ℤ) {f g : ℝ → Vec n → ℂ} {a b : ℝ}
    (ha : a < t) (hb : t < b)
    (hf : ∀ r ∈ Set.Icc a b, Continuous (f r))
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.univ))
    (hd : ∀ r ∈ Set.Icc a b, ∀ x, HasDerivAt (fun s => f s x) (g r x) r) :
    HasDerivAt (fun s => coefficient q (f s)) (coefficient q (g t)) t := by
  have hw : Continuous (fun x => conj (Weyl.wave q x)) := continuous_star.comp (wave_cont q)
  refine integral_deriv (f := fun s x => f s x * conj (Weyl.wave q x))
    (g := fun s x => g s x * conj (Weyl.wave q x)) ha hb ?_ ?_ ?_
  · exact fun r hr => (hf r hr).mul hw
  · exact hg.mul (hw.comp continuous_snd).continuousOn
  · exact fun r hr x => (hd r hr x).mul_const _

variable {f : Vec n → ℂ}

theorem direction_coeff (hf : ContDiff ℝ 1 f) (hp : Periodic f) (q : Fin n → ℤ)
    (v : Vec n) : coefficient q (direction v f) = rate q v * coefficient q f := by
  let F := fun s : ℝ => fun x => f (s • v + x)
  let G := fun s : ℝ => fun x => direction v f (s • v + x)
  have he : HasDerivAt (fun s => coefficient q (F s)) (coefficient q (G 0)) 0 := by
    refine coefficient_deriv (f := F) (g := G) q (show (-1:ℝ) < 0 by norm_num)
      zero_lt_one ?_ ?_ (fun r _ x => along hf v x r)
    · exact fun r _ => hf.continuous.comp (continuous_const.add continuous_id)
    · exact ((direction_cont hf v).comp
        ((continuous_fst.smul continuous_const).add continuous_snd)).continuousOn
  have hs := (wave_line q v).mul_const (coefficient q f)
  have hh : (fun s => coefficient q (F s)) =
      (fun s : ℝ => Weyl.wave q (s • v) * coefficient q f) :=
    funext fun s => translate_coeff hp q (s • v)
  rw [hh] at he
  simpa only [G,zero_smul,zero_add] using he.unique hs

theorem second_coeff (hf : ContDiff ℝ 2 f) (hp : Periodic f) (q : Fin n → ℤ)
    (v : Vec n) : coefficient q (second v f) = (rate q v)^2 * coefficient q f := by
  have h : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  rw [second,direction_coeff (direction_smooth hf v) (direction_periodic h hp v),
    direction_coeff h hp,sq,mul_assoc]

end
end HeatKernel.FirstFoot.Torus
