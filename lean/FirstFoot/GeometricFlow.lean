/-
From the group heat equation in a concrete matrix frame to the
flat, shifted heat equation on the determinant-one torus.
-/
import FirstFoot.GeometricWall
import FirstFoot.TorusIdentification

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem Extension.continuous {K : SU n → ℝ} {F : Mat n → ℂ} (h : Extension K F) :
    Continuous K := by
  refine (Complex.continuous_re.comp (h.smooth.continuous.comp continuous_subtype_val)).congr ?_
  intro g
  simp only [Function.comp_apply,h.values,Complex.ofReal_re]

structure Flow (b : Fin n) (K : ℝ → SU n → ℝ) (F : ℝ → Mat n → ℂ) : Prop where
  extension : ∀ s : ℝ, 0 < s → Extension (K s) (F s)
  continuous : ContinuousOn (fun p : ℝ × SU n => laplace b (F p.1) p.2.val)
    (Set.Ioi 0 ×ˢ Set.univ)
  heat : ∀ s : ℝ, 0 < s → ∀ g : SU n,
    HasDerivAt (fun r => (K r g : ℂ)) (laplace b (F s) g.val) s

variable {b : Fin n} {K : ℝ → SU n → ℝ} {F : ℝ → Mat n → ℂ}

theorem Flow.profile_eq (h : Flow b K F) (ht : 0 < t) :
    Torus.profile b K t = fun x => angular b (F t) x * den b x := by
  funext x
  rw [Torus.profile,← (h.extension t ht).values]
  rfl

theorem Flow.radial_eq (h : Flow b K F) (ht : 0 < t) (x : Vec n) :
    radial (Torus.profile b K t) x = laplace b (F t) (groupPoint b x).val * den b x := by
  rw [h.profile_eq ht,radial_identity b (h.extension t ht)]
  rfl

theorem Flow.equation (h : Flow b K F) : Equation (Torus.profile b K) := by
  constructor
  · intro s hs
    rw [h.profile_eq hs]
    exact (angular_smooth b (h.extension s hs).smooth).mul (den_smooth b)
  · let A : ℝ × Vec n → ℝ × SU n := fun p => (p.1,groupPoint b p.2)
    have hc : Continuous A :=
      continuous_fst.prodMk ((groupPoint_cont b).comp continuous_snd)
    have hm : Set.MapsTo A (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ) :=
      fun _ hp => ⟨hp.1,Set.mem_univ _⟩
    have hd := h.continuous.comp hc.continuousOn hm
    have hz : Continuous (fun p : ℝ × Vec n => den b p.2) :=
      (den_smooth b).continuous.comp continuous_snd
    refine (hd.mul hz.continuousOn).congr ?_
    exact fun p hp => h.radial_eq hp.1 p.2
  · intro s hs x
    rw [h.radial_eq hs]
    exact (h.heat s hs (groupPoint b x)).mul_const _

theorem Flow.value (h : Flow b K F) (hi : PointSource b K) (ht : 0 < t) :
    K t = density t :=
  Torus.identify ht (h.extension t ht).continuous (h.extension t ht).central h.equation hi

end
end HeatKernel.FirstFoot.Geometric
