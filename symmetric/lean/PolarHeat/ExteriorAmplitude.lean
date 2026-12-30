/-
Smooth amplitude of the complementary cutoff and localization of its tangential derivative.
-/
import PolarHeat.LocalizedDefect
import PolarHeat.ContractedCenter

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

namespace LocalData
variable (m : LocalData R G q d)

variable {ε r : ℝ} (j : InteriorAt R ((1-ε) • q) G)

def farAmp (ε : ℝ) (b : ℝ × V → ℝ) (p : ℝ × ℝ × V) :=
  m.a.B d (ε*p.1) p.2.1 p.2.2 * m.χ p.2.2 *
    (1 - b (p.2.1, p.2.2 - center q d ε p.2.1))

def farSlope (ε : ℝ) (b : ℝ × V → ℝ) (p : ℝ × ℝ × V) :=
  p.1 * D (0,1,(0:V)) (m.farAmp ε b) p +
    m.farAmp ε b p * (⟪q+p.2.1 • d,d⟫/2 + ⟪p.2.2-p.2.1 • d,d⟫/(2*ε))

lemma far_reg (ε : ℝ) {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (m.farAmp ε b) := by
  have hs : ContDiff ℝ ∞ (center q d ε) := (site_smooth q d ε).comp
    (contDiff_id.prodMk contDiff_const)
  exact ((m.poly.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).mul
    (m.cut.smooth.comp (contDiff_snd.comp contDiff_snd))).mul (contDiff_const.sub
    (hb.comp ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).sub
      (hs.comp (contDiff_fst.comp contDiff_snd))))))

lemma far_deriv (ε : ℝ) {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (t s : ℝ) (x : V) :
    HasDerivAt (fun r => m.farAmp ε b (t,r,x))
      (D (0,1,(0:V)) (m.farAmp ε b) (t,s,x)) s :=
  ((m.far_reg ε hb).differentiable (by simp) (t,s,x)).hasFDerivAt.comp_hasDerivAt
    (l := m.farAmp ε b) (l' := fderiv ℝ (m.farAmp ε b) (t,s,x)) s
    ((hasDerivAt_const s t).prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)))

lemma far_vanish (ε : ℝ) {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b)
    (t s : ℝ) (x : V)
    (h : x ∉ tsupport m.χ ∨ b =ᶠ[𝓝 (s,x-center q d ε s)] fun _ => 1) :
    m.farAmp ε b (t,s,x) = 0 ∧ m.farSlope ε b (t,s,x) = 0 := by
  have he : (fun r => m.farAmp ε b (t,r,x)) =ᶠ[𝓝 s] fun _ => 0 := by
    rcases h with h|h
    · exact Eventually.of_forall fun _ => by simp [farAmp,image_eq_zero_of_notMem_tsupport h]
    have hc : Continuous (center q d ε) :=
      (site_smooth q d ε).continuous.comp (continuous_id.prodMk continuous_const)
    have hg : Continuous (fun r => (r,x-center q d ε r)) := by fun_prop
    filter_upwards [(hg.tendsto s).eventually h] with r hr
    simp [farAmp,show b (r,x-center q d ε r) = 1 from hr]
  have hh : m.farAmp ε b (t,s,x) = 0 := he.eq_of_nhds
  refine ⟨hh,?_⟩
  rw [farSlope,hh,← (m.far_deriv ε hb t s x).deriv,he.deriv_eq]
  simp
end LocalData
end
end PolarHeat.Stratum
