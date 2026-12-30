/-
The vertical pullback satisfies the exact radial identity.
-/
import PolarHeat.LocalShot
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}

namespace Shot

variable (H : Normal g x U L) (B : frame g x A)

variable {P : E × E → E}

def fibre (P : E × E → E) (q : E × E) :=
  (fderiv ℝ P q).comp (ContinuousLinearMap.inr ℝ E E)

def pull (g : E → Form E) (P : E × E → E) (q : E × E) :=
  (g (P q)).bilinearComp (fibre P q) (fibre P q)

omit [FiniteDimensional ℝ E] in
theorem pull_eq (g : E → Form E) (P : E × E → E) (q : E × E) (v w : E) :
    pull g P q v w = g (P q) (fderiv ℝ P q (0,v)) (fderiv ℝ P q (0,w)) := rfl

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem pull_smooth (hp : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ P q ∧ ContDiffAt ℝ ∞ g (P q)) :
    ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ (pull g P) q := by
  obtain ⟨S,hS,ho,hz⟩ := _root_.mem_nhds_iff.mp hp
  have hs : ContDiffOn ℝ ∞ (pull g P) S := by
    rw [contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro w q hq
    have ha : ContDiffAt ℝ ∞ P q ∧ ContDiffAt ℝ ∞ g (P q) := hS hq
    have hd := ha.1.fderiv_right (m := ∞) (by simp)
    exact (((ha.2.comp q ha.1).clm_apply (hd.clm_apply (contDiffAt_const (c := (0,u))))).clm_apply
      (hd.clm_apply (contDiffAt_const (c := (0,w))))).contDiffWithinAt
  filter_upwards [ho.mem_nhds hz] with q hq
  exact hs.contDiffAt (ho.mem_nhds hq)

include H B

theorem radial : ∀ᶠ q in 𝓝 (x,(0:E)), pull g (arrival A U) q q.2 = innerSL ℝ q.2 := by
  filter_upwards [vertical H B,(small B).eventually H.family.radial_metric,
    continuousAt_fst.eventually B] with q hv hr hb
  ext w
  rw [pull_eq,hv,hv]
  exact (hr (A q.1 w)).trans (hb.2 q.2 w)
end Shot
end
end PolarHeat.Geometry
