/-
Pass from a shifted evolution to an arbitrary positive time. No extension of the initial data through time zero is required.
-/
import PolarHeat.ChamberDissipationLaw

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

variable [FiniteDimensional ℝ V]

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

variable [MeasurableSpace V] [BorelSpace V]

theorem positive_time (hn : Natural R n) (h : Equation (panels c.axes) R G)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1})
    (hb : ∀ x ∈ cell c, Mixed c.axes R x) (ht : 0 < t) :
    Law c R n G t := by
  let δ := t/2
  have hp : 0 < δ := half_pos ht
  have h₁ := h.flow hu hp
  have hm : ∀ w ∈ panels c.axes, ∀ y,
      slice (PDE.shifted G δ) δ (w.flip y) = slice (PDE.shifted G δ) δ y :=
    h.mirror _ (shiftTime_pos hp _)
  have h₂ := law hn h₁ hp hm hb
  have he (s : ℝ) (hs : 0 ≤ s) : slice (PDE.shifted G δ) s = G (δ+s) := by
    funext y
    change G (shiftTime δ s) y = _
    rw [shiftTime_eq hp hs]
  have ht' : δ+δ = t := add_halves t
  unfold Law at h₂
  rw [he _ hp.le,ht'] at h₂
  obtain ⟨ha,hb,hc,hd,hf⟩ := h₂
  refine ⟨ha,hb,hc,hd,?_⟩
  have hh : HasDerivAt (fun s => s-δ) 1 t := (hasDerivAt_id' t).sub_const δ
  have he' : t-δ = δ := by linarith
  have hg := hf.comp_of_eq t hh he'.symm
  rw [mul_one] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show δ < t by linarith)] with s hs
  rw [Function.comp_apply,he _ (sub_nonneg.mpr hs.le),add_sub_cancel]

end
end PolarHeat.Chamber
