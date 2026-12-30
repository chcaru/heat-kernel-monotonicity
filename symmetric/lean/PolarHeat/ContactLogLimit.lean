/-
The normal and tangential logarithmic limits at any separated off-cut family.
-/
import PolarHeat.ContactRescale
import PolarHeat.MixedCutRate
import PolarHeat.BisectorDistance

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {σ : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

variable {K U : ℝ → V → ℝ} {B C D : ℝ} {b : ℝ → ℝ}

variable [FiniteDimensional ℝ V] {s : Finset V}

theorem MixedCover.contact_logs (d : MixedCover R L Q K) (h : Location L Q x s)
    (hs : ∀ t, 0 < t → ContDiff ℝ 2 (K t)) (hp : ∀ t, 0 < t → 0 < K t x) :
    (∀ v : V, Tendsto (fun t => 2*t * fderiv ℝ (log ∘ K t) x v)
      (𝓝[>] (0:ℝ)) (𝓝 ((∑ c ∈ s, -⟪x-c,v⟫ * amp R (x-c)) / ∑ c ∈ s, amp R (x-c)))) ∧
    ∀ v : V, (∀ c ∈ s, ⟪x-c,v⟫ = 0) →
      Tendsto (fun t => fderiv ℝ (log ∘ K t) x v)
        (𝓝[>] (0:ℝ)) (𝓝 ((∑ c ∈ s, amp R (x-c) * ampSlope R (x-c) v) / ∑ c ∈ s, amp R (x-c))) := by
  obtain ⟨Y,dist,me,bo,co,ν,pr,di,P,k,wt,a,f,τ,ft,W,C,est,_,_,tr,_,hc,he,ex⟩ := d
  have hd : 0 < ∑ c ∈ s, amp R (x-c) :=
    sum_pos (fun _ _ => exp_pos _) ⟨_,(h.points _).mpr h.cell⟩
  have hv := h.total_value tr ex (fun c hh => Bisector.distant est ex.size x c _ hh)
  constructor
  · intro v
    exact contact_rescale he hc hs hp hd (h.normal tr ex v) hv
  intro v ht
  have ha := h.tangent tr ex ht
  have hb := contact_rescale (b := fun _ => 1) (v := v) he hc hs hp hd
    (by simpa only [one_mul] using! ha) hv
  simpa only [one_mul] using hb
end
end PolarHeat
