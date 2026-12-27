/-
The same sharp width criterion holds with the quantifiers
strengthened to simultaneous increase for all changes of density
that favor later times.
-/
import JointRays.AllPowers

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {u v : ℕ → ℝ} {ι : Type} {m : ι → Measure ℝ}

theorem tilt_self (ν : Measure ℝ) : Tilt ν ν :=
  ⟨fun _ => 1,measurable_const,fun _ => ENNReal.one_lt_top,
    fun _ _ _ _ _ => le_rfl,by simp⟩

def Families (d : ℕ) (u v : ℕ → ℝ) :=
  ∀ ν : Measure ℝ, Admissible (d+2) ν →
    ∀ (ι : Type) (m : ι → Measure ℝ) (ρ : ι → ℝ → ℝ),
      (∀ i, Centering (d+2) (m i) (ρ i)) → (∀ i, Tilt ν (m i)) →
      ∃ b : ℝ, 0 < b ∧ Works d (fun i => renormalized (m i) (ρ i))
        (fun i => mass (d+2) b (m i)) u v

theorem families_test (hf : Families d u v) : FootCurvature.Test d u v := by
  apply FootCurvature.AllMixtures.test
  intro ν ρ hi
  obtain ⟨b,hb,c,hc,hh⟩ := hf ν hi.1 Unit (fun _ => ν) (fun _ => ρ) (fun _ => hi)
    (fun _ => tilt_self ν)
  refine ⟨c*mass (d+2) b ν,mul_pos hc (mass_pos hi.1 hb),?_⟩
  filter_upwards [hh] with k hk
  refine ⟨hk.1,hk.2.1,fun i => ⟨fun r hr => ?_,(hk.2.2 i).2⟩⟩
  rw [mul_one,mul_right_comm c]
  exact (hk.2.2 i).1 r hr

theorem sharp_families (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) :
    Families d u v ↔ Tendsto (fun k => v k/u k) atTop (𝓝 0) := by
  refine ⟨fun hf => (FootCurvature.sharp hd hu hv hl).1.mp (families_test hf),?_⟩
  intro hs ν hν ι m ρ hi hm
  obtain ⟨b,hb,he⟩ := all_shifts hd hν hi hm
  exact ⟨b,hb,he.works (fun i => mass_pos (hi i).1 hb) hu (fun k => (hv k).1) hl hs⟩

theorem order_schedule (hd : 2 ≤ d) (α : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Works d (fun i : Set.Ici α => orderKernel i.val)
      (fun i => mass (d+2) b (powerLaw i.val)) CommonRay.spacing (fun k => CommonRay.spacing k^2) := by
  obtain ⟨b,hb,he⟩ := order_strip hd α
  exact ⟨b,hb,he.rational (fun i => mass_pos (all_orders (by omega) _) hb)⟩

theorem power_schedule (hd : 2 ≤ d) :
    Works d (fun i : Set.Ioi (0:ℝ) => potential i.val)
      (fun i => multiplier (d+2) i.val) CommonRay.spacing (fun k => CommonRay.spacing k^2) :=
  (normalized_strip hd).rational (fun i => multiplier_pos (by omega) i.property)

end
end HeatKernel.FirstFoot.JointRays
