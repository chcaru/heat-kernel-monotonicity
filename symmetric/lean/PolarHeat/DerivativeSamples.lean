/-
Finite combinations of spatial derivatives with a designated leading sample near zero heat time.
-/
import PolarHeat.TimeQuantifiers
import PolarHeat.Segment

open Real Finset Filter
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Samples

variable (D : ℝ → ℝ → ℝ) {a b : ℝ} {S : Set ℝ}

def Probe (S : Set ℝ) (a : ℝ) (F : ℝ → ℝ) : Prop :=
  (∃ (I : Type) (_ : Fintype I) (w u : I → ℝ),
      (∀ i, u i ∈ Set.Ioo (0:ℝ) 1) ∧ (∀ t, F t = ∑ i, w i * D (u i) t)) ∧
  (∀ t ∈ S, F t = 0) ∧
  Tendsto (fun t => F t / D a t) (𝓝[>] (0:ℝ)) (𝓝 1)

def Separate : Prop :=
  (∀ a ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ t in 𝓝[>] (0:ℝ), D a t < 0) ∧
  ∀ a ∈ Set.Ioo (0:ℝ) 1, ∀ b ∈ Set.Ioo a 1,
    Tendsto (fun t => D b t / D a t) (𝓝[>] (0:ℝ)) (𝓝 0)

variable {D}

lemma Separate.sample (h : Separate D) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Probe D ∅ a (D a) := by
  refine ⟨⟨Unit,inferInstance,fun _ => 1,fun _ => a,fun _ => ha,by simp⟩,by simp,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [h.1 a ha] with t ht
  exact (div_self ht.ne).symm

end Samples

end
end PolarHeat.Riemann
