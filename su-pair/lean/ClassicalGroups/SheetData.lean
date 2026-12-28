/-
The single-orbit result including the index and an analytic chart straightening the critical locus.
-/
import ClassicalGroups.GrassModel

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}

open MetricHeat

variable {g a : SU n}

variable {τ : ℝ}


/-- The Hessian is computed on traceless skew-Hermitian matrices in the
coordinates X ↦ z₁ exp X. Its radical is required to agree both with the
orbit velocities and with the local linear model of the critical locus. -/
def IndexAt (b : Fin n) (t : ℝ) (g : SU n) (d : ℕ) : Prop :=
  NormalCoords b (pull b g.val) ∧ push b (pull b g.val) = g.val ∧
    ∃ p : Profile n, p.val = space (Fin.pos b) t (scalar b 1) ∧
      Normal p (pull b g.val) d ∧ Adapted p (pull b g.val) p.locus

structure ClassData (b : Fin n) (τ t : ℝ) (k : ℕ) (C : Set (SU n)) : Prop where
  excludes : scalar b 1 ∉ C
  orbit : ∃ g : SU n, C = {a | IsConj g a}
  smooth : Identified k C
  index : ∀ g ∈ C, Critical t g ∧
    IndexAt b t g (if t < τ then k^2 else (n-k)^2-1)

def allowed (n k : ℕ) (τ t : ℝ) :=
  0 < k ∧ ((t < τ ∧ 2*k ≤ n) ∨ (τ < t ∧ 2*k < n))

theorem allowed_iff (ht : 0 < t) (h : 0 < τ) (hs : Small S) :
    allowed n S.card τ t ↔ active (balanced S) (shiftTime τ t) := by
  rw [active_shift h ht,allowed,and_iff_right hs.1,and_iff_left hs.2]
  have he : 2*S.card ≠ n ↔ 2*S.card < n := by have := hs.2;omega
  rw [he,and_comm]

theorem class_data (h : Turning (heat b τ)) (ht : 0 < τ)
    (L : ListOf (heat b τ)) (hs : Small S) :
    ∀ᶠ t in 𝓝 τ, allowed n S.card τ t →
      ClassData b τ t S.card (members b (L S hs) (shiftTime τ t)) := by
  filter_upwards [lt_mem_nhds ht,(shift_limit ht).eventually (orbit_bott h L hs),
    (shift_limit ht).eventually (sheet_coords b (L S hs)),
    (shift_limit ht).eventually (L S hs).critical] with t hp hb hc he
  intro ha
  have hm := (allowed_iff hp ht hs).mp ha
  have hr := (he hm).1.1
  refine ⟨exclude _ hr hc,single_class _ _ _,identified _ hr hc,?_⟩
  rintro g ⟨X,hx,he'⟩
  obtain ⟨hn,hi⟩ := hb hm X hx
  have ht' := hn.stationary.1
  have hX : pull b g.val = X := by rw [← he',(hc _ hx).left.self_of_nhds]
  constructor
  · have hg := (critical_patch τ _ (hc _ hx) ht').mpr hn.stationary
    rwa [time_shift _ hp,show patch b X ht' = g from Subtype.ext ((patch_val _ _).trans he')] at hg
  rw [IndexAt,hX]
  simp only [index,(side_shift ht hp).1] at hn
  refine ⟨hc _ hx,he',centralHeat b τ (shiftTime τ t),?_,hn,hi⟩
  change space _ (time τ (shiftTime τ t)) _ = _
  rw [time_shift _ hp]


theorem class_distance (b : Fin n) (L : Law F S) (h : 0 < τ) :
    ∃ f : ℝ → ℝ, ∃ C > 0, Tendsto f (𝓝 τ) (𝓝 C) ∧
    ∀ᶠ t in 𝓝 τ, ∀ g ∈ members b L (shiftTime τ t),
      MatrixHeat.distance (scalar b 1) g =
        (if 2*S.card = n then √(τ-t) else |t-τ|) * f t := by
  obtain ⟨f,C,hC,hf,hh⟩ := power b L h
  refine ⟨f,C,hC,hf,?_⟩
  filter_upwards [hh] with t ht
  rintro g ⟨X,hx,he⟩
  rw [← ht _ hx]
  exact congrArg _ (Subtype.ext (he.symm.trans (patch_val _ _).symm))
end
end HeatKernel.FirstFoot.Branches
