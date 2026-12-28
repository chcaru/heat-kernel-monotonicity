/-
Transport of the index, radical and distance in exponential coordinates.
-/
import ClassicalGroups.ChosenBlocks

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
open Module (finrank)

variable {A B C : Submodule ℝ (Mat n)} {p : Profile n}


theorem Profile.ad_dims (p : Profile n) (U : unitary (Mat n)) (X : Mat n) :
    p.negativeDims X ⊆ p.negativeDims (ad U X) := by
  rintro d ⟨A,rfl,ha⟩
  refine ⟨A.map (ad U),(Submodule.equivMapOfInjective (ad U) (ad_injective U) A).finrank_eq,?_⟩
  rintro Z ⟨V,hv,rfl⟩
  simp only [ad_tangent,ne_eq,ad_eq_zero,p.matrix]
  exact ha V hv

theorem Normal.conj {d : ℕ} (h : Normal p X d) (hy : Y ∈ Orbit X) :
    Normal p Y d := by
  refine ⟨p.orbit_sub h.stationary hy,?_,?_⟩
  all_goals obtain ⟨U,rfl⟩ := hy
  · refine ⟨p.ad_dims U X h.greatest.1,?_⟩
    intro a ha
    have hh := p.ad_dims (star U) _ ha
    rw [back] at hh
    exact h.greatest.2 hh
  intro Z hz
  have he := (p.null_conj (star U) _ _).mpr hz
  rw [back] at he
  have hh := (h.orbit _ he).adjoint U
  rwa [forth] at hh

def sheet (L : Law F S) (s : ℝ) := Orbit (L.r s • axis S)

theorem Law.normal (L : Law (heat b t) S) (h : Turning (heat b t)) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → ∀ X ∈ sheet L s,
      Normal (centralHeat b t s) X (index n S.card s) := by
  filter_upwards [L.point h] with s hs
  exact fun ha _ hx => (hs ha).normal.conj hx


theorem sheet_zero (L : Law F S) (hr : L.r s ≠ 0) : (0:Mat n) ∉ sheet L s := by
  rintro ⟨U,hu⟩
  exact smul_ne_zero hr (axis_ne L.small) ((ad_eq_zero U _).mp hu.symm)

theorem sheet_tangent (L : Law F S) (hx : X ∈ sheet L s) : Tangent X := by
  obtain ⟨U,rfl⟩ := hx
  obtain ⟨i,_,_⟩ := L.small.cut
  exact tangent_conj U ((directions _).smul_mem _ (axis_tangent S (Fin.pos i)))

theorem ray_cost (S : Finset (Fin n)) (hn : 0 < n) (r : ℝ) :
    cost (r • axis S) = r^2 * ((2*π)^2 * q n S.card) := by
  rw [← axis_cost S hn]
  change pairing _ _ = r^2 * pairing _ _
  rw [pairing_smul,pairing_smul]
  ring

def weight (n k : ℕ) := 2*π * √(q n k)

theorem sheet_size (L : Law F S) (hx : X ∈ sheet L s) :
    √(cost X) = |L.r s| * weight n S.card := by
  obtain ⟨i,_,hc⟩ := L.small.cut
  rw [Orbit.cost hx,ray_cost S (Fin.pos i),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),weight]

theorem sheet_power (L : Law F S) :
    ∃ c : ℝ → ℝ, ∃ C > 0, Tendsto c (𝓝 0) (𝓝 C) ∧ ∀ᶠ s in 𝓝 0,
      ∀ X ∈ sheet L s, √(cost X) = |target (balanced S) s| * c s := by
  obtain ⟨_,_,hc⟩ := L.small.cut
  have hw : 0 < weight n S.card := mul_pos (by positivity) (sqrt_pos_of_pos (q_pos hc))
  refine ⟨fun s => L.factor s * weight n S.card,_,
    mul_pos L.lead_pos hw,L.tends.mul_const _,?_⟩
  filter_upwards [L.amplitude] with s hs
  intro X hx
  rw [sheet_size L hx,hs.1,abs_mul,abs_of_pos hs.2,mul_assoc]
end
end HeatKernel.FirstFoot.Branches
