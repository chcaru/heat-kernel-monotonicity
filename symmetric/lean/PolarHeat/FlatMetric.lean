/-
From a periodic function to a kernel on pairs of quotient points.
Geodesic monotonicity is equivalent to the test on the closed cell,
including its entire boundary.
-/
import PolarHeat.Quotient
import PolarHeat.SmallTimeFlat

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L : Submodule ℤ V} [DiscreteTopology L] {f : V → ℝ}

def lift (L : Submodule ℤ V) [DiscreteTopology L] (p : Flat L) : V := (short_lift p).choose

def descended (L : Submodule ℤ V) [DiscreteTopology L] (f : V → ℝ) (p q : Flat L) : ℝ := f (lift L (q - p))

lemma descended_eq (hf : Periodic L f) {p q : Flat L} {x : V} (h : proj L x = q - p) :
    descended L f p q = f x := by
  have he : proj L (lift L (q - p)) = q - p := (short_lift (q - p)).choose_spec.1
  have hm := proj_eq.mp (he.trans h.symm)
  simpa [descended] using hf x _ hm

theorem decreases_iff (hf : Periodic L f) :
    Decreases (descended L f) ↔ Radial L f := by
  constructor
  · intro g x hx
    have hm := g _ (segment_lift hx)
    have he (a : ℝ) : descended L f (proj L ((0 : ℝ) • x)) (proj L (a • x)) = f (a • x) :=
      descended_eq hf (by simp)
    simpa only [he] using hm
  · intro h γ hγ a ha b hb hab
    obtain ⟨x, hx, he, u, hu, hu'⟩ := lift_between (hγ.between ha hb hab)
    dsimp only
    rw [descended_eq hf he, descended_eq hf hu']
    simpa using h x hx hu (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) hu.2

theorem strict_iff (hf : Periodic L f) :
    StrictlyDecreases (descended L f) ↔ StrictRadial L f := by
  constructor
  · intro g x hx hn
    have he : 0 < dist (proj L ((0 : ℝ) • x)) (proj L ((1 : ℝ) • x)) := by
      rw [zero_smul, one_smul, map_zero, dist_zero_left, cell_dist.mp hx]
      exact norm_pos_iff.mpr hn
    have hm := g _ (segment_lift hx) he
    have h' (a : ℝ) : descended L f (proj L ((0 : ℝ) • x)) (proj L (a • x)) = f (a • x) :=
      descended_eq hf (by simp)
    simpa only [h'] using hm
  · intro h γ hγ hg a ha b hb hab
    obtain ⟨x, hx, he, u, hu, hu'⟩ := lift_between (hγ.between ha hb hab.le)
    have hne : proj L x ≠ proj L (u • x) := by
      rw [he, hu']
      exact fun e => (dist_pos.mp (hγ.pos hg ha hb hab)) (sub_left_inj.mp e.symm)
    have hx0 : x ≠ 0 := fun e => hne (by simp [e])
    have hu1 : u ≠ 1 := fun e => hne (by simp [e])
    dsimp only
    rw [descended_eq hf he, descended_eq hf hu']
    simpa using h x hx hx0 hu (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) (lt_of_le_of_ne hu.2 hu1)

/-- Unnormalized kernel. Multiplying by any positive function of
time alone leaves both geodesic inequalities unchanged. -/
def flatHeat (L : Submodule ℤ V) [DiscreteTopology L] (t : ℝ) : Flat L → Flat L → ℝ :=
  descended L (flatKernel L t)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma flat_periodic (L : Submodule ℤ V) (t : ℝ) : Periodic L (flatKernel L t) :=
  fun x _ hz => theta_period_sub L _ x hz

theorem weak_flat_iff (L : Submodule ℤ V) [DiscreteTopology L] (t : ℝ) :
    Decreases (flatHeat L t) ↔ Radial L (flatKernel L t) :=
  decreases_iff (flat_periodic L t)

theorem strict_flat_iff (L : Submodule ℤ V) [DiscreteTopology L] (t : ℝ) :
    StrictlyDecreases (flatHeat L t) ↔ StrictRadial L (flatKernel L t) :=
  strict_iff (flat_periodic L t)

theorem flat_small_time (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), Decreases (flatHeat L t)) : FlatList L :=
  flat_necessary_at_zero (h.mono fun t => (weak_flat_iff L t).mp)
end
end PolarHeat
