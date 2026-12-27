/-
The coordinate Laplace–Beltrami heat equation and the intrinsic
distance. At every positive time there is a smooth minimizing
unit-speed segment from every pole on which the heat kernel rises.
The metric in the divergence formula is the same smooth Riemannian
metric used by mathlib to measure the distance.
-/
import MetricHeat.Dimension
import MetricHeat.Equation
import MetricHeat.Invariant
import MetricHeat.Isometry

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold MatrixHeat Real MeasureTheory
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n} {t : ℝ}

def Axes.Segment (h : Axes B) (γ : ℝ → SU n) (R : ℝ) : Prop :=
  letI := h.atlasData
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) ∞ γ ∧ Isometry (fun s : Set.Icc (0:ℝ) R => γ s.val)

/-- Monotonicity at one pole, tested on smooth isometric segments. -/
def Decreasing (h : Axes B) (a : SU n) (f : SU n → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a → h.Segment γ R →
    AntitoneOn (fun s => f (γ s)) (Set.Icc 0 R)

def Rising (h : Axes B) (K : SU n → SU n → ℝ) : Prop :=
  ∃ (X : Mat n) (hX : PathInGroup X), Tangent X ∧
    0 < cost X ∧ ∃ b ∈ Set.Ioo (0:ℝ) (√(cost X)), ∀ a : SU n,
      let γ := arc a X hX
      let k := fun s => K a (γ s)
      γ 0 = a ∧ h.Segment γ (√(cost X)) ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ √(cost X) → h.space.dist (γ r) (γ s) = s-r) ∧
      (∀ r ∈ Set.Ioo b (√(cost X)), 0 < deriv k r) ∧ StrictMonoOn k (Set.Ioo b (√(cost X)))

theorem rise (hn : 4 ≤ n) (h : Axes B) (ht : 0 < t) :
    Rising h (heat t) := by
  obtain ⟨X,hX,hT,_,hm,hp,b,hb,hr⟩ := MatrixHeat.rise hn ht
  refine ⟨X,hX,hT,hp,b,hb,fun a => ?_⟩
  obtain ⟨h0,_,hk,hd⟩ := hr a
  exact ⟨h0,⟨h.smoothArc a hX,h.isometry a hX hT hm hp⟩,
    fun _ _ => h.distance a hX hT hm hp,hk,hd⟩

theorem Rising.failure {h : Axes B} {K : SU n → SU n → ℝ} (hk : Rising h K)
    (a : SU n) : ¬ Decreasing h a (K a) := by
  obtain ⟨X,hX,_,hp,b,hb,hr⟩ := hk
  obtain ⟨h0,hg,_,_,hi⟩ := hr a
  obtain ⟨r,hbr,hrR⟩ := exists_between hb.2
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  have hpos := hb.1.trans hbr
  intro hh
  exact (hi ⟨hbr,hrR⟩ ⟨hbr.trans hrs,hsR⟩ hrs).not_ge
    (hh _ (sqrt_pos_of_pos hp) _ h0 hg ⟨hpos.le,hrR.le⟩ ⟨(hpos.trans hrs).le,hsR.le⟩ hrs.le)

theorem failure (hn : 4 ≤ n) (h : Axes B) (ht : 0 < t) (a : SU n)
    {K : ℝ → SU n → ℝ} (hk : Kernel (by omega : 0 < n) h a K) :
    ¬ Decreasing h a (K t) := by
  rw [hk.unique ht]
  exact (rise hn h ht).failure a

/-- There exists a unique positive-time classical kernel at each
pole, and no such kernel is geodesically decreasing at any time. -/
theorem main (hn : 4 ≤ n) (h : Axes B) :
    ∃ H : ℝ → SU n → SU n → ℝ,
    (∀ a, Kernel (by omega : 0 < n) h a (fun s => H s a) ∧
      ∀ K, Kernel (by omega : 0 < n) h a K → ∀ s, 0 < s → K s = H s a) ∧
    ∀ s, 0 < s → Rising h (H s) ∧
      ∀ a, (∫ g, H s a g ∂haar (by omega : 0 < n)) = 1 ∧ (∀ g, 0 < H s a g) ∧
        ¬ Decreasing h a (H s a) := by
  have hp : 0 < n := by omega
  exact ⟨heat,fun a => ⟨intrinsic_heat hp h a,fun _ hk _ hs => hk.unique hs⟩,
    fun _ hs => ⟨rise hn h hs,fun a =>
      ⟨heat_mass hp hs a,heat_pos hp hs a,(rise hn h hs).failure a⟩⟩⟩

end
end HeatKernel.FirstFoot.MetricHeat
