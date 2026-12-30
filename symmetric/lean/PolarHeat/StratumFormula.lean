/-
The differentiated singular-face expansion and the first-coefficient identity in Lemma 11.1.
-/
import PolarHeat.UniqueCoefficient
import PolarHeat.RationalJet

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

/-- Work with either orientation of each positive root. -/
structure Line (R : ι → Factor V) (q d : V) : Prop where
  bounds : ∀ i, |⟪(R i).a,q⟫| ≤ 1
  tangent : Face.Tangent R q d

def walls (R : ι → Factor V) (q : V) :=
  univ.filter fun i => |⟪(R i).a,q⟫| = 1

def order (R : ι → Factor V) (q : V) :=
  Riemann.exponent R + (∑ i ∈ walls R q, (R i).m) / 2

/-- F on the chamber, with absolute values to allow other orientations. -/
def logProduct (R : ι → Factor V) (q z : V) :=
  ∑ i ∈ univ.filter (fun i => ⟪(R i).a,q⟫ ≠ 0),
    (R i).m / 2 * log |⟪(R i).a,z⟫|

def shift (R : ι → Factor V) (q d : V) :=
  ∑ i ∈ walls R q, (R i).m * ⟪(R i).a,q⟫ * linearTerm R q d (R i).a

/-- A uniform C¹ error O(t²) on a short open interval around zero. -/
def Expansion (f : ℝ → ℝ → ℝ) (p b : ℝ → ℝ) : Prop :=
  ContDiffAt ℝ ∞ p 0 ∧ ContDiffAt ℝ ∞ b 0 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ z in atStart (0:ℝ), ContDiffAt ℝ 1 (f z.1) z.2 ∧
      |f z.1 z.2 - p z.2 - z.1 * b z.2| ≤ C * z.1^2 ∧
      |deriv (f z.1) z.2 - deriv p z.2 - z.1 * deriv b z.2| ≤ C * z.1^2

def scaledFace (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) (t s : ℝ) :=
  G t (q + s • d) * reversePulse (order R q) t (q + s • d)

/-- The two conclusions of Lemma 11.1. On the stratum the incident
factors in amp are one. The derivative on the right is taken along
the contracted line before the contraction parameter goes to zero. -/
def Formula (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) : Prop :=
  ∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
    Expansion (fun t s => scaledFace R G q d t s / (c * amp R (q + s • d)))
      (fun _ => 1) b ∧
    Tendsto (fun ε : ℝ => deriv (fun s : ℝ =>
      correction R G ((1-ε) • (q + s • d))) 0 - shift R q d)
      (𝓝[>] (0:ℝ)) (𝓝 (deriv b 0))
end
end PolarHeat.Stratum
