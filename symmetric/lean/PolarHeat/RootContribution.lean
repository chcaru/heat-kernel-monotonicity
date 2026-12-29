/-
The root contribution to the radial Laplacian on a periodic invariant packet.
-/
import PolarHeat.OpenFlats

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

namespace Packet
variable (A : Packet V)


def Symmetric (A : Packet V) (R : ι → Factor V) :=
  ∀ i, A.Symmetry (Harmonic.reflect (R i).a)

omit [InnerProductSpace ℝ V] in
lemma augment (f g : V → ℝ) : A.weight (fun v => f v + g v) = A.weight f + A.weight g := by
  simp [weight,mul_add,sum_add_distrib]

omit [InnerProductSpace ℝ V] in
lemma scale (c : ℝ) (f : V → ℝ) : A.weight (fun v => c * f v) = c * A.weight f := by
  simp only [weight,mul_sum]
  exact sum_congr rfl fun v _ => mul_left_comm _ _ _

omit [InnerProductSpace ℝ V] in
lemma distribute (f : ι → V → ℝ) :
    A.weight (fun v => ∑ i, f i v) = ∑ i, A.weight (f i) := by
  simp only [weight,mul_sum]; rw [sum_comm]

omit [Fintype ι] in
lemma combine (q : CentralForm R L) (hp : Periodic L A.poly) (hs : A.Symmetric R)
    (i : ι) (hx : ¬(R i).Singular x) :
    A.weight (raw (R i).a x) = A.weight (fun v => string (R i).a v (atPoint x)) := by
  let T := Harmonic.reflect (R i).a
  let f := raw (R i).a x
  let g := fun v => string (R i).a v (atPoint x)
  have he : A.weight (fun v => f v + f (T v)) = A.weight (fun v => g v + g (T v)) :=
    A.weight_congr fun v hv => pair_formula (q.nonzero i) hx
      (A.integrality hp hv _ (coroot_le.mp q.lower i))
  rw [A.augment,A.augment,A.invariant (hs i) f,A.invariant (hs i) g] at he
  exact (show A.weight f = A.weight g by linarith)

omit [Fintype ι] in
lemma root (q : CentralForm R L) (hp : Periodic L A.poly) (hs : A.Symmetric R)
    (i : ι) (hx : ¬(R i).Singular x) :
    (R i).m * π * cot ((R i).phase x) * fderiv ℝ A.poly x (R i).a =
      -(2*π)^2 * ((R i).m / 2 * A.weight (fun v => string (R i).a v (atPoint x))) := by
  rw [← A.combine q hp hs i hx,A.derivative,← A.scale,← A.scale,← A.scale]
  exact A.weight_congr fun _ _ => by unfold raw Factor.phase;ring

end Packet
end
end PolarHeat.Harmonic
