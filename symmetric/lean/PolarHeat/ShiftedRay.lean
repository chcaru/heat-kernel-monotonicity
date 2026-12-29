/-
Use the differentiated off-cut expansion only at interior points of a fixed contracted ray, then let the contraction tend to zero.
-/
import PolarHeat.Conjugation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


def drift (G : ℝ → V → ℝ) (v : V) (z : ℝ × V) :=
  D v (G z.1) z.2 / G z.1 z.2 + ⟪v,z.2⟫ / (2*z.1)

def OffRay (R : ι → Factor V) (G : ℝ → V → ℝ) (q : V) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (∀ᶠ z : ℝ × V in 𝓝[>] 0 ×ˢ 𝓝 ((1-ε) • q), 0 < G z.1 z.2) ∧
    ∀ v, Tendsto (drift G v) (𝓝[>] 0 ×ˢ 𝓝 ((1-ε) • q))
      (𝓝 (ampSlope R ((1-ε) • q) v))

def Correction (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) (F : V → ℝ) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto
    (fun z : ℝ × V => (drift G d z - ampSlope R z.2 d)/z.1)
    (𝓝[>] 0 ×ˢ 𝓝 ((1-ε) • q)) (𝓝 (F ((1-ε) • q)))

lemma ray_limit (q : V) :
    Tendsto (fun ε : ℝ => (1-ε) • q) (𝓝[>] 0) (𝓝 q) := by
  simpa using! ((show Continuous (fun ε : ℝ => (1-ε) • q) by fun_prop).continuousWithinAt
    (x := 0) (s := Set.Ioi 0)).tendsto

lemma at_ray {p : V → Prop} (hp : ∀ᶠ y in 𝓝 q,p y) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 ((1-ε) • q),p y :=
  (ray_limit q).eventually hp.eventually_nhds

namespace Patch

def endPoint (P : Patch V X) (ε : ℝ) (z : ℝ × X) := (z.1-ε*z.1, P.q+P.y z.2)

lemma space_limit (P : Patch V X) (ε : ℝ) :
    Tendsto (fun z : ℝ × X => P.q+P.y z.2) (P.center ε) (𝓝 ((1-ε) • P.q)) := by
  rw [sub_smul,one_smul,sub_eq_add_neg]
  exact (P.shrink_y ε).const_add P.q

lemma endpoint_limit (P : Patch V X) (he : ε < 1) :
    Tendsto (P.endPoint ε) (P.center ε) (𝓝[>] 0 ×ˢ 𝓝 ((1-ε) • P.q)) := by
  simpa only [endPoint,Function.comp_def,sub_mul,one_mul] using!
    ((shrink (sub_pos.mpr he)).comp (P.shrink_time ε)).prodMk (P.space_limit ε)

end Patch
end
end PolarHeat.Face
