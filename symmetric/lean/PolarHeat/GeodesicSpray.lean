/-
Coordinate metric, energy, momentum and the geodesic equation in velocity variables.
-/
import PolarHeat.SmoothFlow
import Mathlib.Analysis.InnerProductSpace.Dual

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]


abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

structure Positive (g : Form E) : Prop where
  symm : ∀ v w, g v w = g w v
  pos : ∀ v, v ≠ 0 → 0 < g v v

variable {G : Form E}

omit [FiniteDimensional ℝ E] in
lemma Positive.nonneg (h : Positive G) (v : E) : 0 ≤ G v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (h.pos _ hv).le

lemma Positive.invertible (h : Positive G) : G.IsInvertible := by
  have hi : Function.Injective G.toLinearMap := by
    intro x y he
    by_contra hn
    have ht := h.pos _ (sub_ne_zero.mpr hn)
    change G x = G y at he
    rw [map_sub G,he,sub_self] at ht
    exact (lt_irrefl (0:ℝ)) ht
  let e := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let r := LinearEquiv.ofInjectiveOfFinrankEq G.toLinearMap hi e.finrank_eq
  exact ⟨r.toContinuousLinearEquiv,rfl⟩

omit [FiniteDimensional ℝ E] in
lemma Positive.cauchy (h : Positive G) (v w : E) :
    (G v w)^2 ≤ G v v * G w w := by
  by_cases hv : v = 0
  · simp [hv]
  have hd := h.nonneg (G v v • w - G v w • v)
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,
    smul_eq_mul,h.symm w v] at hd
  apply le_of_mul_le_mul_left _ (h.pos v hv)
  linarith

def momentum (g : E → Form E) (z : E × E) := g z.1 z.2

def energy (g : E → Form E) (z : E × E) := momentum g z z.2 / 2

def force (g : E → Form E) (z : E × E) : E →L[ℝ] ℝ :=
  (1/2:ℝ) • ((fderiv ℝ g z.1).flip z.2).flip z.2

def correction (g : E → Form E) (z : E × E) : E →L[ℝ] ℝ :=
  force g z - fderiv ℝ g z.1 z.2 z.2

def acceleration (g : E → Form E) (z : E × E) := (g z.1).inverse (correction g z)

def spray (g : E → Form E) (z : E × E) := (z.2, acceleration g z)

end
end PolarHeat.Geometry
