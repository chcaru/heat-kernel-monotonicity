/-
Injective distance gradients imply uniqueness of interpolation and of opposite endpoints.
-/
import PolarHeat.TriangleDerivative

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Riemann.Join
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {X : Type} [MetricSpace X] {a b p : X} {c : E → X} {z : E}


structure Detect (c : E → X) (l : X → E) (V : Set X) : Prop where
  center : ∀ a ∈ V, c (l a) = a
  diff : ∀ a ∈ V, ∀ b ∈ V, DifferentiableAt ℝ (sq c b) (l a)
  inj : ∀ a ∈ V, Set.InjOn (fun b => fderiv ℝ (sq c b) (l a)) V

variable {l : X → E} {V : Set X} {q : X}

lemma Detect.between (h : Detect c l V) (ha : a ∈ V) (hb : b ∈ V) (hp : p ∈ V)
    (hq : q ∈ V) (he : dist a p + dist p b = dist a b)
    (hf : dist a q + dist q b = dist a b) (hd : dist a p = dist a q) : p = q := by
  by_cases hab : dist a b = 0
  · have he₁ : a = p := dist_eq_zero.mp (by
      linarith [dist_nonneg (x := p) (y := b),dist_nonneg (x := a) (y := p)])
    have he₂ : a = q := dist_eq_zero.mp (by rw [← hd,he₁,dist_self])
    exact he₁.symm.trans he₂
  have h₁ := radial (h.center _ ha) (h.diff a ha b hb) (h.diff a ha p hp) he
  have h₂ := radial (h.center _ ha) (h.diff a ha b hb) (h.diff a ha q hq) hf
  rw [hd] at h₁
  exact h.inj a ha hp hq (smul_right_injective _ hab (h₁.trans h₂.symm))

lemma Detect.beyond (h : Detect c l V) (ha : a ∈ V) (hb : b ∈ V) (hp : p ∈ V)
    (hq : q ∈ V) {d : ℝ} (hab : dist a b = d) (hp' : dist b p = d)
    (hep : dist a p = 2*d) (hq' : dist b q = d) (heq : dist a q = 2*d) : p = q := by
  have hc : dist b a = d := (dist_comm _ _).trans hab
  have h₁ := opposite (h.center _ hb) (h.diff b hb a ha) (h.diff b hb p hp)
    (hp'.trans hc.symm) (by rw [hc,hep])
  have h₂ := opposite (h.center _ hb) (h.diff b hb a ha) (h.diff b hb q hq)
    (hq'.trans hc.symm) (by rw [hc,heq])
  exact h.inj b hb hp hq (h₁.trans h₂.symm)

end
end PolarHeat.Riemann.Join
