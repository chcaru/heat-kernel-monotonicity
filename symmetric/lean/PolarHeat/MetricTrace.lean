/-
Frame-independent traces, gradients and the metric contraction in the Hessian.
-/
import PolarHeat.GeodesicSpray

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → E} {b : κ → E}
    {G : Form E} {H : Form F}

/-- Resolution of the identity in metric coordinates. -/
def Resolves (G : Form E) (a : ι → E) : Prop := ∀ v, ∑ i, G (a i) v • a i = v

theorem Resolves.trace_eq (ha : Resolves G a) (hb : Resolves G b)
    (hs : ∀ v w, G v w = G w v) (B : Form E) :
    ∑ i, B (a i) (a i) = ∑ j, B (b j) (b j) := by
  calc
    _ = ∑ i, ∑ j, (G (b j) (a i)) * B (a i) (b j) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg (B (a i)) (hb (a i))).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.flip_apply,
        hs (b j)] using congrArg (B.flip (b j)) (ha (b j))

theorem Resolves.comp (ha : Resolves G a) (A : E →L[ℝ] F)
    (hs : Function.Surjective A) (he : ∀ v w, H (A v) (A w) = G v w) :
    Resolves H (A ∘ a) := by
  intro v
  obtain ⟨w,rfl⟩ := hs v
  simpa only [Function.comp_apply,he,map_sum,map_smul] using congrArg A (ha w)

def gradient (a : ι → E) (L : E →L[ℝ] ℝ) := ∑ i, L (a i) • a i

theorem Resolves.grad (ha : Resolves G a) (L : E →L[ℝ] ℝ) (v : E) :
    G (gradient a L) v = L v := by
  change G.flip v (gradient a L) = _
  simpa only [gradient,map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.flip_apply,
    mul_comm] using congrArg L (ha v)

def gamma (D : E →L[ℝ] Form E) (v : E) : E →L[ℝ] ℝ :=
  D v v - (1/2:ℝ) • ((D.flip v).flip v)

lemma gamma_apply (D : E →L[ℝ] Form E) (v w : E) :
    gamma D v w = D v v w - D w v v / 2 := by
  simp only [gamma,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  ring

def contracted (D : E →L[ℝ] Form E) (p : E) : Form E :=
  let ev := ContinuousLinearMap.apply ℝ ℝ p
  (ContinuousLinearMap.compL ℝ _ _ _ ev).comp D - (1/2:ℝ) • (D p)

lemma contracted_diag (D : E →L[ℝ] Form E) (p v : E) :
    contracted D p v v = gamma D v p := rfl

lemma connection_sum (D : E →L[ℝ] Form E) (L : E →L[ℝ] ℝ) (a : ι → E) (v : E) :
    ∑ j, gamma D v (a j) * L (a j) = gamma D v (gradient a L) := by
  simp only [gradient,map_sum,map_smul,smul_eq_mul,mul_comm]

end
end PolarHeat.Geometry
