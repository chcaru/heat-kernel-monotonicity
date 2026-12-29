/-
The second derivative correction cancels in the covariant Hessian and its trace.
-/
import PolarHeat.KoszulChange

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]


variable {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → E} {b : κ → F}

def hess (g : E → Form E) (a : ι → E) (f : E → ℝ) (x : E) : Form E :=
  fderiv ℝ (fderiv ℝ f) x - contracted (fderiv ℝ g x) (gradient a (fderiv ℝ f x))

lemma hess_apply (f : E → ℝ) (v : E) : hess g a f x v v =
    second f x v v - gamma (fderiv ℝ g x) v (gradient a (fderiv ℝ f x)) := rfl

namespace Pull

lemma grad (r : Pull g h ϕ x) (ha : Resolves (g x) a) (hb : Resolves (h (ϕ x)) b)
    (hf : ContDiffAt ℝ 2 f (ϕ x)) :
    fderiv ℝ ϕ x (gradient a (fderiv ℝ (f ∘ ϕ) x)) = gradient b (fderiv ℝ f (ϕ x)) := by
  let u := fderiv ℝ ϕ x (gradient a (fderiv ℝ (f ∘ ϕ) x))
  let v := gradient b (fderiv ℝ f (ϕ x))
  have he : ∀ w, h (ϕ x) u w = h (ϕ x) v w := by
    intro w
    obtain ⟨t,rfl⟩ := r.onto w
    dsimp only [u,v]
    rw [r.metric.self_of_nhds,ha.grad,hb.grad,fderiv_comp x (hf.differentiableAt (by decide))
      (r.smooth.differentiableAt (by decide))]
    rfl
  change u = v
  by_contra hn
  have ht := r.pos.pos _ (sub_ne_zero.mpr hn)
  rw [map_sub (h (ϕ x)),_root_.sub_apply,he,sub_self] at ht
  exact lt_irrefl _ ht

theorem hessian (r : Pull g h ϕ x) (ha : Resolves (g x) a) (hb : Resolves (h (ϕ x)) b)
    (hf : ContDiffAt ℝ 2 f (ϕ x)) (v : E) :
    hess g a (f ∘ ϕ) x v v = hess h b f (ϕ x) (fderiv ℝ ϕ x v) (fderiv ℝ ϕ x v) := by
  rw [hess_apply,hess_apply,twice_chain hf r.smooth,r.transform,r.grad ha hb hf,
    r.pos.symm _ (gradient b _),hb.grad]
  ring

theorem trace (r : Pull g h ϕ x) (ha : Resolves (g x) a) (hb : Resolves (h (ϕ x)) b)
    (hf : ContDiffAt ℝ 2 f (ϕ x)) :
    ∑ i, hess g a (f ∘ ϕ) x (a i) (a i) = ∑ i, hess h b f (ϕ x) (b i) (b i) := by
  have hm := ha.comp _ r.onto r.metric.self_of_nhds
  exact (Finset.sum_congr rfl fun i _ => r.hessian ha hb hf (a i)).trans
    (hm.trace_eq hb r.pos.symm _)

end Pull

end
end PolarHeat.Geometry
