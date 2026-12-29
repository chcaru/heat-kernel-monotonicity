/-
The wall argument at an arbitrary positive time. Mirror symmetry
is imposed on the scalar solution, not on its gradient.
-/
import PolarHeat.Dissipation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {P : Set V} {s : ℝ}

def Symmetric (F : Set (Mirror V)) (u : Field V) (s : ℝ) : Prop :=
  ∀ w ∈ F, ∀ x, u (s,w.flip x) = u (s,x)

omit [FiniteDimensional ℝ V] in
lemma grad_line (hu : ContDiff ℝ ∞ u) (s : ℝ) (x p : V) :
    HasDerivAt (fun t : ℝ => u (s,x + t • p)) (grad u (s,x) p) 0 := by
  have he := at_zero hu (s,x) (spatial p)
  simpa only [spatial, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, grad_apply] using he

omit [FiniteDimensional ℝ V] in
lemma Symmetric.grad_flip (h : Symmetric F u s) (hu : ContDiff ℝ ∞ u)
    {w : Mirror V} (hw : w ∈ F) (x p : V) :
    grad u (s,w.flip x) (w.linear p) = grad u (s,x) p := by
  have he := grad_line hu s (w.flip x) (w.linear p)
  have eq (t : ℝ) : u (s,w.flip x + t • w.linear p) = u (s,x + t • p) := by
    rw [← h _ hw (x + t • p), Mirror.flip, Mirror.flip, map_add, map_smul]
    congr 2
    abel
  simp only [eq] at he
  exact he.unique (grad_line hu s x p)

omit [FiniteDimensional ℝ V] in
lemma Symmetric.tangent (h : Symmetric F u s) (hu : ContDiff ℝ ∞ u)
    (hP : Cone P) (hp : Peak P (grad u (s,x)) p)
    (hproj : ∀ w ∈ F, ∀ q ∈ P, w.tangent q ∈ P) : Tangent F x p := by
  intro w hw hface
  have he := h.grad_flip hu hw x p
  rw [w.fixes _ hface] at he
  have he' : grad u (s,x) (w.tangent p) = grad u (s,x) p := by
    rw [w.tangent_mid, map_smul, smul_eq_mul, map_add, he]
    ring
  have hb := hp.bound hP (hproj _ hw p hp.inside.1)
  rw [he'] at hb
  by_contra hn
  have hl := w.tangent_drop p hn
  rw [hp.unit hP] at hl
  exact (mul_lt_of_lt_one_left hp.pos hl).not_ge hb

omit [FiniteDimensional ℝ V] in
lemma grad_cont (hu : ContDiff ℝ ∞ u) :
    Continuous (fun v : (ℝ × V) × V => grad u v.1 v.2) := by
  change Continuous (fun v : (ℝ × V) × V => fderiv ℝ u v.1 (0, v.2))
  exact ((hu.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    (continuous_const.prodMk continuous_snd)

lemma Symmetric.max (h : Symmetric F u s) (hu : ContDiff ℝ ∞ u)
    (hf : F.Finite) (hc : InteriorPoint F c) (hx : x ∈ region F) (ht : Tangent F x p)
    (hm : ∀ y ∈ region F, grad u (s,y) p ≤ grad u (s,x) p) :
    ∀ v, IsLocalMax (fun t : ℝ => D (spatial p) u ((s,x) + t • spatial v)) 0 := by
  have he : IsLocalMax (fun y => grad u (s,y) p) x := by
    apply fold_max ((grad_cont hu).comp (show Continuous (fun y => ((s,y),p)) by fun_prop)) hc hf hx _ hm
    intro w hw hw' z
    have hd := h.grad_flip hu hw z p
    rwa [Mirror.linear_eq, ht _ hw hw', mul_zero, zero_div, zero_smul, sub_zero] at hd
  intro v
  have hl : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have ha := hl.continuousAt (x := 0)
  simp only [ContinuousAt, zero_smul, add_zero] at ha
  have hh : ∀ᶠ y in 𝓝 x, grad u (s,y) p ≤ grad u (s,x) p := he
  filter_upwards [ha.eventually hh] with t ht'
  simpa only [spatial, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_smul, grad_apply] using ht'
end
end PolarHeat.PDE
