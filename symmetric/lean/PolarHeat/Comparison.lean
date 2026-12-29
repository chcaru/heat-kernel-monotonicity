/-
Order preservation up to all faces for the polar scalar heat
equation. Use a closed convex cone of directions and the negative
log-density Hessian on the open chamber only.
-/
import PolarHeat.FirstRise
import PolarHeat.NoPlateau

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {P : Set V}

structure Admissible (F : Set (Mirror V)) (P : Set V) (R : ι → Factor V) : Prop where
  finite : F.Finite
  compact : IsCompact (region F)
  interior : ∃ c, InteriorPoint F c
  cone : Cone P
  project : ∀ w ∈ F, ∀ q ∈ P, w.tangent q ∈ P
  compatible : ∀ x, InteriorPoint F x → Compatible P R x

theorem propagation {ε : ℝ} (hε : 0 ≤ ε) (A : Admissible F P R) (h : Flow F R u)
    (hs : ∀ s, 0 < s → Symmetric F u s)
    (h0 : ∀ y ∈ region F, ∀ q ∈ unitPart P, grad u (0,y) q ≤ ε)
    {t : ℝ} (ht : 0 < t) (hx : x ∈ region F) (hp : p ∈ unitPart P) :
    grad u (t,x) p ≤ ε := by
  by_contra! he
  obtain ⟨s,hs',y,hy,q,hq,hm,hr⟩ :=
    rise_above hε h.smooth A.cone A.compact h0 ht hx hp he
  obtain ⟨c,hc⟩ := A.interior
  have hw := (hs s hs').tangent h.smooth A.cone hq A.project
  have hl := (hs s hs').max h.smooth A.finite hc hy hw hm
  have hi := h.dissipative hq A.cone hw A.finite hc hy A.compatible
  rw [h.tangential A.finite hc hs' hy hw] at hr
  exact hr.not_ge (sub_nonpos.mpr ((generator_at_max R (smoothD h.smooth _) hl).trans hi))



/-- The initial sign propagates for every positive time. -/
theorem comparison (A : Admissible F P R) (h : Flow F R u)
    (hs : ∀ s, 0 < s → Symmetric F u s)
    (h0 : ∀ y ∈ region F, ∀ q ∈ P, grad u (0,y) q ≤ 0)
    {t : ℝ} (ht : 0 < t) (hx : x ∈ region F) (hp : p ∈ P) :
    grad u (t,x) p ≤ 0 := by
  have he := propagation (ε := 0) le_rfl A h hs (fun _ hy _ hq => h0 _ hy _ hq.1)
    ht hx (A.cone.rescale hp)
  by_cases hn : p = 0
  · simp [hn]
  rw [map_smul,smul_eq_mul] at he
  exact nonpos_of_mul_nonpos_right he (inv_pos.mpr (norm_pos_iff.mpr hn))

lemma ray_order (A : Admissible F P R) (h : Flow F R u)
    (hs : ∀ s, 0 < s → Symmetric F u s)
    (h0 : ∀ y ∈ region F, ∀ q ∈ P, grad u (0,y) q ≤ 0)
    {t : ℝ} (ht : 0 < t) (hx : x ∈ P)
    (hr : ∀ a ∈ Set.Icc (0 : ℝ) 1, a • x ∈ region F) :
    AntitoneOn (fun a : ℝ => u (t,a • x)) (Set.Icc 0 1) := by
  have hd (a : ℝ) : HasDerivAt (fun b : ℝ => u (t,b • x)) (grad u (t,a • x) x) a := by
    have he := (grad_line h.smooth t (a • x) x).comp_of_eq a
      ((hasDerivAt_id' a).sub_const a) (sub_self a).symm
    simpa [Function.comp_def, ← add_smul] using he
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (fun a _ => (hd a).continuousAt.continuousWithinAt)
    (fun a _ => (hd a).hasDerivWithinAt)
    (fun a ha => comparison A h hs h0 ht (hr _ (interior_subset ha)) hx)
end
end PolarHeat.PDE
