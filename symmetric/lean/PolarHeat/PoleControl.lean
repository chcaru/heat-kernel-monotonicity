/-
Uniform control of the initial gradient by the Gaussian and a bounded log Hessian.
-/
import PolarHeat.PanelDerivatives
import PolarHeat.DirectCriterion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {n : ℕ} {f : Fin (n+1) → V} {G : ℝ → V → ℝ} {t r : ℝ}


def correction (G : ℝ → V → ℝ) (t : ℝ) (x p : V) : ℝ :=
  fderiv ℝ (G t) x p / G t x + ⟪p,x⟫ / (2*t)

/-- Local Lipschitz bound on the gradient after removing the Gaussian.
The constant may depend on a fixed direction. -/
def NearSource (G : ℝ → V → ℝ) (r : ℝ) : Prop :=
  ∀ p, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : V, ‖x‖ ≤ r → ∀ y : V, ‖y‖ ≤ r →
    |correction G t x p - correction G t y p| ≤ B * ‖x-y‖

def AwaySource (G : ℝ → V → ℝ) (r : ℝ) (A : Set V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ A, r ≤ ‖x‖ → ‖fderiv ℝ (G t) x‖ ≤ ε

omit [FiniteDimensional ℝ V] in
lemma NearSource.axis (h : NearSource G r) (hf : Frame f) (hs : space f = ⊤)
    (hd : ∀ t, 0 < t → Differentiable ℝ (G t))
    (hm : ∀ t, 0 < t → ∀ w ∈ panels f, ∀ x, G t (w.flip x) = G t x)
    (hp : ∀ t, 0 < t → ∀ x, 0 < G t x) (i : Fin (n+1)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ region (panels f), ‖x‖ ≤ r → fderiv ℝ (G t) x (f i) ≤ 0 := by
  obtain ⟨B,hB,hL⟩ := h (f i)
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, B * lengthScale f * (2*t) < 1 :=
    (show Continuous (fun t : ℝ => B * lengthScale f * (2*t)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) (gt_mem_nhds (by simp))
  filter_upwards [hL,hz,self_mem_nhdsWithin] with t hL' ht' ht
  have ht0 : 0 < t := ht
  intro x hx hxr
  obtain ⟨y,hy,hb,hc⟩ := hf.truncate hs hx i
  have he : correction G t y (f i) = 0 := by
    rw [correction,panels_neumann (hd _ ht0 _) (hm _ ht0) i hy,hy i le_rfl]
    simp
  have ho := le_trans (le_abs_self _) (hL' x hxr y (hb.trans hxr))
  rw [he,sub_zero] at ho
  have ha := ho.trans (mul_le_mul_of_nonneg_left hc hB)
  rw [← mul_assoc] at ha
  have hq : B * lengthScale f ≤ 1 / (2*t) := (le_div_iff₀ (by positivity)).mpr ht'.le
  have hj := ha.trans (mul_le_mul_of_nonneg_right hq (panels_positive hx i))
  rw [correction,one_div,inv_mul_eq_div] at hj
  have hq' := (div_le_iff₀ (hp _ ht0 x)).mp (by linarith : fderiv ℝ (G t) x (f i) / G t x ≤ 0)
  simpa using hq'


lemma NearSource.initial (h : NearSource G r) (hf : Frame f) (hs : space f = ⊤)
    (hd : ∀ t, 0 < t → Differentiable ℝ (G t))
    (hm : ∀ t, 0 < t → ∀ w ∈ panels f, ∀ x, G t (w.flip x) = G t x)
    (hp : ∀ t, 0 < t → ∀ x, 0 < G t x)
    (ha : AwaySource G r (region (panels f))) :
    InitialBound (panels f) (orthant f) G := by
  intro ε hε
  filter_upwards [eventually_all.mpr (h.axis hf hs hd hm hp),ha ε hε] with t ht hb
  intro x hx q hq
  rcases le_total ‖x‖ r with hl | hl
  · exact (hf.dual_nonpos hq.1 (fun i => ht i x hx hl)).trans hε.le
  have hn : ‖q‖ ≤ 1 := by simpa using hq.2
  exact (le_abs_self _).trans (((fderiv ℝ (G t) x).le_opNorm q).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (hb x hx hl)))
end
end PolarHeat.PDE
