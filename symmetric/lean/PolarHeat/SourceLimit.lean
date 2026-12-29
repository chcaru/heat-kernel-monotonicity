/-
Pass from radial data concentrating at zero to a point source.
Pointwise convergence at each positive time suffices. No
convergence of the derivatives of the approximants is required.
-/
import PolarHeat.Cooperative
import PolarHeat.Chain

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {P : Set V}

/-- The data can be checked directly from the radial profile.
No sign assumption is made on the derivative of the solution. -/
def RadialData (F : Set (Mirror V)) (u : Field V) : Prop :=
  ∃ h : ℝ → ℝ, AntitoneOn h (Set.Ici 0) ∧
    ∀ x ∈ region F, ∀ᶠ y in 𝓝 x, u (0,y) = h ‖y‖

omit [FiniteDimensional ℝ V] in
lemma RadialData.initial (h : RadialData F u) (hu : ContDiff ℝ ∞ u)
    (hx : x ∈ region F) (hp : 0 ≤ ⟪x,p⟫) : grad u (0,x) p ≤ 0 := by
  obtain ⟨g,hg,he⟩ := h
  refine right_nonpos (grad_line hu 0 x p) ?_
  have hv : Tendsto (fun t : ℝ => x + t • p) (𝓝[>] 0) (𝓝 x) := by
    have hd : Continuous (fun t : ℝ => x + t • p) := by fun_prop
    simpa using (hd.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [hv.eventually (he x hx), self_mem_nhdsWithin] with t ht ht'
  rw [zero_add, zero_smul, add_zero, ht, (he x hx).self_of_nhds]
  apply hg (norm_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, real_inner_smul_right]
  have htp := mul_nonneg (show 0 < t from ht').le hp
  linarith [sq_nonneg ‖t • p‖]

structure Approximation (F : Set (Mirror V)) (R : ι → Factor V) (K : Field V) : Prop where
  exists_sequence : ∃ u : ℕ → Field V,
    (∀ n, Flow F R (u n)) ∧
    (∀ n s, 0 < s → Symmetric F (u n) s) ∧
    (∀ n, RadialData F (u n)) ∧
    ∀ t, 0 < t → ∀ x, Tendsto (fun n => u n (t,x)) atTop (𝓝 (K (t,x)))

variable {K : Field V}

omit [FiniteDimensional ℝ V] in
lemma region_ray (hx : x ∈ region F) (hz : (0 : V) ∈ region F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • x ∈ region F := by
  intro w hw
  have hn := hz _ hw
  rw [Mirror.Holds, inner_zero_right] at hn
  rw [Mirror.Holds, real_inner_smul_right]
  exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right ht.2 hn)).trans
    (mul_le_mul_of_nonneg_left (hx _ hw) ht.1)

theorem Approximation.order (h : Approximation F R K) (A : Admissible F P R)
    (hz : (0 : V) ∈ region F) (hi : region F ⊆ P)
    (ha : ∀ v ∈ P, ∀ w ∈ P, 0 ≤ ⟪v,w⟫) {t : ℝ} (ht : 0 < t) (hx : x ∈ region F) :
    AntitoneOn (fun a : ℝ => K (t,a • x)) (Set.Icc 0 1) := by
  obtain ⟨u,hu,hs,hd,he⟩ := h.exists_sequence
  intro a ha' b hb hab
  refine le_of_tendsto_of_tendsto (he t ht (b • x)) (he t ht (a • x)) (Eventually.of_forall fun n => ?_)
  exact ray_order A (hu n) (hs n)
    (fun y hy p hp => (hd n).initial (hu n).smooth hy (ha y (hi hy) p hp)) ht (hi hx)
    (fun _ => region_ray hx hz) ha' hb hab
end
end PolarHeat.PDE
