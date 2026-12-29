/-
Minimizing radial segments and the differential test at all lifts.
-/
import PolarHeat.Balance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Radial (L : Submodule ℤ V) (f : V → ℝ) : Prop :=
  ∀ x, InCell L x → AntitoneOn (fun a : ℝ => f (a • x)) (Set.Icc 0 1)

def StrictRadial (L : Submodule ℤ V) (f : V → ℝ) : Prop :=
  ∀ x, InCell L x → x ≠ 0 → StrictAntiOn (fun a : ℝ => f (a • x)) (Set.Icc 0 1)

def Periodic (L : Submodule ℤ V) (f : V → ℝ) : Prop := ∀ x z, z ∈ L → f (x - z) = f x

variable {L : Submodule ℤ V} {q z : V} {f : V → ℝ}

lemma StrictRadial.weak (h : StrictRadial L f) : Radial L f := by
  intro x hx
  by_cases he : x = 0
  · intro a _ b _ _
    simp [he]
  exact (h x hx he).antitoneOn

lemma Radial.mul {c : ℝ} (hc : 0 ≤ c) (h : Radial L f) :
    Radial L (fun x => c * f x) :=
  fun x hx _ ha _ hb hle => mul_le_mul_of_nonneg_left (h x hx ha hb hle) hc

lemma Radial.normal (h : Radial L f) (hp : Periodic L f)
    {F : StrongDual ℝ V} (hd : HasFDerivAt f F q) (hz : Nearest L q z) :
    F (q - z) ≤ 0 := by
  have hm : AntitoneOn (fun t : ℝ => f (t • (q - z) + z)) (Set.Icc (0 : ℝ) 1) := by
    have e (x : V) : f (x + z) = f x := by simpa using (hp (x + z) z hz.1).symm
    simp only [e]
    exact h _ hz.translate
  have he : HasDerivAt (fun t : ℝ => t • (q - z) + z) (q - z) 1 := by
    simpa using (((hasDerivAt_id' (1 : ℝ)).smul_const (q - z)).add_const z)
  have hi := hd.comp_hasDerivAt_of_eq (1 : ℝ) he (by simp)
  rw [← hi.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 1 (by simp))]
  exact hm.derivWithin_nonpos

lemma Nearest.local [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (q : V) :
    ∀ᶠ y in 𝓝 q, ∀ z, Nearest L y z → Nearest L q z := by
  let A := Metric.closedBall (0 : V) (2 * (‖q‖ + 1)) ∩ (L : Set V)
  have hf : A.Finite := finite_period_ball L 0 _
  have ht : ∀ᶠ y in 𝓝 q, ∀ z ∈ A, Nearest L y z → Nearest L q z := by
    rw [eventually_all_finite hf]
    intro z hz
    by_cases he : Nearest L q z
    · exact Eventually.of_forall fun _ _ => he
    have he' : ¬ ∀ w ∈ L, ‖q - z‖ ≤ ‖q - w‖ := fun e => he ⟨hz.2, e⟩
    push Not at he'
    obtain ⟨w, hw, hlt⟩ := he'
    have e : ∀ᶠ y in 𝓝 q, ‖y - w‖ < ‖y - z‖ :=
      (isOpen_lt (continuous_id.sub continuous_const).norm
        (continuous_id.sub continuous_const).norm).mem_nhds hlt
    exact e.mono fun _ hy hn => (hy.not_ge (hn.2 w hw)).elim
  filter_upwards [ht, continuous_norm.continuousAt (x := q) (gt_mem_nhds
    (show ‖q‖ < ‖q‖ + 1 by linarith))] with y hy e z hz
  refine hy z ⟨?_, hz.1⟩ hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle := hz.2 0 L.zero_mem
  rw [sub_zero] at hle
  change ‖y‖ < ‖q‖ + 1 at e
  linarith [norm_le_norm_add_norm_sub y z]


/-- Move parallel to all bisectors. No original contact is lost and
no new contact is acquired on a sufficiently short open interval. -/
lemma tangent_stability [FiniteDimensional ℝ V] [DiscreteTopology L] {u : V}
    (h : ∀ z, Nearest L q z → ⟪u, q - z⟫ = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, Nearest L (q + t • u) z ↔ Nearest L q z := by
  have ht : Tendsto (fun t : ℝ => q + t • u) (𝓝 0) (𝓝 q) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => q + t • u)).tendsto 0
  filter_upwards [ht.eventually (Nearest.local L q)] with t he z
  refine ⟨he z, fun hz => ?_⟩
  obtain ⟨w, hw⟩ := exists_nearest L (q + t • u)
  have hq := he w hw
  have e : ‖q + t • u - z‖ = ‖q + t • u - w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), add_comm q, add_sub_assoc,
      add_sub_assoc, norm_add_sq_real, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_left, h z hz, h w hq, hz.eq_dist hq]
  exact ⟨hz.1, fun y hy => e.trans_le (hw.2 y hy)⟩
end
end PolarHeat
