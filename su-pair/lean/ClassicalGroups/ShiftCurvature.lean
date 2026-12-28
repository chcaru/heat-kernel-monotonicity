/-
Strict centered curvature, its fourth-derivative bound and the half-shift comparison.
-/
import ClassicalGroups.CircleJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {f g : ℝ → ℝ}

theorem second_le (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : f 0 = g 0) (hd : ∀ᶠ x in 𝓝 (0:ℝ), f x ≤ g x) :
    J 2 f ≤ J 2 g := by
  have hh : IsLocalMin (g-f) 0 := by
    filter_upwards [hd] with x hx
    simp only [Pi.sub_apply,he,sub_self,sub_nonneg,hx]
  have h1 := hh.deriv_eq_zero
  rw [deriv_sub (hg.differentiable (by simp) 0) (hf.differentiable (by simp) 0)] at h1
  apply compare hf hg 2 _ hd
  intro i hi
  interval_cases i <;> simp [J,he,(sub_eq_zero.mp h1).symm]

theorem even_L (ht : 0 < t) (n : ℕ) (s : ℝ) : L n t (-s) = L n t s := by
  cases n with
  | zero => rw [L_empty ht]
  | succ n =>
    obtain ⟨F⟩ := factors (Nat.succ_pos n) ht
    exact F.even _ _ (P_even s)

theorem shifted (ht : 0 < t) (n : ℕ) (s : ℝ) (hs : s = 1/2 ∨ s = -(1/2)) :
    -J 2 (L n t) ≤ iteratedDeriv 2 (L n t) s := by
  cases n with
  | zero => simp [J,L_empty ht]
  | succ n =>
    obtain ⟨F⟩ := factors (Nat.succ_pos n) ht
    have h (x : ℝ) : P (x+s) = 1-P x := by
      rcases hs with rfl|rfl
      · exact P_add _
      · exact P_sub _
    have hg := log_smooth (n+1) ht
    have hx : ContDiff ℝ ∞ (fun x => L (n+1) t (x+s)) := hg.comp (contDiff_id.add contDiff_const)
    have he := second_le (f := fun _ => L (n+1) t 0 + L (n+1) t s)
      (g := fun x => L (n+1) t x + L (n+1) t (x+s))
      contDiff_const (hg.add hx) (by simp)
      (Eventually.of_forall fun x => F.compare x s (h x) (by simpa [P_zero] using h 0))
    rw [J_add hg hx] at he
    simp only [J,iteratedDeriv_const,iteratedDeriv_comp_add_const,zero_add] at *
    norm_num at he
    linarith

theorem central_jets (hn : 0 < n) (ht : 0 < t) :
    J 2 (L n t) < 0 ∧ J 4 (L n t) < -4*π^2*J 2 (L n t) := by
  obtain ⟨F⟩ := factors hn ht
  let a := L n t 0
  let b := F.total
  let c := F.w 0 ^ 2/4
  have h := log_smooth n ht
  have hd : ∀ᶠ x in 𝓝 (0:ℝ), L n t x ≤ model a b c x :=
    Eventually.of_forall fun x => by simpa only [model,← sq] using F.upper x
  have hu : ∀ᶠ x in 𝓝 (0:ℝ), model a b (2*b) x ≤ L n t x := by
    filter_upwards [P_smooth.continuous.continuousAt.eventually
      (gt_mem_nhds (show P 0 < 1/2 by norm_num [P_zero]))] with x hx
    convert F.lower x hx.le using 1;unfold model a b;ring
  have eq (d : ℝ) : L n t 0 = model a b d 0 := by simp [a,model,P_zero]
  have ha := second_le h (model_smooth _ _ _) (eq c) hd
  have hb := second_le (model_smooth _ _ _) h (eq (2*b)).symm hu
  rw [(model_jet _ _ _).1] at ha hb
  have he := le_antisymm ha hb
  have hh : J 4 (L n t) ≤ J 4 (model a b c) := by
    refine compare h (model_smooth _ _ _) 4 ?_ hd
    intro i hi
    interval_cases i
    · simpa [J] using eq c
    · rw [odd_zero 1 (by decide) (even_L ht _),odd_zero 1 (by decide) (model_even _ _ _)]
    · exact le_antisymm (second_le h (model_smooth _ _ _) (eq c) hd)
        (by rw [(model_jet _ _ _).1,he])
    · rw [odd_zero 3 (by decide) (even_L ht _),odd_zero 3 (by decide) (model_even _ _ _)]
  rw [(model_jet _ _ _).2] at hh
  rw [he]
  have hp : 0 < c := by have := (F.in_range 0).1;unfold c;positivity
  exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos F.total_pos) (by positivity),by
    linarith [show 0 < c*π^4 by positivity]⟩
end
end HeatKernel.FirstFoot.Ensemble
