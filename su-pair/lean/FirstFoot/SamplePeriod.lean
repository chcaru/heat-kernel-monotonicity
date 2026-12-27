/-
Real and complex period multipliers derived from the occupation mean.
-/
import FirstFoot.SampleCompare
import FirstFoot.Periodize

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X : ℤ → ℝ} {n : ℕ} {T c : ℝ} {F G : ℂ → ℂ}

theorem real_identity (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (he : ∀ x : ℝ, F x = G x) : F = G := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr hx
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (ht.frequently (Eventually.of_forall he).frequently)

theorem count_shift (n : ℕ) :
    HasSum (fun i : ℤ => if i ∈ Ioc (0:ℤ) (n:ℤ) then (1:ℝ) else 0) (n:ℝ) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (s := Ioc 0 (n:ℤ)) (f := fun i => if i ∈ Ioc (0:ℤ) (n:ℤ) then (1:ℝ) else 0)
    (fun _ hi => if_neg hi)
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ hi => if_pos hi),sum_const,Int.card_Ioc] at h
  simpa using h

theorem mean_period (hx : Tails X) (hr : OrderedLift n T X) (x : ℝ) :
    (hx.law (x+2*T)).mean = (hx.law x).mean + n := by
  have he := (Equiv.subRight (n:ℤ)).hasSum_iff.mpr (mean_sum hx x)
  refine (mean_sum hx _).unique ((he.add (count_shift n)).congr_fun fun i => ?_)
  simp only [tiltTerm,Function.comp_apply,Equiv.subRight_apply,hr.shift_sub,mem_Ioc]
  rw [show X i-(x+2*T) = X i-2*T-x by ring]
  split_ifs <;> first | omega | linarith

theorem real_period (hx : Tails X) (hr : OrderedLift n T X) (c : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, radial hx c (x+2*T) = b * exp (n*x) * radial hx c x := by
  let f (x : ℝ) := log (radial hx c (x+2*T))-n*x-log (radial hx c x)
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    have he := (((log_deriv hx c (x+2*T)).comp_add_const x (2*T)).sub
      ((hasDerivAt_id' x).const_mul (n:ℝ))).sub (log_deriv hx c x)
    rw [mean_period hx hr,mul_one,add_sub_cancel_right,sub_self] at he
    exact he
  refine ⟨exp (f 0),exp_pos _,fun x => ?_⟩
  have hi := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) 0 x
  rw [hi,← exp_add,show f x + n*x =
    log (radial hx c (x+2*T))-log (radial hx c x) by unfold f; ring,
    exp_sub,exp_log (radial_pos _ _ _),exp_log (radial_pos _ _ _),
    div_mul_cancel₀ _ (radial_pos _ _ _).ne']

def Multiplier (F : ℂ → ℂ) (n : ℕ) (T : ℝ) (b : ℂ) :=
  ∀ z : ℂ, F (z+((2*T:ℝ):ℂ)) = b * Complex.exp (n*z) * F z

theorem canon_multiplier (hx : Tails X) (hr : OrderedLift n T X) (c : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Multiplier (canon hx c) n T b := by
  obtain ⟨b,hb,he⟩ := real_period hx hr c
  have hd := canon_entire hx c
  refine ⟨b,hb,?_⟩
  let F (z : ℂ) := canon hx c (z+((2*T:ℝ):ℂ))
  let G (z : ℂ) := b * Complex.exp (n*z)*canon hx c z
  have hf : Differentiable ℂ F := by unfold F; fun_prop
  have hg : Differentiable ℂ G := by unfold G; fun_prop
  suffices h : F = G from fun z => congrFun h z
  refine real_identity hf hg fun x => ?_
  unfold F G
  rw [← Complex.ofReal_add,canon_real,canon_real,he]
  simp

end Sampling

end
end HeatKernel.FirstFoot
