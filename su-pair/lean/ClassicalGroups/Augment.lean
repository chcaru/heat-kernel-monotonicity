/-
Weighted gradient components and their pole, axis and wall data.
-/
import ClassicalGroups.Diffusion

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

def dir (i : Bool) : Scalar → Scalar := if i then dx else dy

def slope (i : Bool) : ℝ → ℝ → ℝ := if i then g else k

def model (i : Bool) : Scalar := fun t x y => three t x y * (exp (-(8/3)*t) * slope i x y)

def later (a t : ℝ) := a + max t 0

def augmented (D : Front) (a : ℝ) (i : Bool) : Scalar := fun t x y =>
  three (later a t) x y * dir i heat (later a t) x y + D.phi t x y * start a (model i) t x y

variable {D : Front} {i : Bool}

theorem later_pos (ha : 0 < a) (t : ℝ) : 0 < later a t := by unfold later; positivity

theorem inner_cell (hi : inside x y) (hy : 0 ≤ y) : cell true x y :=
  ⟨hy,by simpa only [abs_of_nonneg hy] using hi.1.le,hi.2.le,by simp⟩

theorem model_growth (i : Bool) (hc : cell true x y) (t : ℝ) : Growth (model i t) x y 4 := by
  have h : Growth (slope i) x y 1 := by cases i; exact growth_k hc; exact growth_g hc
  rw [show (4:ℝ) = 3+1 by norm_num]
  exact (growth_three hc t).mul (h.scale (exp_pos _).le)

theorem phi_pos (ha : 0 < a) (hi : inside x y) (hy : 0 ≤ y)
    (hp : 0 < augmented D a i t x y) : 0 < D.phi t x y := by
  have h : dir i heat (later a t) x y ≤ 0 := by
    obtain ⟨h1,h2⟩ := signs (later_pos ha t) hi hy
    cases i; exact h2; exact h1
  by_contra! h0
  exact hp.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (three_positive _ hi).le h)
    (mul_nonpos_of_nonpos_of_nonneg h0 (model_growth i (inner_cell hi hy) _).1))

theorem model_sub (ha : 0 < a) (ht : 0 < t) (hi : inside x y) (hy : 0 ≤ y)
    (hp : 0 < augmented D a i t x y) :
    Subsolution (correction D.phi (start a (model i)) (D.phi t x y)) t x y := by
  refine D.sub ht (phi_pos ha hi hy hp) ?_ ?_ ?_ (model_growth i (inner_cell hi hy) _)
  · cases i <;> unfold start model slope three high low <;> simp <;>
      first | (unfold k; fun_prop) | (unfold g; fun_prop)
  · cases i <;> unfold start model slope three high low <;> simp <;>
      first | (unfold k; fun_prop) | (unfold g; fun_prop)
  · have hd : DifferentiableAt ℝ (fun u => model i (a+u) x y) t := by
      unfold model three; fun_prop
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    simp [start,max_eq_left hu.le]

theorem aug_cont (D : Front) (ha : 0 < a) (i : Bool) : Continuous (Value (augmented D a i)) := by
  have h : Continuous (Value (start a (dir i heat))) := by
    apply shifted_continuity _ ha
    intro q hq
    cases i
    · exact (grad_reg q hq).2.continuousAt
    · exact (grad_reg q hq).1.continuousAt
  exact Continuous.add (Continuous.mul (f := Value (start a three)) (by
    unfold Value start three high low; fun_prop) h)
    (Continuous.mul (f := Value D.phi) (g := Value (start a (model i)))
      (by unfold Value Front.phi Front.main Front.back radius; fun_prop) (by
        cases i <;> unfold Value start model slope three high low <;> simp <;>
          first | (unfold k; fun_prop) | (unfold g; fun_prop)))

theorem aug_side (D : Front) (i : Bool) (a t : ℝ) (h : 3*y=x ∨ x=π) :
    augmented D a i t x y = 0 := by
  simp only [augmented,model,start,later,three_zero _ h,zero_mul,mul_zero,add_zero]

theorem aug_axis (D : Front) (ha : 0 < a) (t x : ℝ) : augmented D a false t x 0 = 0 := by
  simp [augmented,dir,dy_zero (later_pos ha t),model,slope,k,start]

theorem aug_even (D : Front) (a t x y : ℝ) (ha : 0 < a) :
    augmented D a true t x y = augmented D a true t x (SmallRanks.fold true y) := by
  have hd : dx heat (later a t) x y = dx heat (later a t) x |y| := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]
    rw [abs_of_nonpos hy,dx,dx,show (fun s => heat (later a t) s y) =
      (fun s => heat (later a t) s (-y)) from funext fun _ => even_y (later_pos ha t) _ _]
  have he := three_symm (later a t) x y
  simp only [SmallRanks.fold,if_true] at he ⊢
  have h1 : D.phi t x y = D.phi t x |y| := by simp [Front.phi,Front.main,radius]
  unfold augmented
  rw [he,h1]
  simp only [start,model,← show later a t = a + max t 0 from rfl,he,dir,if_true,hd,slope,g,cos_abs]
end
end HeatKernel.FirstFoot.Triangle
