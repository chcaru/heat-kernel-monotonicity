/-
Even analytic factors in the edge kernel. Their second and fourth derivatives under multiplication.
-/
import ClassicalGroups.PeakScale

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


def cardinal (x : ℝ) := sinc (π*x)

theorem cardinal_zero : cardinal 0 = 1 := by simp [cardinal]

theorem cardinal_analytic : AnalyticAt ℝ cardinal 0 := by
  have h : AnalyticAt ℝ (fun x => sin (π*x)/π) 0 := by fun_prop
  obtain ⟨p,hp⟩ := h
  have ha : Represents p.coeff (fun x => cardinal x*x^1) := by
    filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds hp.eventually_hasSum,
      self_mem_nhdsWithin] with x hx hne
    have hn : x ≠ 0 := hne
    have he : cardinal x*x^1 = sin (π*x)/π := by
      rw [cardinal,sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hn)]
      field_simp
    rw [he]
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,
      zero_add,mul_comm (x^_)] using hx
  have hc : ContinuousAt cardinal 0 :=
    (continuous_sinc.comp (by fun_prop : Continuous fun x : ℝ => π*x)).continuousAt
  exact ⟨_,(ha.shift hc).analytic hc⟩

def J (k : ℕ) (f : ℝ → ℝ) := iteratedDeriv k f 0

structure EvenJet (f : ℝ → ℝ) (a b : ℝ) : Prop where
  smooth : AnalyticAt ℝ f 0
  zero : f 0 = 1
  first : J 1 f = 0
  second : J 2 f = a
  third : J 3 f = 0
  fourth : J 4 f = b

variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem even_jet (h : AnalyticAt ℝ f 0) (h0 : f 0 = 1) (hs : ∀ x, f (-x) = f x) :
    EvenJet f (J 2 f) (J 4 f) := by
  have he (r : ℕ) := iteratedDeriv_comp_neg r f 0
  simp only [hs,neg_zero,smul_eq_mul] at he
  refine ⟨h,h0,?_,rfl,?_,rfl⟩ <;> rw [J] <;> linarith [he 1,he 3]

theorem EvenJet.mul (hf : EvenJet f a b) (hg : EvenJet g c d) :
    EvenJet (fun x => f x*g x) (a+c) (b+d+6*a*c) := by
  have hh := hf.smooth.mul hg.smooth
  have e1 := hf.first
  have e2 := hf.second
  have e3 := hf.third
  have e4 := hf.fourth
  have h1 := hg.first
  have h2 := hg.second
  have h3 := hg.third
  have h4 := hg.fourth
  unfold J at e1 e2 e3 e4 h1 h2 h3 h4
  refine ⟨hh,by simp [hf.zero,hg.zero],?_,?_,?_,?_⟩ <;>
    rw [J,iteratedDeriv_fun_mul hf.smooth.contDiffAt hg.smooth.contDiffAt] <;>
    norm_num [sum_range_succ,Nat.choose,hf.zero,hg.zero,e1,e2,e3,e4,h1,h2,h3,h4] <;> ring


theorem EvenJet.pow (hf : EvenJet f a b) (m : ℕ) :
    EvenJet (fun x => f x^m) (m*a) (m*b + 3*m*(m-1)*a^2) := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,mul_zero,add_zero]
    exact ⟨analyticAt_const,rfl,by simp [J,iteratedDeriv_succ],by simp [J,iteratedDeriv_succ],by simp [J,iteratedDeriv_succ],by simp [J,iteratedDeriv_succ]⟩
  | succ m ih =>
    simp only [pow_succ,Nat.cast_succ]
    convert ih.mul hf using 1 <;> ring

def s2 := J 2 cardinal
def s4 := J 4 cardinal

theorem cardinal_jet (m : ℕ) :
    EvenJet (fun x => cardinal x^m) (m*s2) (m*s4 + 3*m*(m-1)*s2^2) :=
  (even_jet cardinal_analytic cardinal_zero (by simp [cardinal])).pow m
end
end HeatKernel.FirstFoot.EdgeJets
