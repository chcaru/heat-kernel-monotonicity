/-
Gaussian factors and the analytic extension across zero.
-/
import ClassicalGroups.EvenJet

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


def G (a x : ℝ) := exp (a*x^2)

theorem dG (a x : ℝ) : HasDerivAt (G a) (2*a*x*G a x) x := by
  convert ((((hasDerivAt_id' x).pow 2).const_mul a).exp) using 1
  · rfl
  simp [G];ring

theorem ddG (a : ℝ) : iteratedDeriv 2 (G a) = fun x => (2*a+4*a^2*x^2)*G a x := by
  have he : deriv (G a) = fun x => 2*a*x*G a x := funext fun x => (dG a x).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  funext x
  exact ((((hasDerivAt_id' x).const_mul (2*a)).mul (dG a x)).deriv).trans (by ring)

theorem dddG (a : ℝ) :
    iteratedDeriv 3 (G a) = fun x => (12*a^2*x+8*a^3*x^3)*G a x := by
  rw [iteratedDeriv_succ,ddG]
  funext x
  exact ((((((hasDerivAt_id' x).pow 2).const_mul (4*a^2)).const_add
    (2*a)).mul (dG a x)).deriv).trans (by simp;ring)

theorem G_jet (a : ℝ) : EvenJet (G a) (2*a) (12*a^2) := by
  have h := even_jet (f := G a) (by unfold G;fun_prop) (by simp [G]) (by simp [G])
  convert h using 1
  · rw [J,ddG]
    simp [G]
  rw [J,iteratedDeriv_succ,dddG]
  refine Eq.symm (((((hasDerivAt_id' (0:ℝ)).const_mul (12*a^2)).add
    (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul (8*a^3))).mul (dG a 0)).deriv.trans ?_)
  simp [G]


def even (m : ℕ) (T D : ℝ) := G (bend m T) D * cardinal D^m
def d2 (m : ℕ) (T : ℝ) := 2*bend m T + m*s2
def d4 (m : ℕ) (T : ℝ) := 3*(d2 m T)^2 + m*(s4-3*s2^2)

theorem even_data (m : ℕ) (T : ℝ) : EvenJet (even m T) (d2 m T) (d4 m T) := by
  convert (G_jet (bend m T)).mul (cardinal_jet m) using 1
  all_goals try rfl
  unfold d4 d2
  ring

theorem damp_eq (m : ℕ) (T : ℝ) :
    damp m T = fun x => exp (-speed m T*x+0) * even m T x := by
  ext x
  rw [damp,add_zero,even,G,cardinal,mul_assoc]

theorem damp_zero (m : ℕ) (T : ℝ) : damp m T 0 = 1 := by simp [damp]

theorem damp_analytic (m : ℕ) (T : ℝ) : AnalyticAt ℝ (damp m T) 0 := by
  rw [damp_eq]
  exact AnalyticAt.mul (by fun_prop) (even_data m T).smooth

theorem K_analytic (w : Window (m+1) T) : AnalyticAt ℝ (K m T) 0 := by
  have hh := ((profile_series w).analytic (profile_continuous m w.pos).continuousAt).analyticAt
  have hd := damp_analytic m T
  have hn : damp m T 0 ≠ 0 := by simp [damp_zero]
  refine (hh.div hd hn).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne hn] with x hx
  simp [profile,hx]


theorem damp_terms (m : ℕ) (T : ℝ) :
    J 1 (damp m T) = -speed m T ∧
    J 3 (damp m T) = -(speed m T)^3 - 3*speed m T*d2 m T ∧
    J 4 (damp m T) = (speed m T)^4 + 6*speed m T^2*d2 m T + d4 m T := by
  have h := even_data m T
  obtain ⟨hh,h0,h1,h2,h3,h4⟩ := h
  unfold J at *
  rw [damp_eq]
  refine ⟨?_,?_,?_⟩ <;>
    rw [iteratedDeriv_fun_mul (by fun_prop) hh.contDiffAt] <;>
    simp only [exp_linear] <;>
    norm_num [sum_range_succ,Nat.choose,h0,h1,h2,h3,h4] <;> ring
end
end HeatKernel.FirstFoot.EdgeJets
