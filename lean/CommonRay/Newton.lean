/-
The principal lift before the first cut, including repeated angles.
Apply a monic Newton basis before taking any derivatives. The result
is triangular and its diagonal has one Gaussian factor per column.
-/
import FirstFoot.WeylConfluent
import FirstFoot.Logarithms

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

variable {u : Vec n}

def linearFactor (x y : ℝ) : ℝ := if wall (x-y) then 1 else x-y

theorem linear_nonzero (x y : ℝ) : linearFactor x y ≠ 0 := by
  unfold linearFactor
  split
  · exact one_ne_zero
  rename_i h
  exact fun he => h (by rw [he]; exact wall_zero)

theorem actual_wall (hu : Lattice.unique u) (i j : Fin n) (h : wall (u i-u j)) :
    u i = u j := by
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h
  rw [mul_comm π] at hk
  exact same_turn hu (same_phase.mpr ⟨k,by linarith [mul_right_cancel₀ pi_pos.ne' hk]⟩)

theorem linear_initial (hu : Lattice.unique u) (j l : Fin n) :
    Initial (fun x : ℝ => (x:ℂ) - u l) (u j) (if wall (u j-u l) then 1 else 0)
      (linearFactor (u j) (u l) : ℂ) := by
  have hc (k : ℕ) : ContDiffAt ℝ k (fun x : ℝ => (x:ℂ) - u l) (u j) :=
    Complex.ofRealCLM.contDiff.contDiffAt.sub contDiffAt_const
  unfold linearFactor
  split
  · rename_i hw
    refine ⟨hc,fun k hk => ?_,?_⟩
    · rw [show k = 0 by omega,iteratedDeriv_zero,actual_wall hu j l hw,sub_self]
    have he := ((hasDerivAt_id' (u j)).ofReal_comp.sub_const (u l:ℂ)).deriv
    simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,Complex.ofReal_one,mul_one]
      using he
  · exact ⟨hc,fun k hk => (Nat.not_lt_zero k hk).elim,by simp⟩

def realPoly (T : ℝ) (u : Vec n) (i : Fin n) (x : ℝ) : ℂ :=
  (∏ l ∈ Ioi i, ((x:ℂ) - u l)) * exp (-T*x^2)

theorem principal_initial (hu : Lattice.unique u) (T : ℝ) (i j : Fin n) :
    Initial (realPoly T u i) (u j) (Weyl.multiplicity u i j)
    (↑((∏ l ∈ Ioi i, linearFactor (u j) (u l)) * exp (-T*(u j)^2)) : ℂ) := by
  have hg : Initial (fun x : ℝ => (exp (-T*x^2):ℂ)) (u j) 0 (exp (-T*(u j)^2)) :=
    ⟨fun k => (Complex.ofRealCLM.contDiff.comp (f := fun x : ℝ => exp (-T*x^2))
      (by fun_prop)).contDiffAt,fun k hk => (Nat.not_lt_zero k hk).elim,by simp⟩
  have hp := Initial.prod (Ioi i) (f := fun l (x : ℝ) => (x:ℂ) - u l)
    (fun l _ => linear_initial hu j l)
  rw [Complex.ofReal_mul,Complex.ofReal_prod]
  exact hp.mul hg

def principalColumn (T : ℝ) (k : ℕ) (x : ℝ) : ℂ := (↑(x^k * exp (-T*x^2)) : ℂ)

theorem principal_expansion (T : ℝ) (u : Vec n) (i : Fin n) :
    realPoly T u i = fun x => ∑ k,
      basis (fun j => (u j:ℂ)) i k * principalColumn T (consecutive n k) x := by
  funext x
  simp only [principalColumn,Complex.ofReal_mul,Complex.ofReal_pow,← mul_assoc,← sum_mul,
    poly_eval,realPoly]

theorem principal_jet (T : ℝ) (r k : ℕ) :
    iteratedDeriv r (principalColumn T k) = fun x => (Lattice.entry T x r k : ℂ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (Lattice.entry_deriv T x r k).ofReal_comp.deriv

def principalMatrix (T : ℝ) (u : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Lattice.entry T (u j) (orders u j) (consecutive n i)

theorem principal_transform (T : ℝ) (u : Vec n) (i j : Fin n) :
    (basis (fun l => (u l:ℂ)) * Complex.ofRealHom.mapMatrix (principalMatrix T u)) i j =
      iteratedDeriv (orders u j) (realPoly T u i) (u j) := by
  have hd (k : Fin n) : ContDiffAt ℝ (orders u j) (principalColumn T (consecutive n k))
      (u j) := (Complex.ofRealCLM.contDiff.comp
        (f := fun x : ℝ => x^(consecutive n k) * exp (-T*x^2)) (by fun_prop)).contDiffAt
  have hc (k : Fin n) (_ : k ∈ univ) : ContDiffAt ℝ (orders u j) (fun x =>
      basis (fun l => (u l:ℂ)) i k * principalColumn T (consecutive n k) x) (u j) :=
    contDiffAt_const.mul (hd k)
  rw [principal_expansion,iteratedDeriv_fun_sum hc,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul _ (hd k),principal_jet]
  rfl

def amplitude (u : Vec n) := ∏ i, ((orders u i).factorial:ℝ) *
  ∏ l ∈ Ioi i, linearFactor (u i) (u l)

theorem amplitude_ne (u : Vec n) : amplitude u ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ (prod_ne_zero_iff.mpr
    fun l _ => linear_nonzero _ _)
  exact_mod_cast Nat.factorial_ne_zero _

theorem principal_det (hu : Lattice.unique u) (T : ℝ) :
    lifted (orders u) T u 0 = amplitude u * exp (-T*Radial.normSq u) := by
  have he : lifted (orders u) T u 0 = (principalMatrix T u).det := by
    simp only [principalMatrix,lifted,Pi.zero_apply,Int.cast_zero,zero_add]
  rw [he,amplitude,Radial.normSq,mul_sum,Real.exp_sum,← prod_mul_distrib]
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det,← one_mul (Matrix.det _),← det_basis (fun i => (u i:ℂ)),
    ← Matrix.det_mul,Matrix.det_of_lowerTriangular _,Complex.ofReal_prod]
  · refine prod_congr rfl fun i _ => ?_
    rw [principal_transform]
    have ht := (principal_initial hu T i i).top
    rw [order_diag] at ht
    rw [ht,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  intro i j hij
  rw [principal_transform]
  exact (principal_initial hu T i j).lower _ (order_off u hij)

end
end HeatKernel.FirstFoot.CommonRay
