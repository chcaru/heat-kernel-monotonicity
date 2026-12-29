/-
The absolute sine product is periodic and has a symmetric logarithmic derivative even at its zeros.
-/
import PolarHeat.CuspProduct

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def Natural (R : ι → Factor V) (n : ι → ℕ) := ∀ i, (n i:ℝ) = (R i).m

def jac (R : ι → Factor V) (n : ι → ℕ) (x : V) :=
  ∏ i, |Real.sin ((R i).phase x)| ^ n i

def drift (R : ι → Factor V) (x v : V) :=
  ∑ i, (R i).m * π * cot ((R i).phase x) * ⟪(R i).a,v⟫

variable {n : ι → ℕ}

lemma jac_nonneg (R : ι → Factor V) (n : ι → ℕ) (x : V) : 0 ≤ jac R n x :=
  prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _

lemma jac_pos (n : ι → ℕ) (hx : Free R x) : 0 < jac R n x :=
  prod_pos fun i _ => pow_pos (abs_pos.mpr (hx i)) _

lemma jac_zero (q : CentralForm R L) (hn : Natural R n) (hx : ¬ Free R x) :
    jac R n x = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have ha : 0 < n i := by exact_mod_cast (show (0:ℝ) < n i by rw [hn];exact q.positive i)
  refine prod_eq_zero (mem_univ i) ?_
  change |Real.sin ((R i).phase x)| ^ n i = 0
  rw [show Real.sin ((R i).phase x) = 0 from not_not.mp hi,abs_zero,zero_pow ha.ne']

lemma jac_periodic (q : CentralForm R L) (n : ι → ℕ) : Periodic L (jac R n) := by
  intro x z hz
  unfold jac
  apply prod_congr rfl
  intro i _
  obtain ⟨m,hm⟩ := q.upper i z hz
  rw [Factor.phase,Factor.phase,inner_sub_right,hm,mul_sub,mul_comm π (m:ℝ),sin_sub_int_mul_pi,
    abs_mul,abs_zpow]
  simp

lemma centered_sine (a : Factor V) (x v : V) :
    Centered (fun y => |Real.sin (a.phase y)|) x v
      (|Real.sin (a.phase x)| * (π * cot (a.phase x) * ⟪a.a,v⟫)) := by
  have hd : HasDerivAt (fun t : ℝ => a.phase (x+t • v)) (π * ⟪a.a,v⟫) 0 := by
    simp only [a.phase_add]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (π*⟪a.a,v⟫)).const_add (a.phase x)
  by_cases h : Real.sin (a.phase x) = 0
  · rw [h,abs_zero,zero_mul]
    exact centered_abs_zero (f := fun y => Real.sin (a.phase y)) hd.sin h
  apply centered_abs (f := fun y => Real.sin (a.phase y))
  convert! hd.sin using 1
  rw [zero_smul,add_zero,cot_eq_cos_div_sin]
  field_simp

lemma jac_derivative (h : Natural R n) (x v : V) :
    Centered (jac R n) x v (jac R n x * drift R x v) := by
  refine centered_prod (fun i => ?_) (fun i => ?_) univ
  · unfold Factor.phase; fun_prop
  convert! centered_pow (f := fun x => |Real.sin ((R i).phase x)|)
    (by unfold Factor.phase;fun_prop) (centered_sine _ x v) (n i) using 1
  rw [h i];ring
end
end PolarHeat.Harmonic
