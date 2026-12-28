/-
Recovering the coefficients at fixed winding after the change of columns.
-/
import ClassicalGroups.JetMatrix

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open Laurent Contour

def partition (n : ℕ) (T : ℝ) (j : ℤ) :=
  ∑' v : Fiber n j, exp (-T*cost v.val) * (jets v.val T).det

theorem partition_sum (n : ℕ) (ht : 0 < T) (j : ℤ) :
    HasSum (fun v : Fiber n j => exp (-T*cost v.val) * (jets v.val T).det)
      (partition n T j) := by
  have hh := (lift_series n ht 0).summable.subtype (fun v => ∑ i, v i = j)
  apply Summable.hasSum
  simpa [Function.comp_def] using hh

def factorials (n : ℕ) := ∏ i ∈ range n, (i.factorial:ℝ)

theorem factorials_pos (n : ℕ) : 0 < factorials n := by
  unfold factorials;apply prod_pos;intros;positivity

theorem partition_eq (n : ℕ) (ht : 0 < T) :
    partition n T = fun j => Weyl.levels T (0:Vec n) j * (factorials n)⁻¹ := by
  have hp : ∀ x, HasSum (stretch x (partition n T))
      (Weyl.momentDet T (0:Vec n) x * (factorials n)⁻¹) := by
    intro x
    refine ((lift_series n ht x).tsum_fiberwise (fun v => ∑ i, v i)).congr_fun fun k => ?_
    rw [stretch,partition,← tsum_mul_left]
    exact tsum_congr fun v => by rw [v.property]
  have hb : ∀ x, HasSum (stretch x (fun j => Weyl.levels T (0:Vec n) j * (factorials n)⁻¹))
      (Weyl.momentDet T (0:Vec n) x * (factorials n)⁻¹) := by
    intro x
    refine ((Weyl.level_expansion (u := (0:Vec n)) ht (by simp) x).mul_right
      (factorials n)⁻¹).congr_fun fun j => ?_
    simp only [stretch,mul_assoc]
  refine determine (c := 0) (fun x => (hp x).summable) (fun x => (hb x).summable) fun x => ?_
  simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum,
    (hp x).tsum_eq,(hb x).tsum_eq]


def atom {j : ℤ} (v : Fiber n j) (z : ℂ) :=
  Complex.exp (-z*(↑(cost v.val)-j)) * (jets v.val z).det

def Z (n : ℕ) (j : ℤ) (z : ℂ) :=
  (wave (n+1) j:ℂ) * ∑' v : Fiber n j, atom v z

def ZR (n : ℕ) (j : ℤ) (T : ℝ) := wave (n+1) j * exp (T*j) * partition n T j

theorem det_real (v : Fin n → ℤ) (T : ℝ) :
    ((jets v T).det:ℂ) = (jets v (T:ℂ)).det := by
  refine (RingHom.map_det Complex.ofRealHom (jets v T)).trans ?_
  congr 1
  ext i j : 1
  simp [jets,B]

theorem Z_real (n : ℕ) (j : ℤ) (T : ℝ) : Z n j T = ↑(ZR n j T) := by
  unfold Z ZR partition
  rw [mul_assoc,Complex.ofReal_mul]
  congr 1
  rw [← tsum_mul_left,Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [atom,← mul_assoc,← exp_add,Complex.ofReal_mul,det_real,Complex.ofReal_exp]
  push_cast;congr 2;ring

theorem central (b : Fin n) (j : ℤ) (ht : 0 < T) :
    Weyl.density (π^2/T) (Transitions.scalar b j) =
      factorials n / Lattice.constant n / Turns.scale n T *
      exp (T*((j:ℝ)^2/n-j)) * ZR n j T := by
  have hw := Gaussian.wave_sq (n+1) j
  have he := left_ne_zero_of_mul_eq_one hw
  have hc := Lattice.constant_pos n
  have hs := Turns.scale_pos (Fin.pos b) ht
  have hf := factorials_pos n
  rw [Winding.wrap_scalar b j (by positivity),div_div_cancel₀ (by positivity : π^2 ≠ 0)]
  change Weyl.levels T (Transitions.lift b (-j)) 0 / normal _ / _ = _
  rw [Winding.shifted_level b j ht,Winding.shifted_normal,ZR,partition_eq n ht,
    mul_sub,mul_div_assoc',exp_sub]
  field_simp
  rw [sq,hw,mul_one]
end
end HeatKernel.FirstFoot.ShortTime
