/-
Rescaling the affine images to the ordinary alternating lattice sum.
-/
import ClassicalGroups.BridgeWalls

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


def sq (x : Vec n) := ∑ i, (x i)^2
def reduce (b : ℝ) (x : Vec n) := fun i => x i/b
def base (a c : ℝ) (v : Fin n → ℤ) (t : ℝ) (x : Vec n) :=
  fun i => (v i:ℝ) + reduce (span a c t) x i

theorem scale_space (v : Fin n → ℤ) (ht : 0 < t) (hs : 1 ≤ span a c t) :
    energy a c t v x = c*sq x/span a c t - (a*span a c t/t)*sq (base a c v t x) := by
  have h : span a c t ≠ 0 := by linarith
  rw [energy,sq,sq,mul_sum,mul_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [base,reduce]
  field_simp
  unfold span
  ring

theorem scale_vandermonde (v : Fin n → ℤ) (hs : 1 ≤ span a c t) :
    D (location a c t v x) = span a c t^Weyl.degree n * D (base a c v t x) := by
  have h : span a c t ≠ 0 := by linarith
  rw [← D_scale]
  congr 1
  funext i
  simp only [location,shift,base,reduce];field_simp;ring

theorem scaled (v : Fin n → ℤ) (ht : 0 < t) (hs : 1 ≤ span a c t) :
    image a c v t x = span a c t^Weyl.degree n * exp (c*sq x/span a c t) *
      Lattice.lifted 0 (a*span a c t/t) (reduce (span a c t) x) v := by
  let y := base a c v t x
  let b := a*span a c t/t
  have he : Lattice.lifted 0 b (reduce (span a c t) x) v = exp (-b*sq y)*D y := by
    rw [D,det,sq,mul_sum,exp_sum,← Matrix.det_mul_column,
      Lattice.lifted,← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Lattice.entry,y,base,mul_comm]
  rw [image_formula,scale_space v ht hs,scale_vandermonde v hs,he,sub_eq_add_neg,
    exp_add,neg_mul]
  ring

def solution (a c : ℝ) : Field n :=
  fun t x => span a c t^Weyl.degree n * exp (c*sq x/span a c t) *
      alternating (a*span a c t/t) (reduce (span a c t) x)

theorem solution_sum (p : Panel a c T) (hu : t ∈ Set.Ioc (0:ℝ) T) (x : Vec n) :
    HasSum (fun v : Fiber n 0 => image a c v.val t x) (solution a c t x) := by
  obtain ⟨hs,hh⟩ := p.range hu.1 hu.2
  have ha := one_pos.trans_le (hs.trans hh)
  have ht := hu.1
  have hp := one_pos.trans_le hs
  refine ((Lattice.summation 0 (reduce (span a c t) x)
    (by positivity : 0 < a*span a c t/t) 0).mul_left _).congr_fun ?_
  intro v
  exact scaled _ ht hs

theorem Alcove.reduced (hx : Alcove x) (ha : 1 ≤ a) : Alcove (reduce a x) := by
  refine ⟨by simp only [reduce,← sum_div,hx.1,zero_div],?_⟩
  intro i j hij
  rw [reduce,reduce,← sub_div]
  exact ⟨div_nonneg (hx.2 i j hij).1 (by linarith),
    (div_le_one (by linarith : 0 < a)).mpr ((hx.2 i j hij).2.trans ha)⟩

theorem fixed_value (t : ℝ) (x : Vec n) : solution 1 0 t x = alternating (1/t) x := by
  have hy : reduce 1 x = x := by ext; simp [reduce]
  simp [solution,span,hy]

theorem estimate (p : Panel a c T) (hn : 0 < n) (hx : Alcove x) :
    alternating (1/T) x ≤ solution a c T x := by
  rw [← fixed_value,← sub_nonpos]
  refine comparison p hn (fun t y => solution 1 0 t y - solution a c t y) ?_ ?_ hx
  · intro t ht y _
    exact (solution_sum (fixed p.pos) ht y).sub (solution_sum p ht y)
  intro t ht y hy hi
  obtain ⟨hs,hh⟩ := p.range ht.1 ht.2
  rw [fixed_value,vanish hy hi,sub_nonpos,solution]
  have h1 := one_pos.trans_le hs
  have h2 := h1.trans_le hh
  have h3 := ht.1
  exact mul_nonneg (by positivity) (alternating_nn hn (hy.reduced hs) (by positivity))
end
end HeatKernel.FirstFoot.Bridge
