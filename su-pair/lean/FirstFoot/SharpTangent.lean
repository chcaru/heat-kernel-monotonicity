/-
The moving Gaussian column and its compensated derivative have the same error scale.
-/
import FirstFoot.SharpBorder

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {y v : ℝ}

theorem marked_next (m d k : ℕ) (hv' : v < 1) (hy : 0 < y) (hu : y < v) :
    Next (1-v) d (marked m y v k) (gradient y k) 0 := by
  have h (i : ℕ) := shifted m i hv' hy hu
  have he := (h (k+1)).sub ((h k).scale y)
  rw [mul_zero,sub_zero] at he
  have ha := ((h (k-1)).scale k).sub (he.multiply.scale 2)
  rw [mul_zero,mul_zero,sub_zero] at ha
  apply of_fast
  convert ha using 1
  funext t
  simp only [marked,piece,pureColumn,lowering,LinearMap.coe_mk,AddHom.coe_mk,act,gradient,pow_succ]
  ring

theorem value_next (d : ℕ) (hv : 1/2 ≤ v) (hv' : v < 1) (hy : 0 < y) (hu : y < v) :
    Next (1-v) d (value (d+1) y v)
      (y^(d+1)*Terminal.profile (consecutive (d+1))) (size d*(y^d-y^(d+1))) := by
  have he : value (d+1) y v = border (d+1) v (piece (d+1) y v 0) :=
    funext fun t => piece_eq _ _ _ _ _
  rw [he]
  exact border_next (g := fun k => y^k) d hv hv' fun k =>
    of_fast (shifted _ k hv' hy hu)

theorem tangent_next (d : ℕ) (hv : 1/2 ≤ v) (hv' : v < 1) (hy : 0 < y) (hu : y < v) :
    Next (1-v) d (tangent (d+1) y v)
      (gradient y (d+1)*Terminal.profile (consecutive (d+1)))
      (size d*(gradient y d-gradient y (d+1))) := by
  rw [tangent_eq]
  exact border_next d hv hv' fun k => marked_next _ _ k hv' hy hu

def pace (y : ℝ) := (1-y)/4

theorem pace_pos (hu : y < 1) : 0 < pace y := by unfold pace; linarith

/-- Two different tilts cancel exactly the term with winding zero. -/
def contrast (d : ℕ) (F : ℕ → ℝ → ℝ → ℝ → ℝ) (y t : ℝ) :=
  scale (pace y) d t * (F (d+1) y (1-pace y) t - F (d+1) y (1-2*pace y) t)

theorem contrast_limit {F : ℕ → ℝ → ℝ → ℝ → ℝ} {d : ℕ} {a b : ℝ}
    (hy : 0 < y) (hu : y < 1)
    (h : ∀ u : ℝ, 1/2 ≤ u → u < 1 → y < u → Next (1-u) d (F (d+1) y u) a b) :
    Tendsto (contrast d F y) atTop (𝓝 b) := by
  have hl := pace_pos hu
  have he : 2*pace y < 1/2 ∧ y < 1-2*pace y := by unfold pace; constructor <;> linarith
  have ha := h (1-pace y) (by linarith) (by linarith) (by linarith)
  rw [sub_sub_cancel] at ha
  have hb := (h (1-2*pace y) (by linarith) (by linarith) he.2).slower (u := pace y) (by linarith)
  have hh := Tendsto.sub ha hb
  rw [sub_zero] at hh
  exact hh.congr fun t => by unfold contrast; ring

end Sharp

end
end HeatKernel.FirstFoot
