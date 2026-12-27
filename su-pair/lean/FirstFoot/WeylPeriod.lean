/-
The determinant with no parity twist at arbitrary traceless turns. Removing
the Gaussian cost of the mean makes its coefficients n-periodic.
-/
import FirstFoot.WeylLevels

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

def levels (T : ℝ) (u : Vec n) : Coeff := level (orders u) T u

def momentDet (T : ℝ) (u : Vec n) (x : ℝ) :=
  (moments 0 (orders u) u T x).det

theorem level_expansion (ht : 0 < T) (hu : ∑ i, u i = 0) (x : ℝ) :
    HasSum (stretch x (levels T u)) (momentDet T u x) := by
  let w : Fin n → ℤ := fun i => ⌊u i⌋
  let v := Lattice.recenter u w 0
  have hc : Complete (orders u) v := by
    have he : v = fun i => Int.fract (u i) := by
      funext i
      simp only [v,Lattice.recenter,w,Int.fract,add_zero]
    rw [he]
    exact complete u
  have hh : Expansion 0 (orders u) T v (level (orders u) T v) := by
    intro y
    simpa [wave] using grouped 0 hc ht y
  have hp := project ht hu (w := w) (b := 0) hh x
  refine hp.congr_fun fun k => ?_
  simp [stretch,reduced,levels,wave,v,shift_level]

theorem period (ht : 0 < T) (hu : ∑ i, u i = 0) (q k : ℤ) :
    exp (n*(T*(q:ℝ)^2)+2*T*q*k) * levels T u (q*n+k) = levels T u k := by
  let w : Fin n → ℤ := fun _ => q
  have he : Lattice.recenter u w q = u := by
    funext i
    simp [Lattice.recenter,w]
  have hh : Expansion 0 (orders u) T (Lattice.recenter u w q) (levels T u) := by
    rw [he]
    intro y
    simpa only [hu,add_zero] using! level_expansion ht hu y
  have hp := project ht hu hh
  have hl := level_expansion ht hu
  have eq : reduced n 0 T q (∑ i, w i) (levels T u) = levels T u := by
    refine determine (c := 0) (fun x => (hp x).summable) (fun x => (hl x).summable) fun x => ?_
    simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum,
      (hp x).tsum_eq,(hl x).tsum_eq,momentDet]
  have hw : (∑ i, w i) = q * (n:ℤ) := by simp [w,mul_comm]
  rw [hw] at eq
  simpa [reduced,wave,add_comm k] using congrFun eq k

def residue (T : ℝ) (u : Vec n) (j : Fin n) :=
  exp (T*j.val^2/n) * levels T u j.val

theorem residue_zero [NeZero n] (u : Vec n) (T : ℝ) : residue T u 0 = levels T u 0 := by
  simp [residue]

end
end HeatKernel.FirstFoot.Weyl
