/-
Separating one coordinate and extracting the correct wrap and sign.
-/
import ClassicalGroups.AllTimes
import FirstFoot.LatCluster

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


def split (m : ℕ) (a b : ℝ) : Vec (m+1) := Fin.cons a (fun _ => b)

def aux (m : ℕ) (D : ℝ) := (1+D)/↑(m+1:ℕ)

def coord (m : ℕ) (D : ℝ) := split m (1+D-aux m D) (-aux m D)

def raw (m : ℕ) (D : ℝ) := split m D 0

def index (m : ℕ) : Orders (m+1) := Fin.cons 0 (consecutive m)

theorem split_sum (m : ℕ) (a b : ℝ) : ∑ i, split m a b i = a + m*b := by
  simp [split,Fin.sum_univ_succ]

theorem coord_sum (m : ℕ) (D : ℝ) : ∑ i, coord m D i = 0 := by
  rw [coord,split_sum,aux]
  push_cast;field_simp;ring

theorem centered (m : ℕ) (D : ℝ) :
    Lattice.recenter (coord m D) (Winding.single 0 1) (aux m D) = raw m D := by
  funext i
  cases i using Fin.cases <;> simp [Lattice.recenter,coord,raw,split,Winding.single]

theorem coord_base (m : ℕ) (D : ℝ) :
    coord m D = move (split m (D-aux m D) (-aux m D)) (Winding.single 0 1) := by
  funext i
  cases i using Fin.cases <;> simp [coord,split,move,Winding.single]
  ring

theorem index_split (m : ℕ) {a b : ℝ} (h : ¬ wall (a-b)) :
    orders (split m a b) = index m := by
  rw [split,orders_fresh _ _ (fun _ => h),orders_const,index]

theorem index_coord (m : ℕ) (h : ¬ wall D) : orders (coord m D) = index m := by
  rw [coord_base,orders_move,index_split]
  simpa using h

theorem index_complete (m : ℕ) (D : ℝ) : Complete (index m) (raw m D) := by
  intro i k hi
  cases i using Fin.cases with
  | zero => simp [index] at hi
  | succ i =>
    simp only [index,Fin.cons_succ] at hi
    obtain ⟨j,_,e⟩ := complete_zero m i k hi
    exact ⟨j.succ,by simp [raw,split],by simp [index,e]⟩

theorem normal_coord (m : ℕ) (h : ¬ wall D) :
    normal (coord m D) = (-1:ℝ)^m * sin (π*D)^m * Lattice.constant m := by
  rw [coord_base]
  unfold normal factors
  rw [orders_move,sine_move,Winding.single_sum,mul_left_comm,← factors,← normal]
  rw [split,normal_fresh _ _ (fun _ => by simpa using h),normal_const]
  simp [mul_assoc]


open Laurent Contour

theorem lift_formula {a : Coeff} (h : ¬ wall D) (ht : 0 < T)
    (ha : Expansion 0 (index m) T (raw m D) a) :
    Weyl.levels T (coord m D) 0 = exp (↑(m+1:ℕ)*(T*aux m D^2)) * a 1 := by
  rw [← centered,← index_coord m h] at ha
  have hp := project ht (coord_sum m D) ha
  have hl := Weyl.level_expansion ht (coord_sum m D)
  have he : reduced (m+1) 0 T (aux m D) (∑ i, Winding.single (0:Fin (m+1)) 1 i) a =
      Weyl.levels T (coord m D) := by
    refine determine (c := 0) (fun x => (hp x).summable) (fun x => (hl x).summable) fun x => ?_
    simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum,
      (hp x).tsum_eq,(hl x).tsum_eq,Weyl.momentDet]
  rw [← he,Winding.single_sum]
  simp [reduced,Gaussian.wave]
end
end HeatKernel.FirstFoot.EdgeJets
