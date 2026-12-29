/-
Compress repeated heights by integer addition. The equality of the resulting expression to the full real sum is independent of the order of enumeration.
-/
import PolarHeat.ExceptionalFoot
import PolarHeat.WallSlope

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}


abbrev Totals := List (ℤ × ℤ)

def insertHeight (u v : ℤ) : Totals → Totals
  | [] => [(u,v)]
  | (x,y)::xs => if u = x then (u,v+y)::xs else (u,v)::(x,y)::xs

def collect (e : Position n) (B : List (Row n)) : Totals :=
  B.foldr (fun l t => insertHeight (e.height l) (e.change l) t) []

def evaluate (f : ℤ → ℝ) (T : Totals) := (T.map fun t => f t.1 * t.2).sum

lemma evaluate_insert (f : ℤ → ℝ) (T : Totals) (u v : ℤ) :
    evaluate f (insertHeight u v T) = f u*v + evaluate f T := by
  rcases T with _|⟨⟨x,y⟩,xs⟩
  · simp [insertHeight,evaluate]
  by_cases h : u=x
  · subst x
    simp [insertHeight,evaluate,mul_add,add_assoc]
  simp [insertHeight,h,evaluate]

lemma evaluate_collect (f : ℤ → ℝ) (e : Position n) (B : List (Row n)) :
    evaluate f (collect e B) =
      (B.map fun l => f (e.height l) * (e.change l:ℝ)).sum := by
  induction B with
  | nil => rfl
  | cons l B ih =>
    simp only [collect,List.foldr_cons,evaluate_insert,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

def earlySum (e : Position n) (B : List (Row n)) :=
  evaluate (fun u => fSlope ((u:ℝ)/e.N)) (collect e B)

def lateSum (e : Position n) (A : List (Row n)) (δ : ℤ) :=
  evaluate (fun u => sin (2*π*((u:ℝ)/(δ*e.N)))) (collect e A)

def Rows (r m : ℝ) (a : Fin n → V) (B : List (Row n)) (R : ι → Factor V) :=
  ∀ g : V → ℝ, Function.Even g → mass R g = m * (B.map fun l => g (rescale r (combine a l))).sum

lemma Frame.eval_height (h : Frame r a w) (l : Row n) (e : Position n) :
    ⟪rescale r (combine a l),e.point w⟫ = (e.height l:ℝ)/e.N := by
  rw [rescale,real_inner_smul_left,h.row_point,← mul_div_assoc,inv_mul_cancel_left₀ h.pos.ne']

lemma Frame.eval_change (h : Frame r a w) (l : Row n) (e : Position n) :
    ⟪rescale r (combine a l),e.direction w⟫ = (e.change l:ℝ) := by
  rw [rescale,real_inner_smul_left,h.row_direction,inv_mul_cancel_left₀ h.pos.ne']


lemma Frame.short_sum (h : Frame r a w) (hR : Rows r m a B R) (e : Position n) :
    2 * ampSlope R (e.point w) (e.direction w) = m * earlySum e B := by
  rw [slope_sum,hR _ (slope_even _ _),earlySum,evaluate_collect]
  simp only [slopeTest,h.eval_height,h.eval_change]

def frequency (r : ℝ) (a : Fin n → V) (δ : ℤ) (l : Row n) :=
  (δ:ℝ)⁻¹ • rescale r (combine a l)

def moment (A : List V) (x v : V) := (A.map fun y => sin (2*π*⟪y,x⟫) * ⟪y,v⟫).sum

lemma Frame.long_sum (h : Frame r a w) (A : List (Row n)) (e : Position n) (δ : ℤ) :
    moment (A.map (frequency r a δ)) (e.point w) (e.direction w) =
      (δ:ℝ)⁻¹ * lateSum e A δ := by
  rw [moment,List.map_map,lateSum,evaluate_collect]
  induction A with
  | nil => simp
  | cons l A ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,ih]
    simp only [Function.comp_apply,frequency,real_inner_smul_left,h.eval_height,h.eval_change]
    ring_nf
end
end PolarHeat.Exceptional
