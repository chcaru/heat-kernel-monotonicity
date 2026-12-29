/-
Identify the middle root orbit in rank four and carry it through the triality isometries.
-/
import PolarHeat.TurnFour

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V} {u v w A B C D : V}


omit [InnerProductSpace ℝ V] in
lemma short_rows (d : Fin 4 → V) {g : V → ℝ} (hg : Function.Even g) :
    (∑ i, ∑ j, (if i = j then 0 else pair g (d i) (d j))) =
      2 * short (d 0) (d 1) (d 2) (d 3) g := by
  simp (config := {decide := true}) only [Fin.sum_univ_four,if_true,if_false,short]
  rw [pair_swap hg (d 0) (d 1),
    pair_swap hg (d 0) (d 2),
    pair_swap hg (d 0) (d 3),
    pair_swap hg (d 1) (d 2),
    pair_swap hg (d 1) (d 3),
    pair_swap hg (d 2) (d 3)]
  ring

def OrbitD (r m : ℝ) (b : Fin 4 → V) (R : ι → Factor V) : Prop :=
  ∀ g : V → ℝ, Function.Even g → mass R g = m * short (rescale r (b 0))
    (rescale r (b 1)) (rescale r (b 2)) (rescale r (b 3)) g

lemma orbit_iff : OrbitD r m b R ↔ Rows R (rescale r ∘ b) 0 0 m := by
  unfold OrbitD Rows
  refine forall_congr' fun g => forall_congr' fun hg => ?_
  rw [short_rows _ hg,zero_mul,zero_mul,zero_add,zero_add,← mul_assoc,div_mul_cancel₀ _ two_ne_zero]
  rfl

lemma OrbitD.turn (h : OrbitD r m b R) (ht : Action T (b 0) (b 1) (b 2) (b 3)) :
    OrbitD r m (T ∘ b) R := by
  intro g hg
  rw [h _ hg,← ((ht.scale r).orbits hg).1]
  simp only [short,pair,Function.comp_apply,map_add,map_sub,rescale,map_smul]

lemma OrbitD.box (h : OrbitD r m b R) (hf : Chart r b) (hm : 0 ≤ m) :
    PositiveForm R (cube b) :=
  PositiveForm.box b r hf.toSquare hf.spans ⟨0,0,m,le_rfl,le_rfl,hm,orbit_iff.mp h⟩

lemma Chart.hadamard (h : Chart r b) :
    ∃ T : V ≃ₗᵢ[ℝ] V, Action T (b 0) (b 1) (b 2) (b 3) ∧
      T (b 0) = halfSum b ∧ ∀ i, i ≠ 0 → T (b i) = b 0 + b i - halfSum b := by
  let a : Mirror V := ⟨b 0 - (b 1 + b 2 + b 3),0⟩
  have hn : ‖a.n‖ ^ 2 = 4*r := by
    change ‖b 0 - (b 1 + b 2 + b 3)‖ ^ 2 = _
    have e := h.quad
    simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_right,h.size,
      e.uv,e.uw,e.uz,e.vw,e.vz,e.wz,inner_add_left];ring
  have he (i) : ⟪a.n,b i⟫ = if i = 0 then r else -r := by
    change ⟪b 0 - (b 1 + b 2 + b 3),b i⟫ = _
    simp only [inner_sub_left,inner_add_left,h.value,h.kronecker]
    fin_cases i <;> simp (config := {decide := true})
  have hr := h.positive
  refine ⟨a.linear,h.quad.half rfl,?_,?_⟩
  · rw [Mirror.linear_eq,hn,he,if_pos rfl,show 2*r/(4*r) = 1/2 by field_simp;norm_num,
      halfSum,Fin.sum_univ_four]
    simp only [a];module
  intro i hi
  rw [Mirror.linear_eq,hn,he,if_neg hi,show 2*(-r)/(4*r) = -1/2 by field_simp;norm_num,
    halfSum,Fin.sum_univ_four]
  simp only [a];module
end
end PolarHeat.ClassicalType
