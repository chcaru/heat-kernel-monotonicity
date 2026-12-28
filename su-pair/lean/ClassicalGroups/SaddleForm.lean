/-
The full Hessian at the middle vertex, including all mixed derivatives and its exact radical.
-/
import ClassicalGroups.NormalAxes

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

theorem H_normal (ht : 0 < t) (a b c d x y u v : ℝ) :
    H t P0 (normal a b c d) (normal x y u v) =
      H t P0 A A * (a*x+c*u+d*v) + H t P0 B B * (b*y) := by
  have hac := flip_mixed (X := A) (Y := C) ht (.inl rfl) (.inl rfl)
  have had' := flip_mixed (X := A) (Y := D) ht (.inl rfl) (.inr rfl)
  have hbc := flip_mixed (X := B) (Y := C) ht (.inr rfl) (.inl rfl)
  have hbd := flip_mixed (X := B) (Y := D) ht (.inr rfl) (.inr rfl)
  obtain ⟨hc,hcd⟩ := cd_pair ht
  simp only [normal,map_add,map_smul,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,H_sym ht P0 B A,H_sym ht P0 C A,H_sym ht P0 D A,H_sym ht P0 C B,
    H_sym ht P0 D B,H_sym ht P0 D C,hac,had',hbc,hbd,ab_zero ht,hcd,hc,ad_same ht]
  ring

theorem off_first (ht : 0 < t) (hx : Tangent X) (ho : off P0 X) (hy : Tangent Y) :
    H t P0 X Y = 0 := by
  have he := off_off ht hx ho
    (show Tangent (Y - block Y) from (MetricHeat.directions 3).sub_mem hy (tangent_block _))
    (off_block hy)
  rwa [map_sub,H_sym ht P0 X (block Y),mixed ht (cent_block Y) ho,sub_zero] at he

theorem H_block (ht : 0 < t) (hx : Tangent X) (hy : Tangent Y) :
    H t P0 X Y = H t P0 (block X) (block Y) := by
  have he := off_first ht ((MetricHeat.directions 3).sub_mem hx (tangent_block _)) (off_block hx) hy
  have hf := off_first ht ((MetricHeat.directions 3).sub_mem hy (tangent_block _)) (off_block hy)
    (tangent_block X)
  rw [map_sub,_root_.sub_apply,sub_eq_zero] at he hf
  rw [he,H_sym ht,hf,H_sym ht]

theorem H_full (ht : 0 < t) (hx : Tangent X) (hy : Tangent Y) :
    H t P0 X Y = H t P0 A A * (alpha X*alpha Y + gamma X*gamma Y + delta X*delta Y) +
      H t P0 B B * (beta X*beta Y) := by
  rw [H_block ht hx hy]
  exact H_normal ht _ _ _ _ _ _ _ _

def radical (t : ℝ) (P : SU 3) (X : Mat 3) : Prop :=
  Tangent X ∧ ∀ Y : Mat 3, Tangent Y → H t P X Y = 0

theorem middle_radical (ht : 0 < t) (hx : Tangent X) : radical t P0 X ↔ off P0 X := by
  refine ⟨fun h => ?_,fun ho => ⟨hx,fun _ => off_first ht hx ho⟩⟩
  have hz (a b c d : ℝ) :
      H t P0 A A * (alpha X*a+gamma X*c+delta X*d) + H t P0 B B * (beta X*b) = 0 := by
    have he := off_first ht ((MetricHeat.directions 3).sub_mem hx (tangent_block _)) (off_block hx)
      (normal_tangent a b c d)
    rwa [map_sub,_root_.sub_apply,h.2 _ (normal_tangent _ _ _ _),zero_sub,neg_eq_zero,
      block,H_normal ht] at he
  have ha := (H_A ht).ne'
  have hb := (H_B ht).ne
  have a : alpha X = 0 := by simpa [ha] using hz 1 0 0 0
  have b : beta X = 0 := by simpa [hb] using hz 0 1 0 0
  have c : gamma X = 0 := by simpa [ha] using hz 0 0 1 0
  have d : delta X = 0 := by simpa [ha] using hz 0 0 0 1
  simpa only [block,a,b,c,d,normal,zero_smul,zero_add,sub_zero] using off_block hx
end
end HeatKernel.FirstFoot.Triangle
