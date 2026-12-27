/-
Distance along the translated exponential, measured by an infimum
over all competitors in the length theorem. The comparison includes
piecewise continuously differentiable paths with arbitrary speed.
-/
import MatrixHeat.TwoPoint

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {g : ℝ → Mat n} {L : ℝ} {X : Mat n}

theorem translated_length (a : SU n) (h : HasLength g L) :
    HasLength (fun r => a.val * g r) L := by
  obtain ⟨hg,hc,S,ℓ,hℓ,h0,h1,hd⟩ := h
  refine ⟨fun r hr => Submonoid.mul_mem _ a.property (hg r hr),?_ ,S,ℓ,hℓ,h0,h1,?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hc k j)
  intro r hr hs
  obtain ⟨V,hv,he⟩ := hd r hr hs
  refine ⟨_,hv.left a.val,?_⟩
  rw [speed_left (Matrix.mem_specialUnitaryGroup_iff.mp a.property).1]
  exact he

def lengths (a b : SU n) : Set ℝ :=
  {L | ∃ g, HasLength g L ∧ g 0 = a.val ∧ g 1 = b.val}

def distance (a b : SU n) : ℝ := sInf (lengths a b)

theorem least_segment (a : SU n) (h : PathInGroup X) (hm : Minimizing X)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) :
    IsLeast (lengths (a * ray X h r) (a * ray X h s)) ((s-r)*√(cost X)) := by
  obtain ⟨ha,hb⟩ := hm r s hr hrs hs
  constructor
  · refine ⟨_,translated_length a ha,?_,?_⟩
    · rw [mul_zero,add_zero]
      rfl
    rw [mul_one,add_sub_cancel]
    rfl
  rintro L ⟨g,hg,h0,h1⟩
  refine hb _ L (translated_length a⁻¹ hg) ?_ ?_
  · rw [h0]
    exact congrArg Subtype.val (inv_mul_cancel_left a (ray X h r))
  rw [h1]
  exact congrArg Subtype.val (inv_mul_cancel_left a (ray X h s))

theorem distance_segment (a : SU n) (h : PathInGroup X) (hm : Minimizing X)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) :
    distance (a * ray X h r) (a * ray X h s) = (s-r)*√(cost X) :=
  (least_segment a h hm hr hrs hs).csInf_eq

def arc (a : SU n) (X : Mat n) (h : PathInGroup X) (s : ℝ) : SU n :=
  a * ray X h (s / √(cost X))

theorem arc_start (a : SU n) (h : PathInGroup X) : arc a X h 0 = a := by
  have he : ray X h 0 = 1 := by
    apply Subtype.ext
    change NormedSpace.exp ((0:ℝ) • X) = 1
    rw [zero_smul,NormedSpace.exp_zero]
  rw [arc,zero_div,he,mul_one]

theorem arc_distance (a : SU n) (h : PathInGroup X) (hm : Minimizing X)
    (hp : 0 < cost X) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ √(cost X)) :
    distance (arc a X h r) (arc a X h s) = s-r := by
  have ht := Real.sqrt_pos_of_pos hp
  rw [arc,arc,distance_segment a h hm (div_nonneg hr ht.le)
    (div_le_div_of_nonneg_right hrs ht.le) ((div_le_one ht).mpr hs),
    ← sub_div,div_mul_cancel₀ _ ht.ne']

end
end HeatKernel.FirstFoot.MatrixHeat
