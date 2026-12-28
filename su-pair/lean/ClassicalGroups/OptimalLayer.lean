/-
Uniform optimal rise on the family of minimizing rays from center to foot.
-/
import ClassicalGroups.PeakValue

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
def Best (m : ℕ) (z B : ℝ) : Prop :=
  let T := (m:ℝ)*z/2
  0 < K m T 0 ∧
  (∀ i : Fin (m+1), i ≠ 0 → ∀ w ∈ Set.Icc (0:ℝ) 1,
    Turns.Shortest (Turns.generator (angles i (w/m))) ∧
    Turns.Minimizing (Turns.generator (angles i (w/m))) ∧
    HasDerivAt (fun s => Weyl.density (π^2/T) (segment i (w/m) s))
      (radial m T (w/m)) 1) ∧
  (∀ w ∈ Set.Ioo (0:ℝ) 1, 0 < radial m T (w/m)) ∧
  ∃ w ∈ Set.Ioo (0:ℝ) 1, (∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ w →
    objective m T x < objective m T w) ∧
    |w-(1/2-curvature z/(16*m))| ≤ B*delta m z/m ∧
    |objective m T w -
      (curvature z/(4*m)-(amplitude z/4+curvature z^2/32)/m^2)| ≤ B*delta m z/m^2

theorem best (W : Fine m (m*z/2) z C) : Best m z (valueCost C) := by
  refine ⟨W.base,?_,fun _ hw => W.positive hw,?_⟩
  · intro i hi w hw
    have hd := Data.coordinate (m := m) hw
    have hh := shortest hi (D := w/m) ⟨hd.1,hd.2.trans (W.wide.trans (by norm_num))⟩
    exact ⟨hh.1,hh.2,radial_deriv W.rank W.pos hi _⟩
  obtain ⟨w,hw,he⟩ := W.exists_zero
  have hi := Set.Ioo_subset_Icc_self hw
  refine ⟨w,hw,fun _ hx hn => W.maximum hi he hx hn,?_,?_⟩
  · have hc : placeCost C ≤ valueCost C := by
      unfold placeCost valueCost
      linarith [W.cost]
    have hp := (W.position hi he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (delta_positive W.toScale).le) W.u_pos.le)
    rw [show curvature z/(16*m) = curvature z*unit m/16 by rw [unit];ring,Fine.scale]
    exact hp
  have hh := W.value_estimate hi he
  unfold expected unit at hh
  convert hh using 2 <;> ring

/-- Both expansions are uniform all the way down to the moving lower endpoint.
The maximization is over the edge parameter and the derivative is taken
along the actual minimizing segment up to its final point. -/
theorem optimal_edge :
    ∃ B > (0:ℝ), ∀ᶠ m : ℕ in atTop, 3 ≤ m ∧ ∀ z : ℝ, 4+eta m ≤ z → z ≤ 12 → Best m z B := by
  obtain ⟨C,hC,h⟩ := bounded (H := 1) le_rfl
  refine ⟨valueCost C,by unfold valueCost;positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (100*(C+10000)))]
    with m hm hr hd
  refine ⟨hr,fun z hl hu => best ⟨hm z hl hu,?_⟩⟩
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 100*(C+10000) ≤ (m:ℝ) := hd
  rw [unit,mul_one_div,div_le_iff₀ hp]
  linarith
end
end HeatKernel.FirstFoot.Layer
