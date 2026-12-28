/-
A finite maximum principle, including the upper time face and the common translation mode.
-/
import ClassicalGroups.BridgeAlcove

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


def weight (n : ℕ) (t : ℝ) := t^(n^2+1)
def quotient (U : Field n) (p : ℝ × Vec n) := U p.1 p.2 / weight n p.1

theorem time_gain {h : ℝ → ℝ} {d : ℝ} (ht : 0 < t) (ha : a < t)
    (hp : 0 < h t) (hd : HasDerivAt h (d/4 + ((n:ℝ)^2/(2*t))*h t) t)
    (hm : ∀ s ∈ Set.Icc a t, h s / weight n s ≤ h t / weight n t) : 0 < d := by
  have hd' := hd.fun_div ((hasDerivAt_id' t).fun_pow (n^2+1)) (by positivity)
  have hh : 0 ≤ ((d/4 + ((n:ℝ)^2/(2*t))*h t)*t^(n^2+1) -
      h t*(↑(n^2+1:ℕ)*t^(n^2+1-1)*1))/(t^(n^2+1))^2 := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd').1 ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs.1.le,hs.2.le⟩)) (sub_nonpos.mpr hs.2.le)
  rw [le_div_iff₀ (by positivity),zero_mul] at hh
  have hh' := hh
  rw [pow_succ,Nat.succ_sub_one,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hh'
  field_simp at hh'
  rw [pow_succ t] at hh'
  apply pos_of_mul_pos_left _ (show 0 ≤ t * (t^(n^2) * t) by positivity)
  linarith only [hh',mul_pos hp (show 0 < t^(n^2)*t by positivity),
    mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ h t*(t^(n^2)*t) by positivity)]

def CanCenter (U : Field n) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ y, 0 < U t y → U t y ≤ U t (centered y)

theorem no_max {U : Field n} (hn : 0 < n) (h : Solution U) (hc : CanCenter U)
    (ht : 0 < t) (ha : a < t) (hx : Inside x)
    (hp : 0 < U t x)
    (hm : ∀ s ∈ Set.Icc a t, ∀ y, Alcove y → quotient U (s,y) ≤ quotient U (t,x))
    (h0 : Alcove x) : False := by
  obtain ⟨d,hd,he⟩ := h t ht x
  have hh := time_gain ht ha hp he (fun s hs => hm s hs x h0)
  refine hh.not_ge (sum_nonpos fun i _ => ?_)
  obtain ⟨g,hg,hi⟩ := hd i
  refine (Parabolic.curvature ?_ hg hi).2
  have hu : Continuous (Function.update x i) := (continuous_update (A := fun _ : Fin n => ℝ) i).comp
    ((continuous_const (y := x)).prodMk continuous_id)
  have hu' : Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by
    simpa using hu.tendsto (x i)
  filter_upwards [hu'.eventually hx.eventual] with u hU
  rw [Function.update_eq_self]
  by_cases hp' : 0 < U t (Function.update x i u)
  · have hl := hm t ⟨ha.le,le_rfl⟩ _ (center_in hn hU)
    exact (hc t ht _ hp').trans ((div_le_div_iff_of_pos_right
      (by unfold weight;positivity : 0 < weight n t)).mp hl)
  exact (le_of_not_gt hp').trans hp.le

def slab (n : ℕ) (a T : ℝ) := Set.Icc a T ×ˢ {x : Vec n | Alcove x}

theorem max_principle {U : Field n} (hn : 0 < n) (ha : 0 < a) (haT : a ≤ T)
    (h : Solution U) (hc : CanCenter U)
    (hf : ContinuousOn (quotient U) (slab n a T)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Set.Icc a T, ∀ x, Alcove x → (t = a ∨ ¬Inside x) → quotient U (t,x) ≤ M)
    (hx : Alcove x) : quotient U (T,x) ≤ M := by
  have hm : (T,x) ∈ slab n a T := ⟨⟨haT,le_rfl⟩,hx⟩
  obtain ⟨⟨t,y⟩,⟨ht,hy⟩,hu⟩ := (isCompact_Icc.prod (compact n)).exists_isMaxOn ⟨_,hm⟩ hf
  refine (hu hm).trans ?_
  by_contra! hp
  have ha' : a < t := lt_of_le_of_ne ht.1 fun he => hp.not_ge (hb _ ht y hy (.inl he.symm))
  have hi : Inside y := by_contra fun hh => hp.not_ge (hb _ ht y hy (.inr hh))
  have ht' := ha.trans ha'
  have hu' : 0 < U t y / weight n t := hM.trans_lt hp
  rw [lt_div_iff₀ (by unfold weight;positivity),zero_mul] at hu'
  exact no_max hn h hc ht' ha' hi hu' (fun _ hs _ hz => hu ⟨⟨hs.1,hs.2.trans ht.2⟩,hz⟩) hy
end
end HeatKernel.FirstFoot.Bridge
