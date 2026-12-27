/-
Two forms of the order property on the punctured interval. Both use
all isometries, including those presented with no regularity assumption.
-/
import SmallRanks.Dichotomy
import CommonRay.Positive

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay MetricHeat

variable {n d : ℕ} {B : Fin d → Mat n} {h : Axes B} {a : SU n}
variable {f g : SU n → ℝ} {R r : ℝ} {γ : ℝ → SU n}

def OrderedOff (h : Axes B) (a : SU n) (f : SU n → ℝ) :=
  ∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a → UnitInterval h R γ →
    AntitoneOn (fun r => f (a⁻¹ * γ r)) (Set.Ioc 0 R)

def StrictOff (h : Axes B) (a : SU n) (f : SU n → ℝ) :=
  ∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a → UnitInterval h R γ →
    StrictAntiOn (fun r => f (a⁻¹ * γ r)) (Set.Ioc 0 R)

theorem StrictOff.ordered (hf : StrictOff h a f) : OrderedOff h a f :=
  fun _ hR _ h0 hg => (hf _ hR _ h0 hg).antitoneOn

theorem UnitInterval.away (hg : UnitInterval h R γ) (h0 : γ 0 = a)
    (hr : r ∈ Set.Ioc 0 R) : a⁻¹ * γ r ≠ 1 := by
  intro he
  have hd := hg.dist le_rfl hr.1.le hr.2
  letI := h.space.toPseudoMetricSpace
  have hz : h.space.dist (γ r) (γ r) = 0 := dist_self _
  rw [h0,inv_mul_eq_one.mp he,hz,sub_zero] at hd
  exact hr.1.ne hd

theorem StrictOff.affine (hf : StrictOff h a f) {A c : ℝ} (ha : 0 < A)
    (he : ∀ x, x ≠ 1 → g x = A*f x + c) : StrictOff h a g := by
  intro R hR γ h0 hg r hr s hs hrs
  dsimp only
  rw [he _ (hg.away h0 hs),he _ (hg.away h0 hr)]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (hf _ hR _ h0 hg hr hs hrs) ha) _

theorem not_ordered (a : SU n) (hi : Increases h f) : ¬ OrderedOff h a f := by
  intro ho
  obtain ⟨X,hX,_,_,_,hc,b,hb,he⟩ := hi
  obtain ⟨h0,hg,_,_,hm⟩ := he a
  have hR := sqrt_pos_of_pos hc
  have hh := ho _ hR _ h0 hg.2 ⟨hb.1,hb.2.le⟩ ⟨hR,le_rfl⟩ hb.2.le
  exact (hm (Set.left_mem_Icc.mpr hb.2.le) (Set.right_mem_Icc.mpr hb.2.le) hb.2).not_ge hh

def Classification {n d : ℕ} {B : Fin d → Mat n} (h : Axes B) (f : SU n → ℝ) :=
  (∀ a, (OrderedOff h a f ↔ n ≤ 3) ∧ (StrictOff h a f ↔ n ≤ 3)) ∧
  (4 ≤ n → Increases h f)

theorem classify (hs : n ≤ 3 → ∀ a, StrictOff h a f) (hl : 4 ≤ n → Increases h f) :
    Classification h f := by
  refine ⟨fun a => ?_,hl⟩
  have hh : OrderedOff h a f → n ≤ 3 := by
    intro ho
    by_contra! he
    exact not_ordered a (hl he) ho
  exact ⟨⟨hh,fun he => (hs he a).ordered⟩,⟨fun hf => hh hf.ordered,fun he => hs he a⟩⟩

end
end HeatKernel.FirstFoot.SmallRanks
