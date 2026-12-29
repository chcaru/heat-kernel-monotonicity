/-
Coordinates on a unit product torus, written with a minus sign to
match the half-open fundamental cells used in the integration lemmas.
-/
import PolarHeat.Dual

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

def chart : V ≃L[ℝ] (ι → ℝ) :=
  b.equivFun.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.neg ℝ)

def wrap (x : V) : UnitAddTorus ι := fun i => (chart b x i : UnitAddCircle)

omit [DecidableEq ι] in
lemma chart_apply (x : V) (i : ι) : chart b x i = -b.repr x i := rfl

omit [DecidableEq ι] in
lemma wrap_quotient : IsOpenQuotientMap (wrap b) := by
  have e : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap (A := fun _ : ι => ℝ) (B := fun _ => UnitAddCircle)
    (f := fun _ x => (x : UnitAddCircle)) (fun _ => e)).comp
      (chart b).toHomeomorph.isOpenQuotientMap

omit [DecidableEq ι] in
lemma wrap_zero (x : V) : wrap b x = 0 ↔ x ∈ periods b := by
  rw [periods, Basis.mem_span_iff_repr_mem]
  constructor
  · intro e i
    have h : ((chart b x i : ℝ) : UnitAddCircle) = 0 := congrFun e i
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    rw [chart_apply, zsmul_eq_mul, mul_one] at hm
    exact ⟨-m, by simpa using congrArg Neg.neg hm⟩
  · intro e
    ext i
    obtain ⟨m, hm⟩ := e i
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨-m, by simp [chart_apply, ← hm]⟩

omit [DecidableEq ι] in
lemma wrap_sub (x y : V) : wrap b (x - y) = wrap b x - wrap b y := by
  ext i
  simp only [wrap, map_sub, Pi.sub_apply, AddCircle.coe_sub]

omit [DecidableEq ι] in
lemma wrap_eq (x y : V) : wrap b x = wrap b y ↔ x - y ∈ periods b := by
  rw [← sub_eq_zero, ← wrap_sub, wrap_zero]

omit [DecidableEq ι] in
lemma wrap_add (x : V) (z : periods b) : wrap b (x + z) = wrap b x :=
  (wrap_eq b _ _).mpr (by simp)

omit [DecidableEq ι] in
lemma wrap_descend {s : ℝ} (hs : 0 < s) :
    ∃ f : C(UnitAddTorus ι, ℂ), ∀ x : V, f (wrap b x) = theta (periods b) s x := by
  let g := fun y => (theta (periods b) s (Function.surjInv (wrap_quotient b).surjective y) : ℂ)
  have e (x : V) : g (wrap b x) = theta (periods b) s x := by
    let u := Function.surjInv (wrap_quotient b).surjective (wrap b x)
    have hu : wrap b u = wrap b x := Function.surjInv_eq _ _
    have he := theta_period_sub (periods b) s u ((wrap_eq b u x).mp hu)
    rw [sub_sub_cancel] at he
    exact congrArg Complex.ofReal he.symm
  have hc : Continuous g := by
    rw [(wrap_quotient b).isQuotientMap.continuous_iff]
    have he : g ∘ wrap b = fun x => (theta (periods b) s x : ℂ) := funext e
    rw [he]
    exact Complex.continuous_ofReal.comp (theta_continuous (periods b) hs)
  exact ⟨⟨g,hc⟩, e⟩
end
end PolarHeat
