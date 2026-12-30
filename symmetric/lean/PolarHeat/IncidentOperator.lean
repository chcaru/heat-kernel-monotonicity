/-
The smooth radial model commutes with the entire incident reflection group.
-/
import PolarHeat.IncidentRoots
import PolarHeat.PulseTrace

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

structure Sym (R : ι → Factor V) (q : V) (F : ℝ × V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  fixed : ∀ i, inc q (R i).a → ∀ s x, F (s,bounce (R i).a x) = F (s,x)

def incident (R : ι → Factor V) (q : V) :=
  univ.filter fun i => inc q (R i).a

lemma mem_inc {i : ι} : i ∈ incident R q ↔ inc q (R i).a := by simp [incident]

variable [FiniteDimensional ℝ V]

def model (R : ι → Factor V) (q : V) (F : ℝ × V → ℝ) (p : ℝ × V) :=
  euclidean (slice F p.1) p.2 + ∑ i ∈ incident R q, (R i).m * normalQuot F (R i).a p

def rationalOp (R : ι → Factor V) (q : V) (f : V → ℝ) (x : V) :=
  euclidean f x + ∑ i ∈ incident R q, (R i).m * fderiv ℝ f x (R i).a / ⟪(R i).a,x⟫

def Free (R : ι → Factor V) (q x : V) : Prop :=
  ∀ i ∈ incident R q, ⟪(R i).a,x⟫ ≠ 0

theorem Sym.eq (h : Sym R q F) (hx : Free R q x) (s : ℝ) :
    model R q F (s,x) = rationalOp R q (slice F s) x := by
  unfold model rationalOp
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← normal_product h.smooth (h.fixed i (mem_inc.mp hi) s) x,
    mul_left_comm,mul_div_cancel_left₀ _ (hx i hi)]

lemma model_smooth (hf : ContDiff ℝ ∞ F) (R : ι → Factor V) (q : V) :
    ContDiff ℝ ∞ (model R q F) := by
  unfold model euclidean
  apply ContDiff.add
  · apply ContDiff.sum
    intro i _
    simp only [← slice_hess hf,Prod.mk.eta]
    exact smoothD (smoothD hf _) _
  exact ContDiff.sum fun i _ => contDiff_const.mul (normal_smooth hf _)

lemma euclidean_move (hf : ContDiff ℝ 2 f) (A : V ≃ₗᵢ[ℝ] V)
    (he : ∀ z, f (A z) = f z) (x : V) :
    euclidean f (A x) = euclidean f x := by
  let e := stdOrthonormalBasis ℝ V
  refine (trace_invariant _ e (e.map A)).trans ?_
  apply sum_congr rfl
  intro i _
  have hh := pull_hessian A hf x (e i) (e i)
  rw [show f ∘ A = f from funext he] at hh
  exact hh.symm

theorem Sym.model_sym (hf : Sym R q F) (h : CentralForm R L) (w : Weyl R) :
    Sym R q (model R q F) := by
  refine ⟨model_smooth hf.smooth _ _,fun i hi s x => ?_⟩
  let A := bounce (R i).a
  obtain ⟨e,he⟩ := h.permutes (w i)
  have hp := bounce_period h hi
  have ha : ∀ z, slice F s (A z) = slice F s z := hf.fixed i hi s
  simp only [model,incident,sum_filter]
  rw [euclidean_move ((slice_smooth hf.smooth s).of_le (by decide)) A ha]
  congr 1
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro j _
  have hm : Matches A (R j) (R (e j)) := he j
  rw [← hm.1]
  by_cases hj : inc q (R j).a
  · rw [if_pos hj,if_pos ((move_inc h hp hm).mpr hj)]
    have hn := normal_move hf.smooth A (hf.fixed i hi s) (R j).a x
    rcases hm.2 with hj|hj
    · rw [hj] at hn
      rw [hn]
    · rw [hj,normal_neg hf.smooth] at hn
      rw [hn]
  rw [if_neg hj,if_neg (mt (move_inc h hp hm).mp hj)]
end
end PolarHeat.Stratum
