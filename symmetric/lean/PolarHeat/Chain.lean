/-
A right simplex, with the first wall affine. Subsequent mirrors
include symmetries which need not come from roots.
-/
import PolarHeat.IntegralSpan

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {n : ℕ} {f : Fin (n+1) → V} {r : ℝ}

def panels (f : Fin (n+1) → V) : Set (Mirror V) :=
  insert ⟨-f 0,-1⟩ (insert ⟨f (Fin.last n),0⟩
    (Set.range fun i : Fin n => ⟨f i.castSucc - f i.succ,0⟩))

omit [InnerProductSpace ℝ V] in
lemma panels_normal : ∀ w ∈ panels f, Normal f w.n := by
  rintro w (rfl|rfl|⟨i,rfl⟩)
  · exact Or.inl ⟨0,Or.inr rfl⟩
  · exact Or.inl ⟨_,Or.inl rfl⟩
  · exact Or.inr ⟨i.castSucc,i.succ,Fin.castSucc_lt_succ.ne,rfl⟩

lemma panels_bounds (h0 : ‖f 0‖ ^ 2 = 2 * r) (x : V) (h : x ∈ region (panels f)) :
    ∀ i, ⟪f i,x⟫ ∈ Set.Icc (0 : ℝ) r := by
  simp [region, panels, Mirror.Holds, Mirror.cut, inner_sub_left, h0] at h
  have ha : Antitone (fun i => ⟪f i,x⟫) := Fin.antitone_iff_succ_le.mpr fun i => by
    linarith [h.2.2 i]
  intro i
  exact ⟨h.2.1.trans (ha (Fin.le_last i)), (ha (Fin.zero_le i)).trans (by dsimp; linarith [h.1])⟩

lemma Frame.panels_interior (h : Frame f) (hr : 0 < r) (h0 : ‖f 0‖ ^ 2 = 2 * r) :
    ∃ c, InteriorPoint (panels f) c := by
  let a := r / ((n : ℝ) + 2)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨c,hc⟩ := h.coordinates fun i => ((n : ℝ) + 1 - i.val) * a
  refine ⟨c, ?_⟩
  simp [InteriorPoint, panels, Mirror.cut, h0, inner_sub_left, hc]
  have he : (n + 2 : ℝ) * a = r := mul_div_cancel₀ _ (by positivity)
  constructor
  · nlinarith
  constructor
  · nlinarith
  intro i
  nlinarith

def Frame.simplex [FiniteDimensional ℝ V] {L : Submodule ℤ V}
    (h : Frame f) (hr : 0 < r) (h0 : ‖f 0‖ ^ 2 = 2 * r)
    (hm : ∀ z ∈ L, z ≠ 0 → 2 * r ≤ ‖z‖ ^ 2)
    (hk : ∑ i, r / ‖f i‖ ^ 2 ≤ 1) (hs : ∀ z ∈ L, z ∈ space f)
    (ht : (Mirror.mk (-f 0) (-1)).Allowed L)
    (hl : (Mirror.mk (f (Fin.last n)) 0).Allowed L)
    (hd : ∀ i : Fin n, (Mirror.mk (f i.castSucc - f i.succ) 0).Allowed L) : Chamber L :=
  h.chamber hr hm hk hs (panels f)
    (((Set.finite_range _).insert _).insert _)
    (by rintro w (rfl|rfl|⟨i,rfl⟩); exact ht; exact hl; exact hd i)
    panels_normal (h.panels_interior hr h0) (panels_bounds h0)
end
end PolarHeat
