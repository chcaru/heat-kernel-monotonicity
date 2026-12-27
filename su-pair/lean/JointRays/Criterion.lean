/-
A nonempty order set has one rising interval exactly when
it is bounded below. Necessity only uses one fixed pair of
positive unequal distances and weak comparison.
-/
import JointRays.Simultaneous
import JointRays.Negative

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {B : Fin d → Mat n} {x : SU n} {E : Set ℝ}

def RisingOrders (h : Axes B) (x : SU n) (E : Set ℝ) : Prop :=
  ∃ (γ : ℝ → SU n) (R : ℝ), γ 0 = x ∧ h.Segment γ R ∧
    ∃ b ∈ Set.Ioo (0:ℝ) R, ∀ β ∈ E,
      StrictMonoOn (fun r => orderKernel β (x⁻¹*γ r)) (Set.Icc b R)

theorem RisingOrders.pair {h : Axes B} (hh : RisingOrders h x E) : Opposite h x E := by
  obtain ⟨γ,R,h0,hγ,r,hr,hm⟩ := hh
  have hi : UnitInterval h R γ := hγ.2
  have h₁ := hi.dist le_rfl hr.1.le hr.2.le
  have h₂ := hi.dist le_rfl (hr.1.trans hr.2).le le_rfl
  rw [h0,sub_zero] at h₁ h₂
  refine ⟨γ r,γ R,h₁.symm ▸ hr.1,h₁.trans_lt (hr.2.trans_eq h₂.symm),fun β hβ => ?_⟩
  exact (hm β hβ (Set.left_mem_Icc.mpr hr.2.le) (Set.right_mem_Icc.mpr hr.2.le) hr.2).le

theorem half_order (hn : 4 ≤ n) (h : Axes B) (α : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Together h (fun i : Set.Ici α => orderKernel i.val)
      (fun i => mass n b (powerLaw i.val)) := by
  generalize he : n = k at *
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  obtain ⟨b,hb,hs⟩ := order_strip (show 2 ≤ j by omega) α
  exact ⟨b,hb,simultaneous h hs (fun i => mass_pos (all_orders (by omega) _) hb)⟩

theorem all_positive (hn : 4 ≤ n) (h : Axes B) :
    ∃ b : ℝ, 0 < b ∧ Together h (fun i : Set.Ioi (0:ℝ) => potential i.val)
      (fun i => factorMass n b i.val) := by
  generalize he : n = k at *
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  obtain ⟨b,hb,hs⟩ := positive_strip (show 2 ≤ j by omega)
  exact ⟨b,hb,simultaneous h hs (fun i => factorMass_pos (by omega) hb i.property)⟩

theorem sufficient_lower (hn : 4 ≤ n) (h : Axes B) (x : SU n) (he : BddBelow E) :
    RisingOrders h x E := by
  obtain ⟨α,hα⟩ := he
  obtain ⟨_,_,X,hX,_,_,_,r,hr,_,_,hh⟩ := half_order hn h α
  obtain ⟨h0,hγ,_,hm⟩ := hh x
  exact ⟨_,_,h0,hγ,r,hr,fun β hβ => (hm ⟨β,hα hβ⟩).2⟩

theorem order_criterion (hn : 4 ≤ n) (h : Axes B) (x : SU n) (E : Set ℝ) :
    (RisingOrders h x E ↔ BddBelow E) ∧ (Opposite h x E ↔ BddBelow E) :=
  ⟨⟨fun hh => necessary_lower (by omega) h x hh.pair,sufficient_lower hn h x⟩,
    ⟨necessary_lower (by omega) h x,fun hh => (sufficient_lower hn h x hh).pair⟩⟩

end
end HeatKernel.FirstFoot.JointRays
