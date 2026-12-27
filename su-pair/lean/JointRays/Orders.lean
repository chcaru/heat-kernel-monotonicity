/-
The same wedge works simultaneously for all admissible increasing
reweightings of one reference measure, in particular for all Mellin
orders above an arbitrary real lower bound.
-/
import JointRays.Uniform
import JointRays.RealOrder

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {ι : Type} {m : ι → Measure ℝ} {β : ℝ}

theorem tilt_strip (hd : 2 ≤ d) (hν : Admissible (d+2) ν)
    (hm : ∀ i, Admissible (d+2) (m i)) (ht : ∀ i, Tilt ν (m i)) :
    ∃ b : ℝ, 0 < b ∧ Terminal d (fun i => mixture (m i)) (fun i => mass (d+2) b (m i)) := by
  obtain ⟨b,hb,h⟩ := controlled hd
  obtain ⟨a,ha,he⟩ := (Eventually.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))
    (eventually_balanced hν hb)).exists
  exact ⟨b,hb,joint_strip hd ha hb two_pos (h _ le_rfl) hm
    (fun i => (ht i).retains hν (hm i) hb ha he)⟩

theorem all_shifts (hd : 2 ≤ d) (hν : Admissible (d+2) ν)
    {ρ : ι → ℝ → ℝ} (hi : ∀ i, Centering (d+2) (m i) (ρ i)) (ht : ∀ i, Tilt ν (m i)) :
    ∃ b : ℝ, 0 < b ∧ Terminal d (fun i => renormalized (m i) (ρ i))
      (fun i => mass (d+2) b (m i)) := by
  obtain ⟨b,hb,he⟩ := tilt_strip hd hν (fun i => (hi i).1) ht
  have hh := affine (G := fun i => renormalized (m i) (ρ i)) he
    (fun i => mass_pos (hi i).1 hb) (fun _ => zero_lt_one)
    (fun i => ⟨_,fun _ hx => by rw [one_mul]; exact ((hi i).formula (by omega) hx).2⟩)
  exact ⟨b,hb,by simpa only [one_mul] using hh⟩

theorem order_strip (hd : 2 ≤ d) (α : ℝ) :
    ∃ b : ℝ, 0 < b ∧ Terminal d (fun i : Set.Ici α => orderKernel i.val)
      (fun i => mass (d+2) b (powerLaw i.val)) :=
  tilt_strip (m := fun i : Set.Ici α => powerLaw i.val) hd (all_orders (by omega) α)
    (fun _ => all_orders (by omega) _) (fun i => shift i.property)

def factorMass (n : ℕ) (b β : ℝ) := (Gamma β)⁻¹ * mass n b (powerLaw β)

theorem factorMass_pos (hn : 2 ≤ n) (hb : 0 < b) (hβ : 0 < β) : 0 < factorMass n b β :=
  mul_pos (inv_pos.mpr (Gamma_pos_of_pos hβ)) (mass_pos (all_orders hn _) hb)

theorem positive_strip (hd : 2 ≤ d) :
    ∃ b : ℝ, 0 < b ∧ Terminal d (fun i : Set.Ioi (0:ℝ) => potential i.val)
      (fun i => factorMass (d+2) b i.val) := by
  have hn : 2 ≤ d+2 := by omega
  obtain ⟨b,hb,he⟩ := tilt_strip (m := fun i : Set.Ioi (0:ℝ) => powerLaw i.val) hd
    (all_orders hn 0) (fun _ => all_orders hn _) (fun i => shift (Set.mem_Ioi.mp i.property).le)
  refine ⟨b,hb,affine he (fun _ => mass_pos (all_orders hn _) hb)
    (fun i => inv_pos.mpr (Gamma_pos_of_pos (Set.mem_Ioi.mp i.property))) (fun i => ?_)⟩
  refine ⟨-((Gamma i.val)⁻¹ * ∫ t, 1 - offset 1 t ∂powerLaw i.val),fun _ hx => ?_⟩
  exact (potential_eq hn i.property hx).trans (sub_eq_add_neg _ _)

end
end HeatKernel.FirstFoot.JointRays
