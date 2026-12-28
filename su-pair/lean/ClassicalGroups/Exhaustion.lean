/-
A single group neighborhood and one time interval for the complete critical locus.
-/
import ClassicalGroups.Bundles

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}

open MetricHeat

variable {g a : SU n}

variable {τ : ℝ}


theorem enumerate (h : Turning (heat b τ)) (ht : 0 < τ) (L : ListOf (heat b τ)) :
    ∀ᶠ z : ℝ × SU n in 𝓝 (τ,scalar b 1), Critical z.1 z.2 ↔ z.2 = scalar b 1 ∨
      ∃ k, allowed n k τ z.1 ∧ z.2 ∈ bundle b τ L k z.1 := by
  have hu : ∀ᶠ s in 𝓝 0, ∀ S, ∀ hs : Small S,
      ∀ X ∈ sheet (L S hs) s, NormalCoords b X := by
    simp only [Filter.eventually_all]
    exact fun _ _ => sheet_coords _ _
  have ht' := continuous_fst.tendsto (τ,scalar b 1)
  have hg' := continuous_snd.tendsto (τ,scalar b 1)
  have he : Tendsto (fun z : ℝ × SU n => (shiftTime τ z.1,pull b z.2.val))
      (𝓝 (τ,scalar b 1)) (𝓝 (0:ℝ × Mat n)) :=
    ((shift_limit ht).comp ht').prodMk_nhds ((pull_cont b).comp hg')
  filter_upwards [he.eventually (matrix_list h L),hg'.eventually (critical_pull b),
    ht'.eventually (lt_mem_nhds ht),((shift_limit ht).comp ht').eventually hu]
    with z ha hh hp hc
  obtain ⟨t,g⟩ := z
  have hd := hh.2.2 τ (shiftTime τ t)
  rw [time_shift _ hp] at hd
  have hg : pull b g.val = 0 ↔ g = scalar b 1 := by
    refine ⟨fun hg => Subtype.ext ?_,fun hg => by rw [hg,pull_base]⟩
    exact hh.1.symm.trans ((congrArg _ hg).trans (push_zero b))
  refine Iff.trans (hd.trans ha) ?_
  change Listed _ (shiftTime τ t) (pull b g.val) ↔ _
  rw [Listed,hg]
  refine or_congr_right ⟨?_,?_⟩
  · rintro ⟨S,hs,ht',hx⟩
    exact ⟨S.card,(allowed_iff hp ht hs).mpr ht',S,hs,rfl,
      (members_iff (hc _ hs) hh.1).mpr hx⟩
  rintro ⟨_,ha,S,hs,rfl,hg⟩
  exact ⟨S,hs,(allowed_iff hp ht hs).mp ha,(members_iff (hc _ hs) hh.1).mp hg⟩


/-- Uniform in time and space. “Allowed” means exactly k = 1,...,⌊n/2⌋ before
the crossing and k = 1,...,⌊(n-1)/2⌋ afterwards. At the crossing it is empty. -/
def Classification (b : Fin n) (τ : ℝ) : Prop :=
  ∃ V ∈ 𝓝 (scalar b 1), ∃ C : ℕ → ℝ → Set (SU n),
    (∀ᶠ t in 𝓝 τ,
      (∀ g ∈ V, Critical t g ↔ g = scalar b 1 ∨ ∃ k, allowed n k τ t ∧ g ∈ C k t) ∧
      (∀ k, allowed n k τ t → C k t ⊆ V ∧ ClassData b τ t k (C k t)) ∧
      (∀ k l, allowed n k τ t → allowed n l τ t → k ≠ l → Disjoint (C k t) (C l t))) ∧
    ∀ k : ℕ, 0 < k ∧ 2*k ≤ n →
      ∃ f : ℝ → ℝ, ∃ c > 0, Tendsto f (𝓝 τ) (𝓝 c) ∧ ∀ᶠ t in 𝓝 τ,
        allowed n k τ t → ∀ g ∈ C k t, MatrixHeat.distance (scalar b 1) g =
          (if 2*k = n then √(τ-t) else |t-τ|) * f t

theorem classify (ht : 0 < τ) (h : Turning (heat b τ)) : Classification b τ := by
  let L := catalog h
  have hh := enumerate h ht L
  rw [nhds_prod_eq,Filter.eventually_prod_iff] at hh
  obtain ⟨_,he,v,hv,ha⟩ := hh
  let V := {g | v g}
  refine ⟨V,hv,bundle b τ L,?_,fun _ hd => bundle_power b ht L hd⟩
  filter_upwards [he,bundle_data h ht L V hv,bundle_disjoint b ht L] with t ht hc hd
  exact ⟨fun g hg => ha ht hg,hc,hd⟩

theorem isolated_group (h : Classification b τ) :
    ∀ᶠ g in 𝓝 (scalar b 1), Critical τ g ↔ g = scalar b 1 := by
  obtain ⟨V,hv,_,hh,_⟩ := h
  filter_upwards [hv] with g hg
  simpa [allowed] using hh.self_of_nhds.1 g hg


/-- Local bifurcation theorem for every sufficiently large degree m+1.
No numerical cutoff in the degree is implicit in this statement. -/
theorem local_orbits :
    ∀ᶠ m : ℕ in atTop, ∃ τ > 0, τ < 3*π^2/↑(m+1:ℕ)^2 ∧
    (∀ t : ℝ, 0 < t → (deriv (fun u => Weyl.density u (EdgeJets.center m)) t = 0 ↔ t=τ)) ∧
    (∀ᶠ g in 𝓝 (EdgeJets.center m), Critical τ g ↔ g = EdgeJets.center m) ∧
    Classification (0 : Fin (m+1)) τ := by
  filter_upwards [EdgeJets.at_peak,selected_turn,
    (tendsto_add_atTop_nat 1).eventually ShortTime.decreasing] with m hp hh hd
  have ht := ShortTime.flip_pos hp.pos
  have hc := classify ht hh
  refine ⟨_,ht,hp.time_lt,?_,isolated_group hc,hc⟩
  intro t ht
  refine ⟨fun h => ?_,fun e => by rw [e];exact (hp.critical 0).1⟩
  rcases lt_trichotomy t (π^2/EdgeJets.selected m) with ha|ha|ha
  · exact False.elim ((hp.rising 0 ht ha).ne' h)
  · exact ha
  exact False.elim ((hd 0 _ hp _ ha).ne h)
end
end HeatKernel.FirstFoot.Branches
