/-
Isolation of the central orbits and the local equations for stationarity.
-/
import ClassicalGroups.SaddleIndex

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

theorem center_not_involution {j : ℤ} (hj : j=1 ∨ j= -1) : center j * center j ≠ 1 := by
  intro h
  have he : (center j).val * (center j).val = 1 := congrArg Subtype.val h
  rw [center,Transitions.scalar_eq,smul_mul_assoc,one_mul,smul_smul] at he
  have h1 := congrArg (fun M : Mat 3 => M 0 0) he
  have h2 : Turns.phase ((j:ℝ)/3) * Turns.phase ((j:ℝ)/3) = 1 := by
    simpa [Transitions.root] using h1
  have h3 : Turns.phase ((j:ℝ)/3+j/3) = Turns.phase 0 := by
    unfold Turns.phase at *
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,h2]
    simp
  obtain ⟨k,hk⟩ := same_phase.mp h3
  have h4 : 2*j = 3*k := by
    have : (2:ℝ)*j = 3*k := by linarith
    exact_mod_cast this
  omega

theorem disjoint (hp : minimumSet P) : P*P ≠ 1 := by
  rcases hp with rfl|rfl
  exact center_not_involution (.inl rfl)
  exact center_not_involution (.inr rfl)

theorem loci (ht : 0 < t) (P : SU 3) :
    stationary t P ↔ P*P=1 ∨ minimumSet P := by
  constructor
  · intro h
    rcases (critical ht P).mp h with rfl|h|h
    · exact .inl (one_mul _)
    · exact .inr h
    · exact .inl (orbit_square h)
  rintro (h|h)
  · exact at_involution ht h
  exact (critical ht _).mpr (.inr (.inl h))

theorem close_square (ht : 0 < t) (hp : P*P=1) :
    ∀ᶠ Q : SU 3 in 𝓝 P, stationary t Q ↔ Q*Q=1 := by
  have he : IsClosed {Q | minimumSet Q} := by
    exact isClosed_singleton.union isClosed_singleton
  filter_upwards [he.isOpen_compl.mem_nhds
    (show P ∈ {Q | minimumSet Q}ᶜ from fun h => disjoint h hp)] with Q hq
  exact (loci ht Q).trans (or_iff_left hq)

theorem close_center (ht : 0 < t) (hp : minimumSet P) :
    ∀ᶠ Q : SU 3 in 𝓝 P, stationary t Q ↔ Q=P := by
  have hc : Continuous (fun Q : SU 3 => Q*Q) := continuous_id.mul continuous_id
  have h1 : ∀ᶠ Q : SU 3 in 𝓝 P, Q*Q ≠ 1 := hc.continuousAt.eventually (eventually_ne_nhds (disjoint hp))
  have hn (Q : SU 3) : ∀ᶠ R in 𝓝 P, R = Q → R = P := by
    by_cases h : P=Q
    · subst Q; exact Eventually.of_forall fun _ h => h
    exact (eventually_ne_nhds h).mono fun _ h e => (h e).elim
  filter_upwards [h1,hn (center 1),hn (center (-1))] with Q h h2 h3
  rw [loci ht,or_iff_right h]
  exact ⟨fun hh => hh.elim h2 h3,fun he => he.symm ▸ hp⟩

theorem pole_negative (ht : 0 < t) (hx : Tangent X) (hn : X ≠ 0) : H t 1 X X < 0 := by
  rw [H,← Winding.scalar_zero (0:Fin 3),scalar_hessian (by decide) _ _ ht hx,
    MetricHeat.pairing_self hx]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (pole_deriv (by decide) _ ht) (by norm_num)) ((speedSq_nonneg X).lt_of_ne
    fun h => hn (MetricHeat.speed_zero h.symm))

theorem radical_zero (t : ℝ) (P : SU 3) : radical t P 0 :=
  ⟨(MetricHeat.directions 3).zero_mem,by simp⟩

theorem minimum_radical (ht : 0 < t) (hp : minimumSet P) :
    radical t P X ↔ X=0 := by
  refine ⟨fun h => by_contra fun hn => ?_,fun h => h.symm ▸ radical_zero _ _⟩
  exact (center_positive ht hp h.1 hn).ne' (h.2 _ h.1)

theorem square_radical (ht : 0 < t) (hp : P*P=1) (hx : Tangent X) :
    radical t P X ↔ off P X := by
  rcases (critical ht P).mp (at_involution ht hp) with rfl|h|h
  · have he : off (1:SU 3) X ↔ X=0 := by
      change X * 1 = 1 * -X ↔ _
      rw [mul_one,one_mul]
      constructor
      · intro h
        have h1 : (2:ℝ) • X = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero,h.symm]
        exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
      intro h; simp [h]
    rw [he]
    exact ⟨fun hr => by_contra fun hn => (pole_negative ht hx hn).ne (hr.2 _ hx),
      fun h => h.symm ▸ radical_zero _ _⟩
  · exact (disjoint h hp).elim
  exact orbit_radical ht h hx
end
end HeatKernel.FirstFoot.Triangle
