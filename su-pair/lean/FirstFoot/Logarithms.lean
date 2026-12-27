/-
A minimum over all traceless skew-Hermitian logarithms of an actual SU(n)
matrix, and uniqueness up to but excluding the terminal wall.
-/
import FirstFoot.UnitaryTurns
import FirstFoot.LatUnique

open Matrix Finset

namespace HeatKernel.FirstFoot.Turns
noncomputable section

open Radial

variable {n : ℕ} {u v : Fin n → ℝ}

theorem matched_shifts (hu : (∑ i, u i) = 0) (hv : (∑ i, v i) = 0)
    (U : unitary (Mat n)) (h : point u * (U : Mat n) = (U : Mat n) * point v) :
    ∃ (p : Equiv.Perm (Fin n)) (k : Fin n → ℤ), (∑ i, k i) = 0 ∧
      v ∘ p = Lattice.move u k := by
  have hU : IsUnit (U : Mat n) := (Unitary.toUnits U).isUnit
  obtain ⟨p,hp⟩ := matched _ hU h
  obtain ⟨k,hk,he⟩ := integral_shifts (v := v ∘ p) hu ((Equiv.sum_comp p v).trans hv) hp
  exact ⟨p,k,hk,funext he⟩

theorem wrap_conjugate (T : ℝ) (hu : (∑ i, u i) = 0) (hv : (∑ i, v i) = 0)
    (U : unitary (Mat n)) (h : point u * (U : Mat n) = (U : Mat n) * point v) :
    Lattice.wrap T u = Lattice.wrap T v := by
  obtain ⟨p,k,hk,he⟩ := matched_shifts hu hv U h
  rw [← Lattice.symmetric T v p,he,Lattice.periodic T u k hk]

theorem norm_perm (u : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :
    normSq (u ∘ p) = normSq u :=
  Equiv.sum_comp p (fun i => (u i)^2)

theorem same_turn (hu : Lattice.unique u) {i j : Fin n}
    (he : phase (u i) = phase (u j)) : u i = u j := by
  let p := Equiv.swap i j
  have hm (l) : phase ((u ∘ p) l) = phase (u l) := by
    by_cases hi : l = i
    · simpa [hi,p] using he.symm
    by_cases hj : l = j
    · simpa [hj,p] using he
    simp [p,Equiv.swap_apply_of_ne_of_ne hi hj]
  obtain ⟨k,hk,h⟩ := integral_shifts hu.1 ((Equiv.sum_comp p u).trans hu.1) hm
  have hz : k = 0 := by
    by_contra hne
    have ht := hu.2 k hk hne
    rw [show Lattice.move u k = u ∘ p from (funext h).symm,norm_perm] at ht
    exact lt_irrefl _ ht
  simpa [p,hz] using h j

theorem intertwine (hu : Lattice.unique u) (p : Equiv.Perm (Fin n)) (hp : v ∘ p = u)
    (U : unitary (Mat n)) (h : point u * (U : Mat n) = (U : Mat n) * point v) :
    (U : Mat n) * generator v * star (U : Mat n) = generator u := by
  have hm : (U : Mat n) * generator v = generator u * (U : Mat n) := by
    ext i j
    rw [generator,generator,mul_diagonal,diagonal_mul]
    by_cases hz : (U : Mat n) i j = 0
    · rw [hz,mul_zero,zero_mul]
    have he := match_entry h hz
    have hq : u (p.symm j) = v j := by
      simpa using (congrFun hp (p.symm j)).symm
    have hc := same_turn hu (i := p.symm j) (j := i) (hq.symm ▸ he)
    rw [hq] at hc
    rw [hc,mul_comm]
  rw [hm,mul_assoc,U.property.2,mul_one]

theorem least_log (hu : minimal u) (X : Mat n) (hx : star X = -X) (ht : X.trace = 0)
    (he : NormedSpace.exp X = point u) : cost (generator u) ≤ cost X := by
  obtain ⟨v,U,hv,rfl,h⟩ := resolve hx ht he
  obtain ⟨p,k,hk,hp⟩ := matched_shifts hu.1 hv U h
  rw [cost_conj,square_cost,square_cost]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change normSq u ≤ normSq v
  rw [← norm_perm v p,hp]
  exact hu.2 k hk

theorem unique_log (hu : Lattice.unique u) (X : Mat n) (hx : star X = -X) (ht : X.trace = 0)
    (he : NormedSpace.exp X = point u) (hc : cost X ≤ cost (generator u)) :
    X = generator u := by
  obtain ⟨v,U,hv,rfl,h⟩ := resolve hx ht he
  obtain ⟨p,k,hk,hp⟩ := matched_shifts hu.1 hv U h
  rw [cost_conj,square_cost,square_cost] at hc
  have hvu : normSq v ≤ normSq u :=
    le_of_mul_le_mul_left hc (sq_pos_of_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have hz : k = 0 := by
    by_contra hne
    rw [← norm_perm v p,hp] at hvu
    exact (hu.2 k hk hne).not_ge hvu
  rw [hz] at hp
  exact intertwine hu p (hp.trans (by funext i; simp [Lattice.move])) U h

theorem minimal_of_unique (hu : Lattice.unique u) : minimal u := by
  refine ⟨hu.1,fun k hk => ?_⟩
  by_cases hz : k = 0
  · simp [hz]
  exact (hu.2 k hk hz).le

theorem log_bound (hu : minimal u) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (X : Mat n)
    (hx : star X = -X) (ht : X.trace = 0)
    (he : NormedSpace.exp X = NormedSpace.exp (s • generator u)) :
    cost (s • generator u) ≤ cost X ∧ (s < 1 → cost X = cost (s • generator u) →
      X = s • generator u) := by
  rw [← generator_smul,exponential] at he
  rw [← generator_smul]
  rcases hs.2.eq_or_lt with rfl | hv
  · rw [one_smul] at he ⊢
    exact ⟨least_log hu X hx ht he,fun h => (lt_irrefl _ h).elim⟩
  have hh := Lattice.unique_inside hu hs.1 hv
  exact ⟨least_log (minimal_of_unique hh) X hx ht he,fun _ h => unique_log hh X hx ht he h.le⟩

end
end HeatKernel.FirstFoot.Turns
