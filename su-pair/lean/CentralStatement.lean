/-
Group-theoretic form of the edge statements, with the distinguished
entry first. Physical time is t, inverse time is T = π²/t.
For any solution of the character heat equations, HeatStatement.unique
identifies all the group values with Weyl.density.
-/
import FirstFoot

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns Finset Real SignType

namespace CentralStatement
noncomputable section

variable {m k : ℕ} {t T D a b : ℝ}

theorem point (hm : 0 < m) (j : ℤ) (D : ℝ) :
    let u := (j+D)/(m+1)
    (Central.edge m j D).val = Matrix.diagonal
      (Fin.cons (phase (u-D)) fun _ : Fin m => phase u) ∧
    (Central.edge m j ((j:ℝ)/m)).val = Matrix.diagonal
      (Fin.cons (1:ℂ) fun _ : Fin m => phase ((j:ℝ)/m)) :=
  ⟨Central.diagonal m j D,Central.foot hm j⟩

theorem profile (hm : 0 < m) (j : ℤ) (ht : 0 < t) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    let T := π^2/t
    let A := (Lattice.constant m * Turns.scale (m+1) T)⁻¹
    let K := Weyl.density t (Central.edge m j D)
    0 < A ∧ 0 < K ∧ K = A * (exp (T*(j+D:ℝ)^2/(m+1)) *
      Edge.coeff m T D j / sin (π*D)^m) :=
  ⟨Central.multiplier_pos m ht,Central.density_edge_pos hm j ht hD,
    Central.density_edge m j ht hD⟩

theorem mixed (hm : 0 < m) (j : ℤ) (ht : 0 < t) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    let q := Edge.windingZ hm (show 0 < π^2/t by positivity) hD j
    let F := fun s y => log (Weyl.density s (Central.edge m j y))
    let S := fun s => deriv (F s) D
    HasDerivAt (F t) (S t) D ∧
    HasDerivAt S (2*π^2/t^2 * (m*(j+D)/(m+1) - ∑' i : ℤ, i*q.mass i)) t :=
  ⟨(Central.spatial hm j ht hD).1,Central.mixed hm j ht hD⟩

theorem projection (hk : 0 < k) (hm : k < m) (ht : 0 < t) :
    let q := projectionLaw hk hm (show 0 < π^2/t by positivity)
    let S := fun s => deriv (fun y => log (Weyl.density s (Central.edge m k y))) ((k:ℝ)/m)
    HasDerivAt S (2*π^2/t^2*(k - ∑' i : ℤ, i*q.mass i)) t ∧
      sign (S t) = sign (2*(k:ℝ)-m) ∧ sign (deriv S t) = sign ((m:ℝ)-2*k) :=
  Central.projection hk hm ht

def F (m k : ℕ) (T y : ℝ) :=
  exp (T*m/(m+1)*(y-k/(m:ℝ))^2) * Weyl.density (π^2/T) (Central.edge m k y)

def Q (m k : ℕ) (y : ℝ) :=
  m*(cos (π*y)*π / sin (π*y)) - ((m:ℝ)-k)/y + k/(1-y)

def B (m k : ℕ) (y : ℝ) := y^(m-k)*(1-y)^k / sin (π*y)^m

set_option maxHeartbeats 600000 in
theorem left (hk : 0 < k) (hm : 2*k < m) (ht : 0 < T) (hD : 0 < D ∧ D ≤ (k:ℝ)/m) :
    let S := fun r => deriv (fun y => log (F m k r y)) D
    S T < 0 ∧ deriv S T < 0 ∧ StrictAntiOn (F m k T) (Set.Ioc 0 ((k:ℝ)/m)) ∧
      Set.BijOn S (Set.Ioi 0) (Set.Ioo (-Q m k D) 0) := by
  have hn : 2*k+2 ≤ m+1 := by omega
  obtain ⟨hs,hd,_,hr⟩ := Central.left_segment (n := m+1) (D := D) hk hn ht hD
  exact ⟨hs,hd,Central.left_spatial hk hn ht,hr⟩

set_option maxHeartbeats 600000 in
theorem right (hk : k < m) (hm : m < 2*k) (ht : 0 < T) (hD : (k:ℝ)/m ≤ D ∧ D < 1) :
    let S := fun r => deriv (fun y => log (F m k r y)) D
    0 < S T ∧ 0 < deriv S T ∧ StrictMonoOn (F m k T) (Set.Ico ((k:ℝ)/m) 1) ∧
      Set.BijOn S (Set.Ioi 0) (Set.Ioo 0 (-Q m k D)) := by
  have hn : m+1 ≤ 2*k := by omega
  obtain ⟨hs,hd,_,hr⟩ := Central.right_segment (n := m+1) (D := D) hk hn ht hD
  exact ⟨hs,hd,Central.right_spatial (n := m+1) hk hn ht,hr⟩

theorem left_ratios (hk : 0 < k) (hm : 2*k < m) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ (k:ℝ)/m) :
    let R := fun r => F m k r b / F m k r a
    StrictAntiOn R (Set.Ioi 0) ∧ Set.BijOn R (Set.Ioi 0) (Set.Ioo (B m k b / B m k a) 1) :=
  Central.left_ratios (n := m+1) hk (by omega) ⟨ha,hab.le.trans hb⟩ ⟨ha.trans hab,hb⟩ hab

theorem right_ratios (hk : k < m) (hm : m < 2*k) (ha : (k:ℝ)/m ≤ a) (hab : a < b)
    (hb : b < 1) :
    let R := fun r => F m k r b / F m k r a
    StrictMonoOn R (Set.Ioi 0) ∧ Set.BijOn R (Set.Ioi 0) (Set.Ioo 1 (B m k b / B m k a)) :=
  Central.right_ratios (n := m+1) hk (by omega) ⟨ha,hab.trans hb⟩ ⟨ha.trans hab.le,hb⟩ hab

#print axioms point
#print axioms profile
#print axioms mixed
#print axioms projection
#print axioms left
#print axioms right
#print axioms left_ratios
#print axioms right_ratios

end
end CentralStatement
