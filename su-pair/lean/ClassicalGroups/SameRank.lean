/-
Permutations of equal-size subsets give the same local critical branch.
-/
import ClassicalGroups.OrbitIndex

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


theorem matchSets (h : S.card = T.card) :
    ∃ p : Sn n, ∀ i, p i ∈ T ↔ i ∈ S := by
  let e : {i // i ∈ S} ≃ {i // i ∈ T} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype,fun i => ⟨fun hi => ?_,e.extendSubtype_mem i⟩⟩
  by_contra hn
  rw [e.extendSubtype_apply_of_not_mem i hn] at hi
  exact (e.toCompl ⟨i,hn⟩).property hi

theorem P_orbit (h : S.card = T.card) : P S ∈ Orbit (P T) := by
  obtain ⟨p,hp⟩ := matchSets h
  let V : unitary (Mat n) := ⟨_,Weyl.perm_unitary p⟩
  refine ⟨V,(ad_iff _ _ _).mpr ?_⟩
  change _ * p.permMatrix ℂ = p.permMatrix ℂ * _
  rw [Equiv.Perm.permMatrix,PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul]
  ext j k
  simp only [Matrix.submatrix_apply,id_eq,P,Matrix.diagonal_apply,← Equiv.apply_eq_iff_eq_symm_apply]
  by_cases he : p j=k
  · subst k; simp [hp]
  simp [he]

theorem axis_orbit (h : S.card = T.card) (r : ℝ) : r • axis S ∈ Orbit (r • axis T) := by
  obtain ⟨U,hu⟩ := P_orbit h
  refine ⟨U,?_⟩
  rw [map_smul,axis_formula,axis_formula,ad_C,map_sub,ad_C,ad_one,hu,h]

theorem critical_same (F : Family n) (h : S.card = T.card) (s r : ℝ) :
    F.Critical (atBlock S s r) → F.Critical (atBlock T s r) := by
  obtain ⟨p,hp⟩ := matchSets h
  have he : atBlock T s r = perm p (atBlock S s r) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [perm,atBlock,origin]
    obtain ⟨j,rfl⟩ := p.surjective i
    simp [block_val,perm,hp]
  intro hc i
  obtain ⟨j,rfl⟩ := p.surjective i
  rw [he,F.G_perm,hc j]

theorem same_law (L : Law F S) (M : Law F T) (h : S.card = T.card) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → L.r s = M.r s ∧ sheet L s = sheet M s := by
  filter_upwards [L.critical,M.roots,Metric.tendsto_nhds.mp L.vanishes _ M.pos] with s hs hm hz
  rw [Real.dist_eq,sub_zero] at hz
  intro ha
  have he : balanced S = balanced T := by rw [balanced,balanced,h]
  have hr := ((hm (L.r s) hz.le).mp ⟨he ▸ (hs ha).1,critical_same F h _ _ (hs ha).2⟩).2
  exact ⟨hr,by rw [sheet,sheet,hr];exact orbit_eq (axis_orbit h _)⟩
end
end HeatKernel.FirstFoot.Branches
