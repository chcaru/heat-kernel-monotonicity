/-
Algebraic data of an orthogonal matrix group at a symmetric pole with a specified invariant tangent metric.
-/
import PolarHeat.IsometryAdjoints

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

/-- Matrix data at a pole. The metric on the odd space need only be
invariant under the stabilizer. Its relation to the ambient Euclidean
metric is given by the evaluation map v ↦ P v o. -/
structure SymmetricPair (T H : Type) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] where
  G : Set (H →L[ℝ] H)
  compact : IsCompact G
  unitary : ∀ {U}, U ∈ G → U * star U = 1 ∧ star U * U = 1
  one : 1 ∈ G
  mul : ∀ {U V}, U ∈ G → V ∈ G → U * V ∈ G
  inv : ∀ {U}, U ∈ G → star U ∈ G
  g : Submodule ℝ (H →L[ℝ] H)
  skew : ∀ {A}, A ∈ g → ∀ u v, ⟪u,A v⟫ + ⟪A u,v⟫ = 0
  bracket : ∀ {A B}, A ∈ g → B ∈ g → A*B - B*A ∈ g
  stable : ∀ {U A}, U ∈ G → A ∈ g → U*A*star U ∈ g
  path : ∀ {A}, A ∈ g → ∀ t, flow A t ∈ G
  o : H
  S : H →L[ℝ] H
  symmetry : S ∈ G
  fix : S o = o
  involution : S*S = 1
  natural : ∀ {U}, U ∈ G → U o = o → Commute U S
  even : ∀ {A}, A ∈ g → (A o = 0 ↔ Commute A S)
  P : T →L[ℝ] (H →L[ℝ] H)
  mem : ∀ v, P v ∈ g
  anti : ∀ v, S * P v = -(P v * S)
  odd : ∀ {A}, A ∈ g → S*A = -(A*S) → ∃ v, P v = A
  faithful : Function.Injective (fun v => P v o)
  metric : ∀ {U}, U ∈ G → U o = o → ∀ v w, U (P v o) = P w o → ‖w‖ = ‖v‖

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

def K : Set (H →L[ℝ] H) := {U | U ∈ M.G ∧ U M.o = M.o}

def k : Submodule ℝ (H →L[ℝ] H) where
  carrier := {A | A ∈ M.g ∧ A M.o = 0}
  add_mem' := by
    rintro A B ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨M.g.add_mem ha hb,by simp [ha',hb']⟩
  zero_mem' := ⟨M.g.zero_mem,rfl⟩
  smul_mem' := by
    rintro t A ⟨ha,ha'⟩
    exact ⟨M.g.smul_mem _ ha,by simp [ha']⟩

theorem inj : Function.Injective M.P := fun _ _ e =>
  M.faithful (DFunLike.congr_fun e _)

end SymmetricPair
end
end PolarHeat
