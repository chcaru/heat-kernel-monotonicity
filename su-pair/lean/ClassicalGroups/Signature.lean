/-
The maximal dimension of a negative subspace from a covering by signed blocks.
-/
import ClassicalGroups.BlockOrbit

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
open Module (finrank)

variable {A B C : Submodule ℝ (Mat n)} {p : Profile n}


def Profile.negativeDims (p : Profile n) (X : Mat n) :=
  {d | ∃ A : Submodule ℝ (Mat n), d = finrank ℝ A ∧
    ∀ Y ∈ A, Tangent Y ∧ (Y ≠ 0 → p.form X Y Y < 0)}

def Profile.nullSpace (p : Profile n) (X : Mat n) : Submodule ℝ (Mat n) where
  carrier := {Y | p.Radical X Y}
  zero_mem' := ⟨(directions n).zero_mem,fun _ _ => by simp⟩
  add_mem' := fun h g => ⟨(directions n).add_mem h.1 g.1,
    fun Z hz => by rw [map_add,_root_.add_apply,h.2 Z hz,g.2 Z hz,add_zero]⟩
  smul_mem' := fun r _ h => ⟨(directions n).smul_mem r h.1,
    fun Z hz => by rw [map_smul,_root_.smul_apply,h.2 Z hz,smul_zero]⟩

theorem Definite.positive (h : Definite p X B r) (hr : 0 < r)
    (hy : Y ∈ B) (he : Y ≠ 0) : 0 < p.form X Y Y :=
  pos_of_mul_pos_right ((h Y hy).2 he) hr.le

theorem Definite.negative (h : Definite p X A r) (hr : r < 0)
    (hy : Y ∈ A) (he : Y ≠ 0) : p.form X Y Y < 0 := by
  by_contra! hh
  exact ((h Y hy).2 he).not_ge (mul_nonpos_of_nonpos_of_nonneg hr.le hh)

theorem Definite.dim (h : Definite p X A r) (hr : r < 0) :
    finrank ℝ A ∈ p.negativeDims X :=
  ⟨A,rfl,fun _ hy => ⟨(h _ hy).1,h.negative hr hy⟩⟩

theorem Definite.nonneg (h : Definite p X B r) (hr : 0 < r)
    (hy : Y ∈ B ⊔ p.nullSpace X) : 0 ≤ p.form X Y Y := by
  obtain ⟨V,hv,W,hw,rfl⟩ := Submodule.mem_sup.mp hy
  change p.Radical X W at hw
  have hx := (h V hv).1
  rw [map_add (p.form X),_root_.add_apply,hw.2 _ ((directions n).add_mem hx hw.1),add_zero,
    map_add,p.symm X V W,hw.2 V hx,add_zero]
  by_cases hv' : V = 0
  · simp [hv']
  exact (h.positive hr hv hv').le


theorem max_dim (ha : finrank ℝ A ∈ p.negativeDims X)
    (hc : ∀ Z ∈ C, 0 ≤ p.form X Z Z) (he : directions n ≤ A ⊔ C) :
    IsGreatest (p.negativeDims X) (finrank ℝ A) := by
  refine ⟨ha,?_⟩
  rintro d ⟨B,rfl,hb⟩
  have h : Disjoint B C := by
    apply Submodule.disjoint_def.mpr
    intro Y hy hz
    exact by_contra fun hn => ((hb Y hy).2 hn).not_ge (hc Y hz)
  have hh : B ⊔ C ≤ A ⊔ C :=
    sup_le (le_trans (show B ≤ directions n from fun Y hy => (hb _ hy).1) he) le_sup_right
  have hi := Submodule.finrank_mono hh
  rw [add_rank h] at hi
  have hj := Submodule.finrank_sup_add_finrank_inf_eq A C
  omega

def Covers (A B : Submodule ℝ (Mat n)) (S : Finset (Fin n)) : Prop :=
  ∀ Y, Tangent Y → ∃ V ∈ A, ∃ W ∈ B, ∃ Z, Tangent Z ∧ Off S Z ∧ Y = V + W + Z

theorem Covers.index (h : Covers A B S)
    (ha : ∃ r < 0, Definite p X A r) (hb : ∃ r > 0, Definite p X B r)
    (hc : ∀ Y, Tangent Y → Off S Y → p.Radical X Y) :
    IsGreatest (p.negativeDims X) (finrank ℝ A) := by
  obtain ⟨r,hr,ha⟩ := ha
  obtain ⟨t,ht,hb⟩ := hb
  apply max_dim (ha.dim hr) (C := B ⊔ p.nullSpace X) (fun _ => hb.nonneg ht)
  intro Y hy
  obtain ⟨V,hv,W,hw,Z,hz,ho,rfl⟩ := h Y hy
  rw [add_assoc]
  exact Submodule.add_mem_sup hv (Submodule.add_mem_sup hw (hc _ hz ho))


theorem Covers.rad (h : Covers A B S)
    (ha : ∃ r < 0, Definite p X A r) (hb : ∃ r > 0, Definite p X B r)
    (hc : ∀ Y, Tangent Y → Off S Y → p.Radical X Y)
    (hy : p.Radical X Y) : Off S Y := by
  obtain ⟨r,hr,ha⟩ := ha
  obtain ⟨t,ht,hb⟩ := hb
  obtain ⟨V,hv,W,hw,Z,hz,ho,rfl⟩ := h Y hy.1
  have hx : Tangent (V-W) := (directions n).sub_mem (ha V hv).1 (hb W hw).1
  have he := hy.2 (V-W) hx
  simp only [map_add,_root_.add_apply,(hc _ hz ho).2 _ (ha V hv).1,(hc _ hz ho).2 _ (hb W hw).1,
    add_zero,map_sub,p.symm X W V] at he
  have heq : p.form X V V = p.form X W W := by linarith
  have hn : 0 ≤ p.form X W W := hb.nonneg ht (Submodule.mem_sup_left hw)
  have hV : V = 0 := by
    by_contra he
    exact (ha.negative hr hv he).not_ge (heq ▸ hn)
  have hW : W = 0 := by
    by_contra he
    have hp := hb.positive ht hw he
    rw [← heq,hV,map_zero] at hp
    simp at hp
  rwa [hV,hW,zero_add,zero_add]
end
end HeatKernel.FirstFoot.Branches
