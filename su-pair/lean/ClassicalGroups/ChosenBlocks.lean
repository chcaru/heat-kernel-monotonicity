/-
Selecting the negative normal space before and after the central crossing.
-/
import ClassicalGroups.Signature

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


theorem Covers.swap (h : Covers A B S) : Covers B A S := by
  intro X hx
  obtain ⟨V,hv,W,hw,Z,hz,ho,rfl⟩ := h X hx
  exact ⟨W,hw,V,hv,Z,hz,ho,by rw [add_comm V W]⟩

theorem together (h : X ∈ partSpace T) (a : ℝ) :
    X + a • axis S ∈ enlarged S T := Submodule.add_mem_sup h
      (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)

theorem first_cover (hs : Small S) :
    Covers (enlarged S S) (partSpace Sᶜ) S := by
  intro X hx
  obtain ⟨V,hv,W,hw,a,Z,hz,ho,rfl⟩ := whole hs hx
  exact ⟨_,together hv a,_,hw,_,hz,ho,by rw [add_right_comm V]⟩

theorem second_cover (hs : Small S) :
    Covers (enlarged S Sᶜ) (partSpace S) S := by
  intro X hx
  obtain ⟨V,hv,W,hw,a,Z,hz,ho,rfl⟩ := whole hs hx
  exact ⟨_,together hw a,_,hv,_,hz,ho,by abel⟩

def index (n k : ℕ) (s : ℝ) := if s < 0 then k^2 else (n-k)^2-1

theorem Point.signature (h : Point (heat b t) S s r) :
    ∃ A B : Submodule ℝ (Mat n), Covers A B S ∧
     (∃ d < 0, Definite (centralHeat b t s) (r • axis S) A d) ∧
     (∃ d > 0, Definite (centralHeat b t s) (r • axis S) B d) ∧
     finrank ℝ A = index n S.card s := by
  rcases h.signs with ⟨hs,hr⟩|⟨hs,hr,he⟩|⟨hs,hr⟩
  · exact ⟨_,_,first_cover h.small,⟨_,hr,
      enlarged_form (Or.inl rfl) h.inside h (mul_pos_of_neg_of_neg hs hr)⟩,
      ⟨_,neg_pos.mpr hr,part_form (Or.inr rfl) h.outside⟩,
      by rw [dim_enlarged h.small (Or.inl rfl),index,if_pos hs]⟩
  · refine ⟨_,_,second_cover h.small,⟨_,neg_neg_of_pos hr,
      enlarged_form (Or.inr rfl) h.outside h (mul_pos_of_neg_of_neg hs (neg_neg_of_pos hr))⟩,
      ⟨_,hr,part_form (Or.inl rfl) h.inside⟩,?_⟩
    rw [dim_enlarged h.small (Or.inr rfl),index,if_pos hs,card_compl,Fintype.card_fin,
      show n-S.card = S.card by omega]
  refine ⟨_,_,(first_cover h.small).swap,⟨_,neg_neg_of_pos hr,part_form (Or.inr rfl) h.outside⟩,
    ⟨_,hr,enlarged_form (Or.inl rfl) h.inside h (mul_pos hs hr)⟩,?_⟩
  rw [dim_part h.small.compl_pos,card_compl,Fintype.card_fin,index,if_neg hs.not_gt]


structure Normal (p : Profile n) (X : Mat n) (d : ℕ) : Prop where
  stationary : X ∈ p.locus
  greatest : IsGreatest (p.negativeDims X) d
  orbit : ∀ Y, p.Radical X Y → Velocity (Orbit X) X Y

theorem Normal.exact {d : ℕ} (h : Normal p X d) (Y : Mat n) :
    (p.Radical X Y ↔ Velocity (Orbit X) X Y) ∧ (p.Radical X Y ↔ Velocity p.locus X Y) := by
  have he := p.orbit_sub h.stationary
  exact ⟨⟨h.orbit Y,fun g => p.velocity_null (g.mono he)⟩,
    ⟨fun g => (h.orbit Y g).mono he,p.velocity_null⟩⟩

theorem Point.normal (h : Point (heat b t) S s r) :
    Normal (centralHeat b t s) (r • axis S) (index n S.card s) := by
  obtain ⟨A,B,hc,ha,hb,he⟩ := h.signature
  rw [← he]
  exact ⟨h.locus,hc.index ha hb (fun _ => h.off_null),
    fun _ hy => (hc.rad ha hb (fun _ => h.off_null) hy).velocity hy.1 h.ne⟩
end
end HeatKernel.FirstFoot.Branches
