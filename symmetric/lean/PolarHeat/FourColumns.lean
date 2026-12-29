/-
The four unnormalized ordered directions and their pairings with the dual coordinate vectors.
-/
import PolarHeat.FourLists

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


def Column (A B C D p : V) (a b c d : ℝ) :=
  ⟪A,p⟫ = a ∧ ⟪B,p⟫ = b ∧ ⟪C,p⟫ = c ∧ ⟪D,p⟫ = d

def Columns (A B C D : V) (f : Fin 4 → V) : Prop :=
  Column A B C D (f 0) 1 0 0 0 ∧
  Column A B C D (f 1) 0 1 1 1 ∧
  Column A B C D (f 2) 0 1 1 (-2) ∧
  Column A B C D (f 3) 0 1 (-1) 0

lemma Quad.columns (h : Quad r u v w z) :
    Columns (rescale r u) (rescale r v) (rescale r w) (rescale r z) (axes u v w z) := by
  have hr := h.pos
  have cols :
      Column (rescale r u) (rescale r v) (rescale r w) (rescale r z) u 1 0 0 0 ∧
      Column (rescale r u) (rescale r v) (rescale r w) (rescale r z) v 0 1 0 0 ∧
      Column (rescale r u) (rescale r v) (rescale r w) (rescale r z) w 0 0 1 0 ∧
      Column (rescale r u) (rescale r v) (rescale r w) (rescale r z) z 0 0 0 1 := by
    simp [Column,rescale,real_inner_smul_left,real_inner_comm u v,real_inner_comm u w,
      real_inner_comm u z,real_inner_comm v w,real_inner_comm v z,real_inner_comm w z,
      h.hu,h.hv,h.hw,h.hz,h.uv,h.uw,h.uz,h.vw,h.vz,h.wz,hr.ne']
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,i⟩,⟨j,k,l,m⟩,⟨o,p,q,s⟩⟩ := cols
  rw [Columns,show axes u v w z 2 = v+w-(2:ℝ) • z from rfl,show axes u v w z 3 = v-w from rfl]
  norm_num [Column,axes,inner_sub_right,inner_add_right,real_inner_smul_right,
    a,b,c,d,e,f,g,i,j,k,l,m,o,p,q,s]
end
end PolarHeat.PDE.Four
