/-
The panel subgroup contains all four coordinate reflections and all signed-pair reflections.
-/
import PolarHeat.FourGeneratingWalls

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

variable {D : Subgroup (V ≃ₗᵢ[ℝ] V)} {w : Mirror V} {A B C Z : V}

open Four ClassicalType

lemma basic.signs (p : basic D A B C Z) (h : Quad r A B C Z) :
    Has D A ∧ Has D B ∧ Has D C ∧ Has D Z := by
  obtain ⟨a,z,bc,cz,_⟩ := p
  have c := z.apply cz.reversed (exchanges (h.hz.trans h.hw.symm))
  exact ⟨a,c.apply bc.reversed (exchanges (h.hw.trans h.hv.symm)),c,z⟩

theorem basic.short (p : basic D A B C Z) (h : Quad r A B C Z) :
    Four.short A B C Z (RootTest.miss (Has D)) = 0 := by
  obtain ⟨_,b,c,z⟩ := p.signs h
  obtain ⟨_,_,bc,cz,u⟩ := p
  have ab := (cz.plus z h.wz).apply u (crosses h)
  have ac := ab.next bc (h.hv.trans h.hw.symm) h.uv h.uw
  have az := ac.next cz (h.hw.trans h.hz.symm) h.uw h.uz
  have bz := bc.next cz (h.hw.trans h.hz.symm) h.vw h.vz
  unfold Four.short
  rw [(RootTest.pairs ..).mpr ⟨ab,ab.plus b h.uv⟩,
    (RootTest.pairs ..).mpr ⟨ac,ac.plus c h.uw⟩,
    (RootTest.pairs ..).mpr ⟨az,az.plus z h.uz⟩,
    (RootTest.pairs ..).mpr ⟨bc,bc.plus c h.vw⟩,
    (RootTest.pairs ..).mpr ⟨bz,bz.plus z h.vz⟩,
    (RootTest.pairs ..).mpr ⟨cz,cz.plus z h.wz⟩]
  norm_num
end
end PolarHeat.Enlarged
