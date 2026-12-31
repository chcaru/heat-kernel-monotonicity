/-
Every point of the simplex is nearest. The reflecting group preserves each whole segment and the enlarged symmetry group contains the Weyl group.
-/
import PolarHeat.PanelOrbit
import PolarHeat.NormalizeFrame
import PolarHeat.SignedCorootsSet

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

theorem weyl_le (g : CentralForm R L) (hw : Weyl R) (hn : Natural R n) :
    group R ≤ symmetries R L n := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  have hi : reflect (R i).a * reflect (R i).a = 1 := by
    ext y
    exact (Mirror.mk (R i).a 0).invol y
  exact ClassicalType.mass_extra g.toSimple hn (hw i) hi (fun _ hz => reflect_period g i hz)

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

theorem exact_fold (p : PanelTests b L R) (h : Simple R) (hn : Natural R n) :
    InCell L x ↔ ∃ T ∈ reflections b, ∀ t ∈ Set.Icc (0:ℝ) 1, T (t • x) ∈ region (panels b) := by
  constructor
  · intro hx
    obtain ⟨T,ht,he⟩ := fold p h hn hx
    have hz : (0 : V) ∈ region (panels b) := by
      simp [region,panels,Mirror.Holds,Mirror.cut]
      linarith [sq_nonneg ‖b 0‖]
    exact ⟨T,ht,fun t ht => by rw [map_smul]; exact region_ray he hz ht⟩
  rintro ⟨T,ht,he⟩
  have hx : T x ∈ region (panels b) := by simpa using he 1 ⟨zero_le_one,le_rfl⟩
  have hd : Extra R L n T := generated p h hn ht
  obtain ⟨c,hc,-⟩ := Chamber.normalize_frame p.frame p.span
  rw [← hc] at hx p
  rw [cell_dist,← hd.length x,cell_dist.mp (Chamber.simplex_nearest p ((c.simplex_iff _).mpr hx)),
    T.norm_map]
end
end PolarHeat.Enlarged
