/-
A period basis has only finitely many possible images under the generated reflections.
-/
import PolarHeat.WeylAction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

lemma reflect_period (p : CentralForm R L) (i : ι) (hx : x ∈ L) :
    reflect (R i).a x ∈ L := by
  obtain ⟨m,hm⟩ := p.upper i x hx
  have he : reflect (R i).a x = x - m • corootOf (R i).a := by
    rw [reflect_eq,height_eq,← Int.cast_smul_eq_zsmul ℝ,← hm,corootOf,smul_smul,
      real_inner_comm x]
    congr 2
    ring
  rw [he]
  exact L.sub_mem hx (L.smul_mem m (coroot_le.mp p.lower i))

namespace group

lemma period (g : group R) (p : CentralForm R L) (hx : x ∈ L) : g.val x ∈ L :=
  generate (P := fun T => T x ∈ L) hx (fun i _ _ => reflect_period p i) g.property

theorem finite [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (p : CentralForm R L) : Finite (group R) := by
  obtain ⟨d,b,hb⟩ := basis_of_periods L
  let S (i : Fin d) := Metric.closedBall (0:V) ‖b i‖ ∩ (L : Set V)
  haveI : ∀ i, Finite (S i) := fun _ => (finite_period_ball L 0 _).to_subtype
  have h (i : Fin d) : b i ∈ L := by
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  let f (g : group R) (i : Fin d) : S i :=
    ⟨g.val (b i),by simp [Metric.mem_closedBall],period g p (h i)⟩
  apply Finite.of_injective f
  intro g k e
  have he : g.val.toLinearEquiv.toLinearMap = k.val.toLinearEquiv.toLinearMap :=
    b.ext fun i => congrArg Subtype.val (congrFun e i)
  exact Subtype.ext (LinearIsometryEquiv.ext (fun x => LinearMap.congr_fun he x))

end group

end
end PolarHeat.Harmonic
