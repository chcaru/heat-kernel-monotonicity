/-
Every nontrivial binary metric product induces a nontrivial tangent summand.
-/
import PolarHeat.RectangleSummand

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

open SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {q : M.Orbit X} (d : q.Normal)
    {v w : T} {t : ℝ}

theorem nonzero [Nontrivial A] : p.directions d ≠ ⊥ := by
  obtain ⟨a,ha⟩ := exists_ne (p.e q.o).1
  let x := p.e.symm (a,(p.e q.o).2)
  have he : p.e x = (a,(p.e q.o).2) := p.e.apply_symm_apply _
  have hn : x ≠ q.o := fun h => ha ((congrArg Prod.fst he).symm.trans (by rw [h]))
  obtain ⟨γ,hg,h₀,h₁⟩ := q.joined q.o x
  obtain ⟨t,ht,hu,hr⟩ := scale_step d.pos (dist q.o x)
  have h₂ : 2*t ∈ Icc (0:ℝ) 1 := ⟨by positivity,hu⟩
  have hd := hg 0 (left_mem_Icc.mpr zero_le_one) _ h₂
  rw [h₀,h₁,zero_sub,abs_neg,abs_of_nonneg h₂.1] at hd
  have hb := hg.between h₂ (right_mem_Icc.mpr zero_le_one) hu
  rw [h₀,h₁] at hb
  obtain ⟨v,hv,hh⟩ := q.shortest (γ (2*t))
  have hm : v ∈ p.horizontalLogs d :=
    ⟨hh.trans_lt (hd.trans_lt hr),by rw [hv];exact p.between (by rw [he]) hb⟩
  intro hc
  have hz := (Submodule.eq_bot_iff _).mp hc v (Submodule.subset_span hm)
  have hp := mul_pos (by positivity : 0 < 2*t) (dist_pos.mpr (Ne.symm hn))
  rw [hz,norm_zero,hd] at hh
  exact hp.ne hh

variable [FiniteDimensional ℝ T] [CompactSpace X]

include q in
theorem tangent_split (h : Riemann.Splits X) :
    ∃ D : Submodule ℝ T, M.Summand D ∧ D ≠ ⊥ ∧ D ≠ ⊤ := by
  obtain ⟨A,B,_,_,_,_,e,he⟩ := h
  let p : Rectangle X A B := ⟨e,he⟩
  obtain ⟨d⟩ := q.normal
  refine ⟨p.directions d,p.summand d,p.nonzero d,?_⟩
  rw [ne_eq,← Submodule.orthogonal_eq_bot_iff,p.complement]
  exact p.swap.nonzero d

end Rectangle
end
end PolarHeat
