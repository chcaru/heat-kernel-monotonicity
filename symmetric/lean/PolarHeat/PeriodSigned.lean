/-
Recover orthogonal signed coordinates and the even-sum period group from a fork.
-/
import PolarHeat.PeriodCoordinates
import PolarHeat.SignedBand

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


open PDE FlatLaw ClassicalType

def offset (p : ℕ → V) (x : V) := p 0 - (1/2:ℝ) • (x - step p 0)

lemma shifted_zero (p : ℕ → V) (x : V) (n : ℕ) :
    shifted p n (offset p x) 0 = (1/2:ℝ) • (x-step p 0) := by
  simp [shifted,offset]

lemma signed_span (hn : 3 ≤ n) (p : ℕ → V) (x : V) :
    Submodule.span ℤ (insert x (nodes p n)) = even (shifted p n (offset p x)) := by
  let e := shifted p n (offset p x)
  let u : Fin (n+1) := ⟨1,by omega⟩
  have he : x = e 0 + e u := by
    simp only [e,u,shifted,offset,Fin.val_zero,step]
    module
  rw [Submodule.span_insert,shifted_lattice p n (offset p x)]
  refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_) ?_
  · change x ∈ even e
    rw [he]
    exact ClassicalType.sum_mem e 0 u
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact ClassicalType.diff_mem e i j
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩
  apply Submodule.mem_sup.mpr
  refine ⟨x,Submodule.mem_span_singleton_self x,(e i-e 0)+(e j-e u),
    Submodule.add_mem _ (TypeA.coroot e _ _) (TypeA.coroot e _ _),?_⟩
  change x+_ = e i + e j
  rw [he]
  abel

lemma Chain.signed_size (c : Chain S r p n) (a : Hook p n 1 x r) (hs : ‖x‖^2 = 2*r)
    (i : Fin (n+1)) : ‖shifted p n (offset p x) i‖^2 = r := by
  have hn := a.at_node
  have h₀ := a.other 0 (by omega) (by decide)
  have h₁ : ‖step p 0‖^2 = 2*r := c.side 1 hn.le 0 (by omega) (by decide)
  have ht : ‖(1/2:ℝ) • (x-step p 0)‖^2 = r := by
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num),norm_sub_sq_real,h₀,h₁,hs]
    ring
  by_cases he : i.val = 0
  · rw [show i = 0 from Fin.ext he,shifted_zero];exact ht
  have hi : i.val ≤ n := by omega
  have hj := c.side i hi 0 (by omega) he
  rw [shifted,offset,sub_sub_eq_add_sub,add_sub_right_comm,norm_add_sq_real,ht,hj,
    real_inner_smul_right,inner_sub_right]
  rw [real_inner_comm x,real_inner_comm (step p 0)]
  rcases (show i.val = 1 ∨ 1 < i.val by omega) with hv|hv
  · rw [hv]
    change 2*r+2*(1/2*(⟪x, step p 0⟫ - ⟪step p 0,step p 0⟫)) + r = r
    rw [h₀,real_inner_self_eq_norm_sq,h₁];ring
  have h := Chain.quad (p := p) (a := 1) (b := 0) (d := i.val) (e := 0) hn.le
    (by omega) hi (by omega)
  rw [sub_self,norm_zero] at h
  repeat rw [c.side _ (by omega) _ (by omega) (by omega)] at h
  rw [a.drop _ (by omega) _ hi hv,step]
  linarith

lemma Chain.letterD [FiniteDimensional ℝ V] (c : Chain S r p n) (hr : 0 < r) (hn : 4 ≤ n)
    (a : Hook p n 1 x r) (hs : ‖x‖^2 = 2*r)
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : L = Submodule.span ℤ (insert x (nodes p n))) :
    RayRise L := by
  let f := shifted p n (offset p x)
  have h : L = even f := hL.trans (signed_span (by omega) p x)
  have hsize (i) : ‖f i‖^2 = r := c.signed_size a hs i
  have he : Chart r f := by
    refine ⟨⟨⟨fun i => hr.trans_eq (hsize i).symm,?_⟩,hsize⟩,full_span (L := L) ?_⟩
    · intro i j hij
      have hd : ‖f i - f j‖^2 = 2*r := by
        simp only [f,shifted,sub_sub_sub_cancel_right]
        exact c.side _ (by omega) _ (by omega) (fun h => hij (Fin.ext h))
      rw [norm_sub_sq_real,hsize,hsize] at hd
      linarith
    rw [h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self i))
      (Submodule.subset_span (Set.mem_range_self j))
  have hv : Weights r 0 0 f emptyRoots := ⟨he,le_rfl,le_rfl,fun _ _ => by simp [mass]⟩
  clear hL
  subst L
  obtain ⟨_,_,d,p⟩ := packet (even f)
  exact p.ray (hv.high d hn)
end
end PolarHeat.ADE
