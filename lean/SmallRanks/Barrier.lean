/-
Two coupled inequalities share a single maximum principle. A
positive maximum is impossible in either component, including at
the reflection side for the horizontal component.
-/
import SmallRanks.Triangle

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {full : Bool} {T t x y : ℝ} {p q : Scalar}

def Value (p : Scalar) (r : ℝ × ℝ × ℝ) := p r.1 r.2.1 r.2.2

theorem attain (full : Bool) (hc : Continuous (Value p)) (ht : 0 < T) :
    ∃ t ∈ Set.Icc 0 T, ∃ x y, cell full x y ∧ Top p full T t x y := by
  have hz : (0,0,0) ∈ strip full T := ⟨⟨le_rfl,ht.le⟩,le_rfl,
    by norm_num,pi_pos.le,fun _ => rfl⟩
  obtain ⟨⟨t,x,y⟩,hs,hm⟩ := (strip_compact full T).exists_isMaxOn ⟨_,hz⟩ hc.continuousOn
  exact ⟨t,hs.1,x,y,hs.2,fun s hr a b ha => hm (show (s,a,b) ∈ strip full T from ⟨hr,ha⟩)⟩

structure Edges (full : Bool) (p : Scalar) : Prop where
  start : ∀ x y, cell full x y → p 0 x y ≤ 0
  sides : ∀ t x y, cell full x y → (3*y = x ∨ x = π) → p t x y = 0

theorem Edges.core (he : Edges full p) (hc : cell full x y)
    (ht : 0 ≤ t) (hp : 0 < p t x y) : 0 < t ∧ inside x y := by
  refine ⟨ht.lt_of_ne (fun h => hp.not_ge (h ▸ he.start x y hc)),hc.core ?_ ?_⟩
  · exact fun h => hp.ne' (he.sides t x y hc (.inl h))
  exact fun h => hp.ne' (he.sides t x y hc (.inr h))

theorem nonpositive (ht : 0 < T) (hp : Continuous (Value p)) (hq : Continuous (Value q))
    (ep : Edges full p) (eq : Edges full q)
    (sym : ∀ r a b, p r a b = p r a (fold full b))
    (base : ∀ r a, q r a 0 = 0)
    (hx : ∀ s a b, 0 < s → inside a b → 0 ≤ b → 0 < p s a b →
      q s a b ≤ p s a b → Maximum p s a b → False)
    (hy : ∀ s a b, full = true → 0 < s → inside a b → 0 ≤ b → 0 < q s a b →
      p s a b ≤ q s a b → Maximum q s a b → False)
    (hc : cell full x y) : p T x y ≤ 0 ∧ q T x y ≤ 0 := by
  obtain ⟨s,hs,a,b,ha,hm⟩ := attain full hp ht
  obtain ⟨r,hr,c,d,hc',hn⟩ := attain full hq ht
  have h₁ := hm T ⟨ht.le,le_rfl⟩ x y hc
  have h₂ := hn T ⟨ht.le,le_rfl⟩ x y hc
  rcases le_total (q r c d) (p s a b) with h|h
  · suffices h0 : p s a b ≤ 0 from ⟨h₁.trans h0,h₂.trans (h.trans h0)⟩
    by_contra! h0
    obtain ⟨ht',hi⟩ := ep.core ha hs.1 h0
    exact hx s a b ht' hi ha.1 h0 ((hn s hs a b ha).trans h)
      (hm.horizontal hs ha hi (sym s a))
  suffices h0 : q r c d ≤ 0 from ⟨h₁.trans (h.trans h0),h₂.trans h0⟩
  by_contra! h0
  obtain ⟨ht',hi⟩ := eq.core hc' hr.1 h0
  have hd : 0 < d := hc'.1.lt_of_ne (fun e => h0.ne' (by rw [← e,base]))
  have hfull : full = true := Bool.eq_true_of_not_eq_false
    (fun h0 => hd.ne' (hc'.2.2.2 h0))
  exact hy r c d hfull ht' hi hc'.1 h0 ((hm r hr c d hc').trans h)
    (hn.vertical hr hc' hi hd)

end
end HeatKernel.FirstFoot.SmallRanks
