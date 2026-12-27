/-
Reindex the full Weyl series by its three drops. Sorting loses only
zero terms and produces exactly 24 orderings for every label.
-/
import SU4.Weight

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

abbrev Rep := Σ h : Fin 4, Fiber 4 h.val
abbrev Order := Equiv.Perm (Fin 4)
abbrev Deltas := Fin 4 → ℤ

def drop (m : Deltas) : Label :=
  ⟨(m 0 - m 1 - 1).toNat, (m 1 - m 2 - 1).toNat, (m 2 - m 3 - 1).toNat⟩

def offset (m : Deltas) := (∑ i, m i) / 4

def reduce (m : Deltas) : Rep :=
  let s := ∑ i, m i
  let h : Fin 4 := ⟨(s%4).toNat,by omega⟩
  ⟨h,⟨fun i => m i - offset m, by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change s - (↑(4:ℕ):ℤ) * (s/4) = ↑(s%4).toNat
    omega⟩⟩

def choose (p : Label × Order) : Rep := reduce (p.1.m ∘ p.2.symm)

lemma choose_factor (d : Label) (p : Order) :
    (choose (d,p)).2.val ∘ p = fun i => d.m i - offset (d.m ∘ p.symm) := by
  funext i
  change d.m (p.symm (p i)) - _ = _
  rw [p.symm_apply_apply]

lemma first_order (d : Label) (p : Order) :
    p = Tuple.sort (fun i => -(choose (d,p)).2.val i) := by
  have h : StrictMono ((fun i => -(choose (d,p)).2.val i) ∘ p) := by
    intro i j hij
    apply neg_lt_neg
    change ((choose (d,p)).2.val ∘ p) j < ((choose (d,p)).2.val ∘ p) i
    rw [choose_factor]
    exact sub_lt_sub_right (d.strict hij) _
  apply Tuple.eq_sort_iff.mpr
  exact ⟨h.monotone, fun i j hij he => False.elim (hij.ne (h.injective he))⟩

lemma drop_first (d : Label) (p : Order) : drop ((choose (d,p)).2.val ∘ p) = d := by
  rw [choose_factor]
  rcases d with ⟨a,b,c⟩
  simp [drop,Label.m,Label.A,Label.B,Label.C]
  all_goals omega

theorem choose_inj : Function.Injective choose := by
  rintro ⟨d,p⟩ ⟨e,q⟩ h
  have hp : p = q := (first_order d p).trans (by rw [h]; exact (first_order e q).symm)
  subst q
  rw [← drop_first d p,h,drop_first]

lemma ext_rep {x y : Rep} (he : x.1 = y.1) (h : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  change a = b at he
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext h)

lemma reduce_original (r : Rep) : reduce r.2.val = r := by
  rcases r with ⟨h,m⟩
  have small : (∑ i, m.val i) = (h.val:ℤ) := m.property
  have he : offset m.val = 0 := by rw [offset,small]; omega
  have hn : (⟨((∑ i, m.val i)%4).toNat, by omega⟩:Fin 4) = h := by
    ext
    simp only
    omega
  refine ext_rep hn ?_
  change (fun i => m.val i-offset m.val) = m.val
  simp [he]

theorem reduce_add (m : Deltas) (c : ℤ) :
    reduce (fun i => m i + c) = reduce m := by
  have he : ∑ i, (m i + c) = ∑ i, m i + (4:ℤ)*c := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hq : offset (fun i => m i + c) = offset m + c := by
    rw [offset,offset,he]
    omega
  have hh : (reduce (fun i => m i + c)).1 = (reduce m).1 := by
    ext
    simp only [reduce,he]
    omega
  refine ext_rep hh ?_
  change (fun i => (m i+c)-offset (fun j => m j+c)) = fun i => m i-offset m
  simp [hq]

lemma back {m : Deltas} (hs : StrictAnti m) :
    (drop m).m = fun i => m i - m 3 := by
  have h₁ := hs (show (0:Fin 4) < 1 by decide)
  have h₂ := hs (show (1:Fin 4) < 2 by decide)
  have h₃ := hs (show (2:Fin 4) < 3 by decide)
  funext i
  fin_cases i <;> simp [Label.m,Label.A,Label.B,Label.C,drop] <;> omega

theorem choose_range (r : Rep) (hi : Function.Injective r.2.val) :
    r ∈ Set.range choose := by
  obtain ⟨p,hp⟩ := CommonRay.sorted hi
  refine ⟨⟨drop (r.2.val ∘ p),p⟩,?_⟩
  change reduce ((drop (r.2.val ∘ p)).m ∘ p.symm) = r
  have h : (drop (r.2.val ∘ p)).m ∘ p.symm =
      fun i => r.2.val i + (-r.2.val (p 3)) := by
    rw [back hp]
    funext i
    simp [sub_eq_add_neg]
  rw [h,reduce_add,reduce_original]

theorem indexed {t : ℝ} (ht : 0 < t) {u : Vec 4} (hu : ∑ i, u i = 0) :
    HasSum (fun d : Label => CommonRay.mode t u d.m) (Weyl.kernel t u).re := by
  let f : Rep → ℂ := fun r => Weyl.summand t u r.2.val
  let v : Fin 4 → ℂ := fun h => Weyl.sector t u h.val
  have hf : Summable f := by
    apply summable_norm_iff.mp
    exact (summable_sigma_of_nonneg (fun x => norm_nonneg (f x))).mpr
      ⟨fun h => (Weyl.summable ht u (h.val:ℤ)).norm, (hasSum_fintype _).summable⟩
  have hh : HasSum f (∑ j, v j) :=
    (hasSum_fintype v).sigma_of_hasSum (fun h => (Weyl.summable ht u h.val).hasSum) hf
  have hzero (x : Rep) (hx : x ∉ Set.range choose) : f x = 0 :=
    Weyl.singular t u (fun h => hx (choose_range x h))
  have hk : HasSum (fun x : Label × Order => ((f (choose x))/(4:ℕ).factorial).re)
      (Weyl.kernel t u).re :=
    Complex.hasSum_re (((choose_inj.hasSum_iff hzero).mpr hh).div_const _)
  apply hk.prod_fiberwise
  intro d
  have hs (p : Order) : (f (choose (d,p))).re = CommonRay.mode t u d.m := by
    change (Weyl.summand t u ((choose (d,p)).2.val)).re = _
    rw [← Weyl.permute_summand ht u _ p,choose_factor]
    simp only [sub_eq_add_neg]
    exact shift_mode (by decide) _ _ _ hu
  convert hasSum_fintype (fun p : Order => (f (choose (d,p)) / (4:ℕ).factorial).re) using 1
  simp only [← Complex.ofReal_natCast, Complex.div_ofReal_re, hs, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

end
end HeatKernel.FirstFoot.Witness
