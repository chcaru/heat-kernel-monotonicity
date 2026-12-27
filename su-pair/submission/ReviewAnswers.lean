/-
Bridge from the project's constructions to both questions and their
link. ReviewQuestions is elaborated before loading any project module.
-/
import ReviewQuestions
import JointRays

open Filter Finset MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff
open HeatKernel.FirstFoot

namespace Review
noncomputable section

namespace Winding

variable {n m : ℕ} {T : ℝ}

private theorem derivatives (ht : 0 < T) (m k : ℕ) (x : ℝ) (r : ℕ) :
    iteratedDeriv r (moment m k T x) = fun y => Gaussian.column m y T x r k := by
  induction r with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun y => (Gaussian.column_turn m k ht y x r).deriv

private theorem lower_eq (ht : 0 < T) (m : ℕ) (x : ℝ) :
    lower m T x = (Gaussian.common m m).eval T x := by
  simp only [lower,derivatives ht]
  rfl

private theorem middle_eq (ht : 0 < T) (m : ℕ) (x y : ℝ) :
    middle m T x y = (Gaussian.bank m m y 1).eval T x := by
  simp only [middle,derivatives ht]
  rfl

private theorem roots_iff (ht : 0 < T) (m : ℕ) (Y : ℤ → ℝ) :
    roots m T Y ↔ ThetaRows.Lower m T Y := by
  simp only [roots,lower_eq ht]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.strict,h.1.shift,h.2⟩⟩

private theorem expansion_iff (ht : 0 < T) (m : ℕ) (A : ℝ → ℤ → ℝ) :
    expansion m T A ↔ A = Edge.coeff m T := by
  simp only [expansion,middle_eq ht]
  exact ⟨fun h => funext fun y => Edge.IsCoeff.unique (h y) (Edge.coeff_spec m ht y),
    fun h => h.symm ▸ fun y => Edge.coeff_spec m ht y⟩

private theorem at_turn (hm : 0 < m) (ht : 0 < T) {y : ℝ} (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    let a := Edge.coeff m T y
    HasDerivAt (fun u => Real.log (value a u)) (Edge.h a x) x :=
  Edge.h_spec (Edge.coeff_rapid m ht _) (Edge.eval_pos hm ht hy hu x).ne'

private theorem tail_eq (hm : 0 < m) (ht : 0 < T) {y : ℝ} (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    (∑' k, part (Edge.coeff m T y) x k) = Edge.tail (Edge.coeff m T y) x := by
  simp only [part, (at_turn hm ht hy hu x).deriv]
  rfl

/-- Absolute summability of the first moment is a conclusion. Recover
each atom of a competing signed summable function by differencing CDFs. -/
private theorem diff (p : ℤ → ℝ) (hp : Summable p) (i : ℤ) :
    (∑' j : ℤ, if j ≤ i then p j else 0) -
      (∑' j : ℤ, if j ≤ i-1 then p j else 0) = p i := by
  have hs (k : ℤ) : Summable (fun j : ℤ => if j ≤ k then p j else 0) :=
    (hp.indicator (Set.Iic k)).congr fun j => by simp [Set.indicator,Set.mem_Iic]
  apply ((hs i).hasSum.sub (hs (i-1)).hasSum).unique
  refine (hasSum_ite_eq i (p i)).congr_fun fun j => ?_
  split_ifs <;> first | omega | simp_all only [sub_zero,sub_self]

private theorem from_law (hm : 3 ≤ m) (ht : 0 < T) {Y A} (hy : roots m T Y)
    (ha : expansion m T A) {p : IntegerLaw} (hp : ThetaRows.LawAt m ht (1/(m:ℝ)) p) :
    prescribed m Y A p.mass := by
  rw [(expansion_iff ht _ _).mp ha]
  have hl := (Edge.paperLawAt_iff hm ht (by
    simpa only [Nat.cast_one] using projection_inside (m := m) (by decide : 0 < 1) (by omega))
    (Edge.represents_coeff _ _)).mpr hp
  refine ⟨p.probability,fun i => ?_⟩
  have hh : 1 / (m:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by
    simpa only [Nat.cast_one] using projection_inside (m := m) (by decide : 0 < 1) (by omega)
  refine (hl.cdf hm ht ((roots_iff ht m Y).mp hy) i).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hh] with y hv
  exact tail_eq (by omega) ht hv.1 hv.2 _

theorem answer : question := by
  intro n hn T ht m
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨Y,hY,hunique⟩ := DualHeat.lower_exists_unique hm ht
  refine ⟨fun k x y => Gaussian.atom_sum m k y x ht,
    ⟨Y,(roots_iff ht _ _).mpr hY,fun y hy => hunique _ ((roots_iff ht _ _).mp hy)⟩,
    ⟨_,(expansion_iff ht m _).mpr rfl,fun a ha => (expansion_iff ht _ _).mp ha⟩,?_⟩
  intro U A hu ha
  rw [(expansion_iff ht m A).mp ha]
  refine ⟨fun y hy hu => ⟨Edge.coeff_pos hm ht hy hu,fun x => ⟨Edge.eval_pos hm ht hy hu x,
    (at_turn hm ht hy hu x).differentiableAt,?_⟩⟩,?_⟩
  · change Summable (fun k : ℤ => part (Edge.coeff m T y) x k)
    simp only [part,(at_turn hm ht hy hu x).deriv]
    exact (Edge.tail_sum hm ht hy hu x).summable
  let p := (L₁ hn ht).mass
  have hp : prescribed m U (Edge.coeff m T) p := by
    refine from_law (by dsimp [m]; omega) ht hu ((expansion_iff ht _ _).mpr rfl) ?_
    have hl := L₁_spec hn ht
    rw [ThetaRows.FirstLaw,Edge.foot_eq] at hl
    exact hl
  have unique (q) (hq : prescribed m U (Edge.coeff m T) q) : q = p := by
    have hc (i) := neg_injective ((hq.2 i).unique (hp.2 i))
    funext j
    exact (diff q hq.1.summable j).symm.trans
      ((congrArg₂ (· - ·) (hc j) (hc (j-1))).trans (diff p hp.1.summable j))
  exact ⟨⟨p,hp,unique⟩,fun q hq => by
    rw [unique q hq]
    exact ⟨(first_mean_of_law hn (L₁_spec hn ht)).1,(L₁ hn ht).integrable.abs,
      mean_lt_one hn ht⟩⟩

end Winding

namespace Geodesic

open HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.Geometric
open HeatKernel.FirstFoot.MetricHeat HeatKernel.FirstFoot.MatrixHeat
open HeatKernel.FirstFoot.CommonRay

variable {n d : ℕ} {B : Fin d → Mat n}

private theorem min_length (hn : 0 < n) (h : Axes B) (a b : G n) :
    IsLeast (lengths a b) (h.space.dist a b) := by
  letI := h.space.toPseudoMetricSpace
  obtain ⟨u,⟨hz,U,he⟩,hm,hs,_⟩ := intrinsic hn h a b
  let X := MatrixHeat.turn U (generator u)
  have hT : Tangent X := turn_tangent U ⟨skew u,traceless.mpr hz⟩
  have hX := hT.path
  have hc : cost X = cost (generator u) := cost_conj _ _
  have hx : NormedSpace.exp X = (a⁻¹*b).val := by
    change NormedSpace.exp ((U : Mat n) * generator u * star (U : Mat n)) = _
    rw [Turns.exp_conj,← he,mul_assoc,U.property.2,mul_one]
  have h0 : a * ray X hX 0 = a := by
    have hz' : ray X hX 0 = 1 := by
      apply Subtype.ext
      change NormedSpace.exp ((0:ℝ) • X) = 1
      rw [zero_smul,NormedSpace.exp_zero]
    rw [hz',mul_one]
  have h1 : a * ray X hX 1 = b := by
    have he' : ray X hX 1 = a⁻¹*b := by
      apply Subtype.ext
      change NormedSpace.exp ((1:ℝ) • X) = _
      rw [one_smul,hx]
    rw [he',mul_inv_cancel_left]
  have hr : Real.sqrt (cost X) = h.space.dist a b := by
    rw [hc,← hs,Real.sqrt_sq dist_nonneg]
  have hl := least_segment a hX (turn_minimizing U hz (has_width hn hm))
    (r := 0) (s := 1) le_rfl zero_le_one le_rfl
  rw [h0,h1,sub_zero,one_mul,hr] at hl
  let g := trajectory a.val X
  have hg (s : ℝ) : g s ∈ Matrix.specialUnitaryGroup (Fin n) ℂ :=
    (a * ray X hX s).property
  constructor
  · have hd : ContDiff ℝ 1 g := by
      exact contDiff_const.mul (exp_smooth.of_le (by simp) |>.comp
        (contDiff_id.smul contDiff_const))
    refine ⟨g,congrArg Subtype.val h0,congrArg Subtype.val h1,fun r _ => hg r,hd.contDiffOn,?_⟩
    change h.space.dist a b = ∫ r in (0:ℝ)..1, curveSpeed g r
    have hs : Set.EqOn (curveSpeed g) (fun _ => h.space.dist a b) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hmem
      have hy := (trajectory_deriv a.val X s).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ hmem)
      change derivWithin g (Set.Icc 0 1) s = g s * X at hy
      rw [curveSpeed,hy,speed_left (Matrix.mem_specialUnitaryGroup_iff.mp (hg s)).1,
        ← pairing_self hT]
      exact hr
    rw [intervalIntegral.integral_congr hs,intervalIntegral.integral_const]
    simp
  · rintro L ⟨f,hf0,hf1,hg,hc,rfl⟩
    exact hl.2 ⟨f,closedLength hg hc,hf0,hf1⟩

/-- Identify the length infimum with the metric used in the proof. -/
theorem agrees (hn : 0 < n) (h : Axes B) (a b : G n) :
    distance a b = h.space.dist a b := (min_length hn h a b).csInf_eq

private theorem real_second {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 f 0 = (iteratedDeriv 2 (fun r => (f r:ℂ)) 0).re := by
  have hd : deriv (fun r => (f r:ℂ)) = fun r => Complex.ofReal (deriv f r) :=
    funext fun r => (hf.differentiable (by norm_num) r).hasDerivAt.ofReal_comp.deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_succ,iteratedDeriv_one,hd,
    (hf.differentiable_deriv_two 0).hasDerivAt.ofReal_comp.deriv,Complex.ofReal_re]

private theorem extension {f : G n → ℝ} :
    (∃ F : M n → ℝ, ContDiff ℝ 2 F ∧ ∀ g : G n, F g.val = f g) ↔ MatrixHeat.Regular f := by
  constructor
  · rintro ⟨F,hf,he⟩
    exact ⟨_,Complex.ofRealCLM.contDiff.comp hf,fun g =>
      congrArg (fun x : ℝ => (x:ℂ)) (he g)⟩
  rintro ⟨F,hf,he⟩
  exact ⟨_,Complex.reCLM.contDiff.comp hf,fun g => congrArg Complex.re (he g)⟩

private theorem same_laplacian {C : Fin (n^2-1) → M n} (h : Frame C)
    (hh : ∀ i, groupExp (C i)) {f : G n → ℝ} (hf : MatrixHeat.Regular f) (g : G n) :
    laplace C hh f g = MatrixHeat.rate h f g := by
  rw [laplace,MatrixHeat.rate,Frame.operator,Complex.re_sum]
  refine sum_congr rfl fun i _ => real_second ?_
  obtain ⟨F,hF,he⟩ := extension.mpr hf
  simp_rw [← he]
  change ContDiff ℝ 2 (fun r : ℝ => F (g.val * NormedSpace.exp (r • C i)))
  exact hF.comp (contDiff_const.mul (exp_smooth.of_le two_le_smooth |>.comp
    (contDiff_id.smul contDiff_const)))

/-- The matrix heat equation agrees with the iterated-real-derivative statement. -/
theorem solves {C : Fin (n^2-1) → M n} (hn : 0 < n) (h : Frame C)
    (hh : ∀ i, groupExp (C i)) (a : G n) (K : ℝ → G n → ℝ) :
    solution (haar hn) C hh a K ↔ MatrixHeat.From hn h a K := by
  constructor
  · rintro ⟨hr,hc,ho,he,hs⟩
    have hv t ht := extension.mp (hr t ht)
    refine ⟨⟨hv,hc,ho.congr (fun p hp => (same_laplacian h hh (hv p.1 hp.1) p.2).symm),?_⟩,hs⟩
    intro t ht g
    rw [← same_laplacian h hh (hv t ht) g]
    exact he _ ht g
  intro hk
  refine ⟨fun t ht => extension.mpr (hk.regular t ht),hk.joint,
    hk.operator.congr (fun p hp => same_laplacian h hh (hk.regular p.1 hp.1) p.2),?_,hk.source⟩
  intro t ht g
  rw [same_laplacian h hh (hk.regular t ht) g]
  exact hk.heat _ ht g

private theorem as_isometry (hn : 0 < n) (h : Axes B) {a : G n} {R : ℝ} {γ : ℝ → G n}
    (hg : segment a γ R) : SmallRanks.UnitInterval h R γ := by
  letI := h.space.toPseudoMetricSpace
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro x y
  rw [Subtype.dist_eq,Real.dist_eq]
  rcases le_total x.val y.val with hxy|hyx
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (agrees hn h _ _).symm.trans (hg.2 _ _ x.property.1 hxy y.property.2)
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr hyx)]
  exact (agrees hn h _ _).symm.trans (hg.2 _ _ y.property.1 hyx x.property.2)

private theorem by_degree (hn : 2 ≤ n) (h : Axes B) : classification (@heat n) := by
  intro a t ht
  have hp : 0 < n := by omega
  have iff := SmallRanks.degree hn ht h a
  have he {R γ} (h0 : γ 0 = a) (hg : SmallRanks.UnitInterval h R γ) : segment a γ R :=
    ⟨h0,fun _ _ hr hrs hs => (agrees hp h _ _).trans (hg.dist hr hrs hs)⟩
  constructor
  · exact ⟨fun hu => iff.1.mp (fun R hr γ h0 hg => hu R hr γ (he h0 hg.2)),
      fun hl R hr γ hg => (iff.2.mpr hl R hr γ hg.1 (as_isometry hp h hg)).antitoneOn⟩
  exact ⟨fun hu => iff.2.mp (fun R hr γ h0 hg => hu R hr γ (he h0 hg)),
    fun hl R hr γ hg => iff.2.mpr hl R hr γ hg.1 (as_isometry hp h hg)⟩

private theorem rise (hn : 4 ≤ n) (h : Axes B) : commonRise (@heat n) := by
  intro τ hτ
  obtain ⟨X,hX,hT,_,_,_,b,hb,c,hc,hr⟩ := CommonRay.common hn hτ h
  refine ⟨X,hX,Real.sqrt (cost X),b,hT,hb.1,hb.2,fun a => ?_⟩
  obtain ⟨h0,_,hd,ht⟩ := hr a
  refine ⟨⟨h0,fun _ _ h1 h2 h3 => (agrees (by omega : 0 < n) h _ _).trans
    (hd _ _ h1 h2 h3)⟩,fun t h => ⟨?_,(ht t h).2⟩⟩
  exact fun s hs => (mul_pos hc (Real.exp_pos _)).trans ((ht t h).1 s hs)

/-- Identify an arbitrary Haar probability with the one in the construction. -/
theorem identify (hp : 0 < n) (μ : Measure (G n))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = haar hp := by
  letI := su_compact hp
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem answer : question := by
  intro n hn
  have hp : 0 < n := by omega
  obtain ⟨B,h⟩ := coordinates_exist hp
  refine ⟨fun a b => ?_,⟨B,h.tangent,h.gram,h.reconstruct⟩,haar hp,heat,
    haar_haar hp,haar_probability hp,fun μ _ _ => identify hp μ,?_,fun t ht a =>
      ⟨heat_mass hp ht a,fun x => heat_pos hp ht a x⟩,?_,by_degree hn h,fun hl => rise hl h⟩
  · rw [agrees hp h]
    exact min_length hp h _ _
  · intro C hu
    let hc : Frame C := ⟨hu.1,hu.2.2⟩
    have he : ∀ i, groupExp (C i) := fun i => (hc.tangent i).path
    exact ⟨he,fun a => ⟨(solves hp hc he a _).mpr (heat_from hp hc a),
      fun H hH _ ht => ((solves hp hc he a H).mp hH).unique ht⟩⟩
  intro a b
  rw [agrees hp h]
  exact CommonRay.varadhan hp h a b

/-- This includes the sign of the derivative in physical heat time
and identifies its size using the original, unshifted CDF. -/
theorem link : projection := by
  intro m hm
  have h1 : 1 < m := by omega
  have hp : 0 < m+1 := by omega
  refine ⟨Central.edge m 1,fun y => ?_,?_⟩
  · simpa only [Central.center,Int.cast_one,Turns.phase] using Central.diagonal m 1 y
  intro μ hμ hprob C hb h K hk t ht T D F S Y A p hy ha hv
  have hc : Frame C := ⟨hb.1,hb.2.2⟩
  rw [identify hp μ] at hk
  have hs := (solves hp hc h 1 K).mp hk
  have hf (s : ℝ) (hs' : 0 < s) :
      F s = fun y => Real.log (Weyl.density s (Central.edge m 1 y)) := by
    funext y
    simp only [F,hs.unique hs',heat,inv_one,one_mul]
  have he : S =ᶠ[𝓝 t] Central.slope m 1 D := by
    filter_upwards [lt_mem_nhds ht] with s hu
    change deriv (F s) D = _
    rw [hf s hu]
    rfl
  have hT : 0 < T := PhysicalTime.inverse_pos ht
  let q := projectionLaw (by decide : 0 < 1) h1 hT
  have hq : ThetaRows.LawAt m hT D q := by
    have hl := (projectionLaw_spec (by decide : 0 < 1) h1 hT).1
    rw [Nat.sub_self,ThetaRows.lawFrom_first,Nat.cast_one] at hl
    exact hl
  have hW := (Winding.answer (m+1) (by omega) T hT).2.2.2 Y A hy ha
  have heq : p = q.mass :=
    hW.2.1.unique hv (Winding.from_law hm hT hy ha hq)
  have hd := Central.projection (by decide : 0 < 1) h1 ht
  dsimp only at hd
  rw [Nat.cast_one,Nat.cast_one] at hd
  have hneg : (2:ℝ)*1 - m < 0 := sub_neg.mpr (by exact_mod_cast (show 2*1 < m by omega))
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf t ht,he.eq_of_nhds]
    have hu : D ∈ Set.Ioo (0:ℝ) 1 := by
      simpa only [D,Nat.cast_one] using projection_inside (by decide : 0 < 1) h1
    exact (Central.spatial (by omega) 1 ht hu).1
  · rw [he.eq_of_nhds]
    exact sign_eq_neg_one_iff.mp (hd.2.1.trans (sign_neg hneg))
  · rw [heq]
    exact hd.1.congr_of_eventuallyEq he
  · rw [he.deriv_eq]
    exact sign_eq_one_iff.mp (hd.2.2.trans (sign_pos (by linarith)))

end Geodesic

#print axioms Review.Winding.answer
#print axioms Review.Geodesic.answer
#print axioms Review.Geodesic.link

end
end Review
