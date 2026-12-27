/- The printed winding law, including zero and negative labels, and its full-period correction. -/
import FirstFoot.IntegerInversion

open HeatKernel.FirstFoot HeatKernel.FirstFoot.ThetaRows Finset Real Filter SignType
open scoped Topology

namespace IntegerStatement
noncomputable section

variable {m : ℕ} {j k : ℤ} {T D : ℝ}

theorem cdf (hm : 0 < m) (j : ℤ) (ht : 0 < T) (hD : 0 < D ∧ D < 1)
    (Y : ℤ → ℝ) (ho : StrictMono Y)
    (hp : ∀ i : ℤ, Y (i+↑m) = Y i + 2*T)
    (hs : ∑ i ∈ range m, Y i = (m:ℝ)*T)
    (hz : ∀ i, (Gaussian.common m m).eval T (Y i) = 0)
    (A : ℝ → ℤ → ℝ)
    (ha : ∀ y, 0 < y → y < 1 → ∀ x : ℝ, HasSum (fun k : ℤ => exp ((k+y)*x)*(A y k))
      ((Gaussian.bank m m y 1).eval T x)) :
    let cdf := fun q : IntegerLaw => ∀ i : ℤ,
      HasDerivAt (fun y => ∑' k : ℤ, if k ≤ j then
        (Edge.h (A y) (Y i) - k) * (A y k/A y j) * exp ((k-j:ℝ)*Y i) else 0)
        (-(∑' k : ℤ, if k ≤ i then q.mass k else 0)) D
    cdf (Edge.windingZ hm ht hD j) ∧
      (∀ q, cdf q → q = Edge.windingZ hm ht hD j) ∧
      ∀ i, 0 < (Edge.windingZ hm ht hD j).mass i := by
  let hy : Lower m T Y := ⟨⟨ho,hp⟩,hs,hz⟩
  obtain ⟨hc,hu,hf⟩ := Edge.windingZ_all hm ht hD j (Edge.Represents.of_expansion (m := m) (A := A) ha ht)
  exact ⟨hc.cdf hm ht hy,fun q hq => hu q ⟨Y,hy,hq⟩,hf⟩

open SignedChange

theorem symmetries (hm : 0 < m) (ht : 0 < T) (hD : 0 < D ∧ D < 1) (j i : ℤ) :
    (Edge.windingZ hm ht hD (j+↑(m+1:ℕ))).mass i =
        (Edge.windingZ hm ht hD j).mass (i-m) ∧
    (Edge.windingZ hm ht (show 0 < 1-D ∧ 1-D < 1 from ⟨sub_pos.mpr hD.2,sub_lt_self _ hD.1⟩)
      (m-j)).mass i = (Edge.windingZ hm ht hD j).mass (m-i) := by
  rw [Edge.windingZ_period,Edge.windingZ_reverse hm ht hD]
  exact ⟨rfl,by simp only [IntegerLaw.reflectAt,IntegerLaw.shift,IntegerLaw.flip,neg_sub]⟩

theorem raw (hm : 0 < m) (ht : 0 < T) (hD : 0 < D ∧ D < 1) (j : ℤ) :
    let F := fun (k : ℤ) (t y : ℝ) =>
      exp (t*(k+y:ℝ)^2/(m+1))*Edge.coeff m t y k/sin (π*y)^m
    let mean := ∑' i : ℤ, i*(Edge.windingZ hm ht hD j).mass i
    0 < F j T D ∧ F (j+↑(m+1:ℕ)) T D = F j T D ∧ F (m-j) T (1-D) = F j T D ∧
    HasDerivAt (fun t => deriv (fun y => log (F j t y)) D)
      (2*(mean-m*(j+D)/(m+1))) T :=
  ⟨rawZ_pos hm hD ht j,rawZ_period m ht D j,rawZ_reverse m ht D j,rawZ_mixed hm hD ht j⟩

/-- This is the quantity whose j = 1 case occurs at the first projection. -/
def h (hm : 0 < m) (hD : 0 < D ∧ D < 1) (j : ℤ) (t : ℝ) :=
  if ht : 0 < t then (j:ℝ)-(∑' i : ℤ, i*(Edge.windingZ hm ht hD j).mass i) else 0

theorem ordered (hm : 0 < m) (ht : 0 < T) (hD : 0 < D ∧ D < 1) (j k p : ℤ) :
    ∃ C : ℝ, Tendsto (fun a => ∫ t in a..T, h hm hD k t - h hm hD j t)
      (𝓝[>] (0:ℝ)) (𝓝 C) ∧ sign (C-p*T) = sign (k-(j+p*↑(m+1:ℕ))) :=
  ⟨_,contrast_runningZ hm hD ht j k,compares hm hD ht j k p⟩

theorem cycle_mass (hm : 0 < m) (ht : 0 < T) (hD : 0 < D ∧ D < 1) (j : ℤ) :
    0 < mass m D T j ∧ mass m (1-D) T (m-1-j) = mass m D T j ∧
      Tendsto (fun a => (∫ t in a..T, h hm hD (j+1) t - h hm hD j t)/T)
        (𝓝[>] (0:ℝ)) (𝓝 (mass m D T j)) :=
  ⟨mass_pos hm ht hD j,mass_reverse hm hD ht j,mass_integral hm hD ht j⟩

theorem total (hm : 0 < m) (hD : 0 < D ∧ D < 1) (j : ℤ) :
    let q := j / ↑(m+1:ℕ)
    let r := (j % ↑(m+1:ℕ)).toNat
    Tendsto (fun x : ℝ × ℝ => 2*(∫ t in x.1..x.2, h hm hD j t - q))
      ((𝓝[>] (0:ℝ)) ×ˢ atTop)
      (𝓝 (m*(cos (π*D)*π/sin (π*D))-((m:ℝ)-r)/D+r/(1-D))) :=
  totalZ hm hD j

theorem difference (hm : 0 < m) (hD : 0 < D ∧ D < 1) (j k : ℤ) :
    let q := fun i : ℤ => i / ↑(m+1:ℕ)
    let r := fun i : ℤ => (i % ↑(m+1:ℕ)).toNat
    Tendsto (fun x : ℝ × ℝ => ∫ t in x.1..x.2, h hm hD k t - h hm hD j t - ((q k:ℝ)-q j))
      ((𝓝[>] (0:ℝ)) ×ˢ atTop) (𝓝 (((r k:ℝ)-r j)/(2*D*(1-D)))) :=
  contrast_totalZ hm hD j k

#print axioms cdf
#print axioms symmetries
#print axioms raw
#print axioms ordered
#print axioms cycle_mass
#print axioms total
#print axioms difference

end
end IntegerStatement
