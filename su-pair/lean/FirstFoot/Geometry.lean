/-
Transfer circular distance comparisons to the inequalities used for summation
by parts. The analytic inputs are separated from the finite geometry.
-/
import FirstFoot.Blocks

open Finset
namespace HeatKernel.FirstFoot

/-- The properties of a periodized kernel needed for the ordinary comparisons. -/
structure Circular (T : ℝ) (K : ℝ → ℝ) : Prop where
  even : ∀ y, K (-y) = K y
  reflect : ∀ y, K (2*T-y) = K y
  decreasing : AntitoneOn K (Set.Icc 0 T)

variable {n : ℕ} {T x : ℝ} {K : ℝ → ℝ} {X b : ℕ → ℝ}

/-- A point on the half-circle nearer to `a` than to `b` gives the larger weight to `a`. -/
theorem Circular.compare (hK : Circular T K) {a b : ℝ}
    (hab : a ≤ b) (hper : b ≤ a + 2*T)
    (hleft : a + b ≤ 2*(x + T)) (hright : 2*x ≤ a + b) :
    K (b - x) ≤ K (a - x) := by
  have h0 : 0 ≤ b - x := by linarith
  have h1 : |a-x| ≤ b - x := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |a-x| ≤ 2*T-(b-x) := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : K (a - x) = K |a - x| := by
    rcases le_total 0 (a - x) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hK.even]
  rw [he]
  rcases le_total (b - x) T with h | h
  · exact hK.decreasing ⟨abs_nonneg _, h1.trans h⟩ ⟨h0, h⟩ h1
  · rw [← hK.reflect (b-x)]
    exact hK.decreasing ⟨abs_nonneg _, by linarith⟩ ⟨by linarith [abs_nonneg (a-x)],
      by linarith⟩ h2

/-- Logarithmic zero positions on one period, including the first point of
the next period. The last two fields are consequences of the reflected orders. -/
structure Sites (n : ℕ) (T : ℝ) (X : ℕ → ℝ) : Prop where
  degree : 4 ≤ n
  strict : StrictMonoOn X (Set.Icc 0 n)
  period : X n = X 0 + 2*T
  fold : ∀ i j : ℕ, i + j + 1 = n → i < j → X i + X j ≤ X 0 + X (n-1)
  gap : X 1 - X 0 ≤ X (n-1) - X (n-2)

theorem Sites.lt (h : Sites n T X) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    X i < X j :=
  h.strict ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj⟩ hij

theorem Sites.le (h : Sites n T X) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    X i ≤ X j :=
  h.strict.monotoneOn ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj⟩ hij

/-- Bounds (13) on the horizontal coordinate of the integration arc. -/
structure InStrip (n : ℕ) (T : ℝ) (X : ℕ → ℝ) (x : ℝ) : Prop where
  left : X 0 + X (n-1) ≤ 2*(x+T)
  right : x ≤ X 1

theorem Sites.compare (hs : Sites n T X) (hx : InStrip n T X x)
    (hk : Circular T K) {i j : ℕ} (hij : i < j) (hcut : i+j+1 ≤ n)
    (hmid : 2*x ≤ X i + X j) :
    K (X j - x) ≤ K (X i - x) := by
  have h0 : X 0 ≤ X i := hs.le (by omega) (by omega)
  have h1 : X j ≤ X n := hs.le (by omega) (by omega)
  have h2 : X j ≤ X (n-i-1) := hs.le (by omega) (by omega)
  have h3 := hs.fold i (n-i-1) (by omega) (by omega)
  exact hk.compare (hs.le hij.le (by omega)) (by linarith [hs.period])
    (by linarith [hx.left]) hmid

theorem Sites.first (hs : Sites n T X) (hx : InStrip n T X x) (hk : Circular T K)
    (i j : ℕ) (h : i+j+1 = n) (hi : i < j) : K (X j-x) ≤ K (X i-x) := by
  have hn := hs.degree
  refine hs.compare hx hk hi h.le ?_
  by_cases h0 : i = 0
  · subst i
    have hj : j = n-1 := by omega
    rw [hj]
    linarith [hs.gap, hx.right, hs.le (i := 1) (j := n-2) (by omega) (by omega)]
  · linarith [hx.right, hs.le (i := 1) (j := i) (by omega) (by omega),
      hs.le (i := 1) (j := j) (by omega) (by omega)]

/-- Outside (30), both weight comparisons follow from the strip bounds. -/
theorem Sites.order (hs : Sites n T X) (hx : InStrip n T X x)
    (hk : Circular T K) (hm : 2*x ≤ X 0 + X (n-2)) :
    WeightOrder n (fun i => K (X i - x)) := by
  refine ⟨hs.first hx hk, ?_⟩
  intro i j h hi
  refine hs.compare hx hk hi (by omega) ?_
  by_cases hi0 : i = 0
  · subst i
    have hj : j = n-2 := by omega
    rwa [hj]
  · linarith [hx.right, hs.le (i := 1) (j := i) (by omega) (by omega),
      hs.le (i := 1) (j := j) (by omega) (by omega)]

theorem Sites.ordinary (hs : Sites n T X) (hx : InStrip n T X x)
    (hk : Circular T K) (hb : BlockSigns n b)
    (hm : 2*x ≤ X 0 + X (n-2)) :
    0 ≤ ∑ i ∈ range n, K (X i - x) * b i :=
  dot_nonneg hb (hs.order hx hk hm)

end HeatKernel.FirstFoot
