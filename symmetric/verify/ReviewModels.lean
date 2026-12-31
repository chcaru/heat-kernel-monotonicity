/-
Additional type and convention checks for the conclusions in
ClassificationStatement.lean. The primary statements in ReviewClaims.lean
leave several definitions named. Here we inspect the coordinate formulas,
the alternatives in Table 1 and the normalization of the example in §12.
-/
import ClassificationStatement

open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open PolarHeat PolarHeat.PDE PolarHeat.Riemann

namespace Paper03Models
noncomputable section

section Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X]

open Geometry.Tensor
-- The forms used for the geodesic equation and Jacobi operators.
example (x : X) (z v w : E) :
    chartForm x z v w =
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z v,
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z w⟫ := rfl

example (x : X) (v w u : E) :
    let g := chartForm (E:=E) x
    let z := chartAt E x x
    g z (symbols g z v w) u =
      (fderiv ℝ g z v w u + fderiv ℝ g z w v u - fderiv ℝ g z u v w)/2 :=
  Geometry.Tensor.identity (positive_chart ((chartAt E x).map_source (mem_chart_source E x))) v w u

-- R(v,w)u uses the commutator in this order.
example (x : X) (v w u : TangentSpace 𝓘(ℝ,E) x) :
    let g := chartForm (E:=E) x
    let z := chartAt E x x
    curvatureAt E x v w u =
      fderiv ℝ (fun y => symbols g y w u) z v - fderiv ℝ (fun y => symbols g y v u) z w +
      symbols g z v (symbols g z w u) - symbols g z w (symbols g z v u) := rfl

example (D : Levi.Connection E X) (x : X) (u v : TangentSpace 𝓘(ℝ,E) x) (f : X → ℝ) :
    let W := FiberBundle.extend E v
    Levi.hessian D f x u v =
      mvfderiv 𝓘(ℝ,E) (fun z => mvfderiv 𝓘(ℝ,E) f z (W z)) x u -
        mvfderiv 𝓘(ℝ,E) f x (D W x u) := rfl

-- The data in the face theorem say exactly that the list contains one
-- representative from each pair, with the actual eigenvalue multiplicities.
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] (x : X) (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (Q : ι → Factor V) (L : Submodule ℤ V)

example : CurvatureData E x A Q L ↔
    FlatAxes E x A ∧
    (∀ v, v ∈ L ↔ Endpoint E x (A v) x) ∧
    (∀ i, 0 < (Q i).m) ∧
    (∀ i j, (Q i).a = (Q j).a ∨ (Q i).a = -(Q j).a → i = j) ∧
    (∀ i, (Q i).a ≠ 0) ∧
    (∀ a, a ≠ 0 → ((∃ z ∈ JointVectors E x A a, z ≠ 0) ↔
      ∃ i, a = (Q i).a ∨ a = -(Q i).a)) ∧
    ∀ i, (Q i).m = (Module.finrank ℝ
      (Submodule.span ℝ {z : TangentSpace 𝓘(ℝ,E) x | ∀ u v,
        curvatureAt E x z (A v) (A u) =
          (Real.pi*⟪(Q i).a,u⟫ * (Real.pi*⟪(Q i).a,v⟫)) • z}) : ℝ) := by
  constructor
  · intro h
    exact ⟨h.flat, h.periods, h.simple.positive, h.simple.distinct, h.nonzero, h.roots, h.rank⟩
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨a,b,⟨c,d⟩,e,f,g⟩

-- Irreducibility excludes arbitrary nontrivial Riemannian factors.
-- No symmetric-space structure on the proposed factors is supplied.
open ProductMetric in
example : SmoothSplit E X ↔
    ∃ (Y : Fin 2 → Type) (_ : ∀ i, MetricSpace (Y i)) (_ : ∀ i, Nontrivial (Y i))
      (F : Fin 2 → Type) (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, InnerProductSpace ℝ (F i))
      (_ : ∀ i, FiniteDimensional ℝ (F i)) (_ : ∀ i, ChartedSpace (F i) (Y i))
      (_ : ∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i))
      (_ : ∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
      (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i))
      (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i)
        (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
      (e : X ≃ ∀ i, Y i), Splits (E:=E) (F:=F) e := Iff.rfl

end Geometry

section Table
open Dynkin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} {n : ℕ} {ρ : ℝ}

-- The vectors in the classical coordinate frames are dual to root coordinates.
example {p : Fin n → V} : TypeA.Frame ρ p ↔ 4 ≤ n ∧ 0 < ρ ∧
    (∀ i j, ⟪ρ⁻¹ • p i, p j⟫ = (if i = j then 1 else 0) - 1/(n:ℝ)) ∧
    Submodule.span ℝ (Set.range p) = ⊤ :=
  ⟨fun h => ⟨h.rank, h.pos, h.gram, h.spans⟩,
   fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

example {p : Fin n → V} : Differences S ρ p ↔
    ∀ x, x ∈ S ↔ ∃ i j, i ≠ j ∧ x = ρ⁻¹ • (p i - p j) := Iff.rfl

example {p : Fin (n+1) → V} : ClassicalType.Chart ρ p ↔
    (∀ i, 0 < ‖p i‖^2) ∧ (∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) ∧
    (∀ i, ‖p i‖^2 = ρ) ∧ Submodule.span ℝ (Set.range p) = ⊤ :=
  ⟨fun h => ⟨h.hf.pos,h.hf.ortho,h.size,h.spans⟩,
   fun h => ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩⟩

-- The frame contains all pair roots. Rank three without axial roots
-- is A₃, handled by the simplex row.
example {b : Fin (n+1) → V} : Signed.Pattern S b ↔
    1 ≤ n ∧ (n ≤ 2 → b 0 ∈ S ∨ (2:ℝ) • b 0 ∈ S) ∧
    (∀ i j, i ≠ j → b i-b j ∈ S) ∧ (∀ i j, i ≠ j → b i+b j ∈ S) ∧
    ∀ x ∈ S, (∃ i, x = b i ∨ x = -b i) ∨
      (∃ y, (∃ i, y = b i ∨ y = -b i) ∧ x = (2:ℝ) • y) ∨
      (∃ i j, i ≠ j ∧ (x = b i-b j ∨ x = b i+b j ∨ x = -(b i+b j))) := by
  constructor
  · intro h
    exact ⟨h.rank,h.small,h.edges,h.sums,h.all⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩

example {b : Fin 4 → V} : Grid.F4.Pattern S b ↔
    ∀ x, x ∈ S ↔ ∃ u ∈ Grid.F4.short ++ Grid.F4.long,
      x = ∑ i, (u i : ℝ) • b i ∨ x = -(∑ i, (u i : ℝ) • b i) := Iff.rfl

example (c : ESeries n) : n = 6 ∨ n = 7 ∨ n = 8 := by
  cases c <;> simp

-- The E diagrams have the chain 0,2,3,...,n-1 and the edge 1,3.
private def edge (i j : ℕ) : Bool :=
  (i == 0 && j == 2) || (i == 1 && j == 3) || (2 ≤ i && i+1 == j)

example {p : Fin n → V} : Exceptional.Diagram ρ p ↔
    0 < ρ ∧ Submodule.span ℝ (Set.range p) = ⊤ ∧
      ∀ i j, ⟪p i,p j⟫ = ρ * ((if i = j then 2 else
        if edge i j || edge j i then -1 else 0 : ℤ) : ℝ) :=
  ⟨fun h => ⟨h.pos,h.span,h.gram⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

example {p : Fin n → V} : EShapes.Pattern S ρ p ↔
    ∀ x, x ∈ S ↔ ∃ i, ∃ u : Exceptional.Row n,
      Exceptional.Reach (Exceptional.vertex i) u ∧
        (∑ j, (u j : ℝ) • p j) = ρ • x := Iff.rfl

end Table

section Normalization
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- The periods give the actual quotient. The norm is the length of a
-- shortest lift. The off-cut hypothesis picks the unique shortest lift.
example (L : Submodule ℤ V) (x y : V) :
    (proj L x = proj L y ↔ y-x ∈ L) ∧
    ((0 ∈ L ∧ ∀ z ∈ L, ‖x-0‖ ≤ ‖x-z‖) ↔ ‖proj L x‖ = ‖x‖) :=
  ⟨proj_eq,cell_dist⟩

example (L : Submodule ℤ V) (x : V) :
    InCell L x ∧ PolarHeat.Single L x ↔
      (0 ∈ L ∧ ∀ z ∈ L, ‖x-0‖ ≤ ‖x-z‖) ∧
      ∃! a, a ∈ L ∧ ∀ z ∈ L, ‖x-a‖ ≤ ‖x-z‖ := Iff.rfl

-- The quotient distance in the classification identifies precisely
-- simultaneous antipodes. The two radii in this application agree.
example {X : Type} [MetricSpace X] (p : Round.Pair V → X) {r : ℝ}
    (hr : 0 < r) (hs : Function.Surjective p)
    (hd : ∀ a b, dist (p a) (p b)^2 =
      min (Round.cost r a b) (Round.cost r a (Round.anti b))) (a b : Round.Pair V) :
    p b = p a ↔ b = a ∨ b = Round.anti a :=
  Round.Projection.fiber (r:=r) (ρ:=r) ⟨hr,hr,hs,hd⟩ a b

-- These definitions give the off-cut factor and the same correction
-- used on the right side of the differentiated singular-face formula.
example {ι : Type} [Fintype ι] (Q : ι → Factor V) (x : V) :
    amp Q x = Real.exp (∑ i, (Q i).m / 2 *
      (-Real.log (Real.sinc (Real.pi * ⟪(Q i).a,x⟫)))) := rfl

example {ι : Type} [Fintype ι] (Q : ι → Factor V) (x : V) (G : ℝ → V → ℝ) :
    let h := ((Module.finrank ℝ V : ℝ) + ∑ i, (Q i).m) / 2
    let c := (𝓝[>] (0:ℝ)).limUnder fun t => t ^ h * G t 0
    Riemann.correction Q G x =
      ((𝓝[>] (0:ℝ)).limUnder fun t =>
        (G t x * c⁻¹ * (t^h * Real.exp (t⁻¹ * ((1/4:ℝ) * ⟪x,x⟫))) - amp Q x) / t)
        / amp Q x := rfl

example (f : Fin 3 → V) :
    ClassicalType.direction f 1 2 = -f 0 + f 1 + f 2 ∧
    ClassicalType.point f 1 2 = f 0 + (1/3:ℝ) • (-f 0 + f 1 + f 2) := ⟨rfl,rfl⟩

-- The cancelling row has short multiplicity 2 and pair multiplicity 1.
-- The factor 1/2 accounts for both index orders in the pair sum.
example {ι : Type} [Fintype ι] (Q : ι → Factor V) (a : Fin 3 → V) :
    ClassicalType.Rows Q a 2 0 1 ↔ ∀ g : V → ℝ, Function.Even g →
    ∑ i, (Q i).m * g (Q i).a = 2 * (∑ i, g (a i)) +
      (1/2:ℝ) * ∑ i, ∑ j, if i = j then 0 else g (a i - a j) + g (a i + a j) := by
  simp only [ClassicalType.Rows, mass, pair, zero_mul, add_zero]

open ThreePlane Matrix
open scoped Matrix.Norms.Frobenius

example : Fintype.card (ThreePlane.Index 2) = 8 := by decide
example : Fintype.card (ThreePlane.Row 2) = 5 := by decide

example (A : ThreePlane.Frame 2) : Stiefel A ↔ Aᵀ * A = 1 := Iff.rfl

example (A B : ThreePlane.Ordered 2) :
    ThreePlane.Same A.val B.val ↔
      ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, A.val * R = B.val :=
  Same.action A.property B.property

example (Z : ThreePlane.Tangent 2) :
    ThreePlane.block Z = fromBlocks 0 (-Zᵀ) Z 0 := rfl

example (Z : ThreePlane.Tangent 2) :
    ThreePlane.length (Real.pi^2) Z =
      Real.sqrt ((∑ i, ∑ j, (Z i j)^2) / Real.pi^2) := rfl

example (z : Fin 3 → ℝ) (i : Fin 3) (p : ThreePlane.Row 2) :
    ThreePlane.axes 2 z p i = if p = .inl i then z i else 0 := rfl

open CartanMatrix MatrixFlow in
example (Z : ThreePlane.Tangent 2) :
    ThreePlane.point Z = ThreePlane.frame
      (NormedSpace.exp (oper (ThreePlane.Index 2) (fromBlocks 0 (-Zᵀ) Z 0))) := rfl

-- On the model in oriented_unit, equality of frames in the quotient
-- means orientation-preserving equivalence. The distance minimizes
-- the Frobenius norm of the generating 5 by 3 block divided by π.
example {U : Type} [MetricSpace U] (P : ThreePlane.Ordered 2 → U) :
    Framed (Real.pi^2) P ↔
    0 < Real.pi^2 ∧ Function.Surjective P ∧
    (∀ a b, P a = P b ↔ ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, a.val * R = b.val) ∧
    (∀ A : ThreePlane.Ordered 2, ∃ X : ThreePlane.Tangent 2, Same (point X) A.val) ∧
    ∀ X Y : ThreePlane.Tangent 2, IsLeast {l : ℝ | ∃ Z : ThreePlane.Tangent 2,
      Same (ThreePlane.frame (motion X * motion Z)) (point Y) ∧
      l = Real.sqrt ((∑ i, ∑ j, (Z i j)^2) / Real.pi^2)}
        (dist (P (ordered X)) (P (ordered Y))) := by
  constructor
  · intro h
    exact ⟨h.positive, h.onto,
      fun a b => (h.orbits a b).trans (Same.action a.property b.property), h.sections, h.distance⟩
  · rintro ⟨hr,ho,h,hs,hd⟩
    exact ⟨hr,ho,fun a b => (h a b).trans (Same.action a.property b.property).symm,hs,hd⟩

end Normalization
end
end Paper03Models
