# Lean 4 formalization

A machine-checked proof of the `n ≥ 4` counterexample (Theorem B) from the
paper, in Lean 4 against mathlib.

## Scope — read this before citing

**What is machine-checked here.** Writing `S x = ∑ⱼ xⱼ sin xⱼ` and `M` for
the set of minimal directions:

| Theorem | Statement | Paper |
|---|---|---|
| `xstar_sum` | `∑ⱼ x*ⱼ = 0` | Thm B, Step 1 |
| `xstar_minimal` | `x* ∈ M` | Thm B, Step 2 |
| `S_xstar_closed_form` | `S(x*) = 2(6−2π) cos 2 sin 4` | Thm B, Step 3 |
| `S_xstar_neg` | `S(x*) < 0` | Thm B, Step 3 |
| `counterexample` | the three conjoined | Thm B, `n = 4` |
| `counterexample_pad` | the same for every `n = 4 + m` | Thm B, Step 4 |

**What is *not* machine-checked.** Theorem A — the large-time reduction that
identifies `sign S` as the obstruction to geodesic monotonicity of the heat
kernel — is **not** formalized. It requires the Weyl character formula and
heat kernels on compact Lie groups, and mathlib currently has neither.
Theorems C and D are likewise not formalized.

So this directory certifies the *arithmetic core* that Theorem A consumes.
It is **not** a formalization of the paper.

> Please do not describe the paper as "formally verified."
> The accurate statement is: *the `n ≥ 4` counterexample is machine-checked
> in Lean 4.*

## Why it is worth having

The counterexample is the paper's one unconditional, self-contained claim,
and it is exactly the kind of claim a referee must check by hand: a specific
vector, a membership in a polytope cut out by infinitely many inequalities,
and a sign. Lean checks all three with no numerical evaluation whatsoever —
every sign is derived from `3 < π < 4` alone, via mathlib's
`Real.pi_gt_three` and `Real.pi_lt_four`.

The formalization is in one respect *stronger* than the paper. The paper
establishes `x* ∈ M` by invoking the cutoff lemma (`|ν|² < 2.68` leaves only
the roots) and then checking the spread. The Lean proof does not use the
cutoff lemma at all: `isMinimalDirection_of_centered` shows that if every
coordinate of `x` lies within `π` of a common centre, then *every* one of the
infinitely many constraints holds, because `∑ νⱼ = 0` permits recentring and
`|m| ≤ m²` for integers. For `x*` the centre is `c = 2 − π`. So `xstar_minimal`
does not depend on the cutoff lemma being correctly stated, and the padding
argument becomes immediate.

## Non-vacuity

A formalization is worthless if the predicate it verifies is trivially true.
Two theorems rule that out:

- `not_isMinimalDirection_four` — `(4,−4,0,0) ∉ M`, so `IsMinimalDirection`
  is a real constraint, not a tautology.
- `S_pos_somewhere` — `S(1,−1,0,0) = 2 sin 1 > 0`, so `S` is not everywhere
  negative and `S_xstar_neg` says something about `x*`.

## Build

```
lake exe cache get     # download mathlib binaries (~2 GB)
lake build
```

Requires [elan](https://github.com/leanprover/elan). The toolchain
(`leanprover/lean4:v4.32.2`) and the mathlib revision (tag `v4.32.2`) are
pinned in `lean-toolchain` and `lake-manifest.json`, so the build is
reproducible.

## Audit

The proofs contain no `sorry`, no `native_decide`, and no appeal to
floating-point arithmetic. To confirm this yourself:

```
lake env lean Audit.lean
```

Every theorem must report exactly

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

— the three standard axioms of Lean's type theory. Any occurrence of
`sorryAx` would mean a proof is incomplete; any occurrence of
`Lean.trustCompiler` would mean a result was obtained by compiled
evaluation rather than by proof. Neither appears.

Verified output at the time of writing: 13 theorems, all three-axiom clean.
