# Frobenius7 · A quartic and a twisted cubic over $\mathbb F_7$

[Main theorem](BN/Main.lean) · [Single-file proof](Standalone/Frobenius7.lean) · [中文说明](README.zh-CN.md)

This repository gives a candidate counterexample to the degree bound in
[Berardini and Nardi, Conjecture 1, p. 12](https://arxiv.org/pdf/2111.09578v2#page=12).
Lean 4 verifies the coordinate statement `BN.counterexample : ¬ BN.DegreePrediction7`.

In projective coordinates $[W:X:Y:Z]$ consider the quartic $S=V(F)$ and the twisted cubic $T$ given by

$$
F=WX^3-ZY^3+(W^2-Z^2)(WZ-2XY),\qquad
T([s:t])=[s^3:s^2t:st^2:t^3].
$$

Write $H=\sum_{U\in\{W,X,Y,Z\}} U^7\partial_U F$.
The proposed counterexample has a smooth, geometrically integral, Frobenius classical surface $S$.
The curve $T$ is a nonplanar Frobenius classical component of $V(F,H)$.
Its degree is **3**, while the conjecture would require **strictly more than 7**.

## Reproduce the check

Install Git and [elan](https://github.com/leanprover/elan). The repository pins Lean 4.36.0
and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The [Lake manifest](lake-manifest.json) pins the transitive dependencies.
The first run needs network access for the toolchain, sources and cache.

```sh
git clone https://github.com/mdyy-code/frobenius7-lean.git
cd frobenius7-lean
python verify.py --fetch
```

Use Python 3.9+ (or `python3`). The [verification script](verify.py) uses only the
standard library. It compares the eight proof bodies and their external imports with the
single-file edition, fetches the required Mathlib cache with `--fetch`, builds the modules
and checks the eight `#print axioms` reports in each edition. For later runs with dependencies
in place, use `python verify.py`.

To check directly with Lake, run these commands in the repository root. The first
command downloads the full Mathlib cache and can be skipped if it is already present.

```sh
lake exe cache get
lake build BN.Main
lake env lean -DwarningAsError=true BN/Main.lean
lake env lean -DwarningAsError=true Standalone/Frobenius7.lean
```

The two editions define the same names. Check them separately. The expected main report is

```text
'BN.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What the proof verifies

Start with `QuarticCase`, `example_over_F7` and `DegreePrediction7` in
[BN/Main.lean](BN/Main.lean). The equation has coefficients in `ZMod 7` and the
geometric tests run over `AlgebraicClosure (ZMod 7)`.

| Question | Where to check |
| --- | --- |
| Is the surface smooth and geometrically integral? | [Smooth](BN/Smooth.lean), [Quartic](BN/Quartic.lean) and [Integral](BN/Integral.lean) verify the Jacobian criterion on the cone, compute the formal partials and prove polynomial irreducibility. |
| Is the surface Frobenius classical? | [Main](BN/Main.lean) proves $F\nmid H$ using a point established in [Component](BN/Component.lean). |
| Why is the cubic a component? | [Cubic](BN/Cubic.lean) proves irreducibility. [Component](BN/Component.lean) proves containment and maximality by eliminating two variables on an open set meeting the cubic. |
| How is its degree measured? | [Param](BN/Param.lean) gives the two affine charts and projective injectivity. [Degree](BN/Degree.lean) counts hyperplane roots with multiplicities, including the point at infinity. |
| Why is the curve Frobenius classical? | [Degree](BN/Degree.lean) computes the determinant using Hasse derivatives. On the first chart it equals $(t^7-t)^3$, which is nonzero for some $t$ in the algebraic closure. |

### Scope and status

`BN.DegreePrediction7` specializes the proposed bound to smooth quartics over
$\mathbb F_7$ and the standard twisted cubic. The development uses polynomial
vanishing on affine cones, the projective Jacobian test and an explicit hyperplane
section count. The passage from those criteria to the paper's projective formulation,
including smoothness implying normality, is left to the mathematical reader.
No general equivalence with a scheme-theoretic formulation is formalized.

This is a research artifact awaiting independent review. Priority and novelty are
unconfirmed. OpenAI ChatGPT/Codex was used extensively in selecting the problem,
finding the example, developing the argument, writing the Lean proofs and preparing
the documentation. Corrections to the mathematics or its formal interpretation are welcome.
