# The Consecutive-Prime Gap Characterization Theorem (Lean 4)

[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1%20%7C%20v4.37.0--rc2-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-zero%20sorry-brightgreen)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

Formally verified in Lean 4 / Mathlib with **zero `sorry`**, **zero warnings**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`), tested on both Lean `v4.33.1` and Lean `v4.37.0-rc2`.

## Main Theorem

Let $\varphi$ be Euler's totient, $\psi(n) = n\prod_{r\mid n}(1 + r^{-1})$ be Dedekind's psi function, and $J_2(n) = n^2\prod_{r\mid n}(1 - r^{-2})$ be the Jordan totient of order $2$. For any integers $2 \le p < q$:

$$\left(\forall n \ge 1,\quad (p+1)(q+1)\frac{n}{\psi(n)} + pq\frac{J_2(n)}{n^2} \;\le\; \big((p+1)(q+1) - 1\big)\frac{\varphi(n)}{n} + (pq + 1)\right)$$
$$\Longleftrightarrow\qquad \text{there is no prime strictly between } p \text{ and } q.$$

For consecutive primes $(p, q)$, equality holds iff $n = 1$, $n = p^a$, or $n = q^b$ ($a, b \ge 1$), and the bound holds *a fortiori* with $\sigma_1(n)$ replacing $\psi(n)$.

![Grid of pairs (p, q) up to 41 showing exact prime-gap equivalence](figures/prime-gap-grid.svg)
*For each pair $2 \le p < q \le 41$, a filled cell means the inequality holds for every $n$ tested. The filled cells are exactly the pairs with no prime strictly between $p$ and $q$.*

### Proof Idea

- **Necessity ($\Rightarrow$):** Evaluating at a prime $n = r$ yields the exact residual $\frac{(r - p)(r - q)}{r^2(r + 1)}$, which is strictly negative for $p < r < q$.
- **Sufficiency ($\Leftarrow$):** Inducting on the finite set $S$ of prime factors of $n$ and using $v = u \cdot w \implies u \ge v$ and $w \ge v$, inserting a prime $r \notin S$ changes $(\text{RHS} - \text{LHS})$ by at least
  $$v \cdot \frac{(r - p)(r - q)}{r^2(r + 1)} \ge 0$$
  whenever $r \le p$ or $r \ge q$.

## Exported Theorems

| Theorem | Statement | Location |
|---|---|---|
| `prime_gap_3d_real_finset` | Master inequality for arbitrary finite real sets disjoint from $(P, Q)$ | [`PrimeGapCharacterization.lean`](PrimeGapCharacterization.lean) |
| `prime_gap_3d_euler_prod` | Generalized $k$-th power Euler-product form ($k \ge 1$) | [`PrimeGapCharacterization.lean`](PrimeGapCharacterization.lean) |
| `prime_gap_3d_iff` | Exact `↔` characterization of prime-free intervals $(p, q)$ | [`PrimeGapCharacterization.lean`](PrimeGapCharacterization.lean) |
| `prime_gap_3d_two_three` | Concrete $(2, 3)$ facet: $12\frac{n}{\psi(n)} + 6\frac{J_2(n)}{n^2} \le 11\frac{\varphi(n)}{n} + 7$ | [`PrimeGapCharacterization.lean`](PrimeGapCharacterization.lean) |
| `prime_gap_3d_three_five` | Concrete $(3, 5)$ facet: $24\frac{n}{\psi(n)} + 15\frac{J_2(n)}{n^2} \le 23\frac{\varphi(n)}{n} + 16$ | [`PrimeGapCharacterization.lean`](PrimeGapCharacterization.lean) |

## Verification

```bash
lake exe cache get
lake build PrimeGapCharacterization
lake env lean Audit.lean
```

## License

Copyright 2026 **Superexponential AI Labs**. Licensed under the [Apache License, Version 2.0](LICENSE).
