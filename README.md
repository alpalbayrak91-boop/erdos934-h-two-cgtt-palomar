# Erdős Problem 934 for t = 2 in Lean 4: 2K2-free graphs of maximum degree d have at most 5d²/4 edges

This repository contains a machine-checked Lean 4 / Mathlib proof of
`Erdos934.erdos_934.variants.h_two` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/ErdosProblems/934.lean)
(tagged `research solved` there, with a `sorry` body):

$$h_2(d) \le \tfrac54 d^2 + 1 \text{ for all } d, \qquad h_2(d) = \tfrac54 d^2 + 1 \text{ for even } d,$$

where $h_t(d)$ is the least $m$ such that every graph with maximum degree at most $d$ and at least
$m$ edges has two edges at distance at least $t$ ([Erdős Problem 934](https://www.erdosproblems.com/934)).
For $t = 2$ this is the statement that a $2K_2$-free graph of maximum degree $d$ has at most
$5d^2/4$ edges, sharp for even $d$. It was conjectured by Erdős and Nešetřil and by Bermond, Bond,
Paoli and Peyrat, and proved by F. R. K. Chung, A. Gyárfás, Z. Tuza and W. T. Trotter,
*The maximum number of edges in $2K_2$-free graphs of bounded degree*, Discrete Math. 81 (1990),
129–135, [doi:10.1016/0012-365X(90)90144-7](https://doi.org/10.1016/0012-365X(90)90144-7).

## Layout

| File | Content |
|---|---|
| `Challenge.lean` | `HasFarEdges`, `h` and the statement, copied verbatim from formal-conjectures, with `sorry` |
| `Solution.lean` | the same declarations with a complete proof |
| `comparator.json` | Comparator configuration (axioms `propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | provenance, scope, automation and fidelity metadata (v0.4) |

## Proof outline

- **Lower bound (even $d$).** The balanced blow-up of $C_5$ with parts of size $d/2$ is $2K_2$-free,
  $d$-regular and has $5d^2/4$ edges (`c5Blowup_is2K2Free`, `c5Blowup_degree`, `c5Blowup_edge_card`).
- **Upper bound.** Having two edges at distance at least $2$ is equivalent to containing an induced
  $2K_2$ (`is2K2Free_iff_not_hasFarEdges`). For a $2K_2$-free graph of maximum degree $d$ without
  isolated vertices, the proof splits on the size $p$ of a maximum clique: $p \ge 5$, $p = 4$ and
  $p = 3$ (`case_p_ge_5`, `case_p_eq_4`, `case_p_eq_3`), and the triangle-free case, which is
  handled separately for bipartite and non-bipartite graphs (`card_edges_le_of_bipartite`,
  `card_edges_le_of_triangle_free_nonbipartite`). The combined bound is
  `card_edges_le_five_quarters`.

## Checking

```
lake exe cache get
lake build
```

Palomar's Comparator check (Lean default kernel, NanoDa, con-ron) accepts `Solution` against
`Challenge` with Lean `v4.37.0-rc1` and Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.

## Provenance

The Lean proof was written by AI agents (Gemini and Claude) under the direction of the maintainer
and mechanically checked; no human has reviewed the proof line by line. See `formalization.yaml`.
Licence: Apache-2.0.
