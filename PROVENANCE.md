# Provenance

This work was done clean-room. I did not open, search for, or read any existing Lean proof of
Erdős Problem 803. That includes:
* the plby/lean-proofs and palomar-registry links in the Formal Conjectures file's `formal_proof`
  attributes;
* the JSP award PRs and issues;
* GitHub repos about Erdős 803.

No web search was made.

## Sources used

* **Formal Conjectures** (google-deepmind/formal-conjectures, Apache-2.0):
  * `FormalConjectures/ErdosProblems/803.lean` at upstream commit
    `d4399c9755950c03b62b547218037120d8d73865`. Source of the theorem statement, copied verbatim.
  * `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Balanced.lean`. Source of the definition
    of `IsBalanced`, copied verbatim with attribution. This file is identical in the verifier's
    vendored copy, commit `6adcbe13…`.
* **JSP awards catalog** (TheJustinSunPrize/awards, `problems/catalog-0601-0700.md`, entry
  JSP-000660). Used to check that the statement matches the problem.
* **Mathlib** at `065356127b1dc0016f66b7283ce0ce2c4055aa55` (v4.35.0-rc2), with Lean
  `v4.35.0-rc2`. These are the versions in the verifier workspace.
* **Standard literature, from memory only.** No paper was opened during this work.
  * The edge-maximal construction is the classical Erdős–Sachs idea for graphs of large girth.
  * The other references in README.md are for context.

## Proof

The Lean proof in `Erdos803/Main.lean` was written from scratch for this repo. That includes the
"`g`-sparse" formulation, which avoids walks and cycles, and the shortcut that uses the fixed-`m`
quantifier order. The triage of the four candidates is in `../TRIAGE.md`.
