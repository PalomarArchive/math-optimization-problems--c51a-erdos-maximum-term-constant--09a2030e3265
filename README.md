# Erdős Maximum-Term Constant (`C_51a`)

Lean 4.36.0 (+ Mathlib v4.36.0) formalizations of bounds on the Erdős maximum-term constant $C_{51a}$ ([`teorth/optimizationproblems` constant `51a`](https://teorth.github.io/optimizationproblems/constants/51a.html), Erdős Problem #513).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $C_{51a} \ge 58507881967451358 / 10^{17}$ | `C51a.c51a_erdos_max_term_lower_bound` | `lower-bound-lean/comparator.json` |

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for mathematical background, proof architecture, scope, and build instructions.

## Building

```bash
cd lower-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
