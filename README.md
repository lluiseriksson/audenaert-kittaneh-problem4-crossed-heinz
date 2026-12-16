# Complete Resolution of the Audenaert-Kittaneh Singular-Value Problem and Exact Exponent Phase Transitions for Crossed-Heinz Means

**Author:** Lluis Eriksson  
**License:** MIT  

This repository contains the complete paper (`paper/main.tex`, `paper/main.pdf`) and four independent verification layers resolving **Audenaert and Kittaneh (2012/2017), Problem 4** (`arXiv:1201.5232`, Section 4; *Banach Center Publications* 112, 2017) and establishing the complete exponent, shifted-index, and spectral-compression phase transitions for the crossed-Heinz sum $C_p(A, B) = A^p B^{1-p} + B^p A^{1-p}$.

## Summary of Main Theorems

1. **Theorem 1.1 (Complete resolution of Audenaert-Kittaneh Problem 4):** Positive regime ($p = 1$, $n = 1$ with $p \in (0, 1)$, and $i = 1$ with $p \in (0, 1)$), complete refutation with unbounded blow-up for all $n \ge 2$, $2 \le i \le n$, $p \in (0, 1)$ (with explicit finite rational PD witnesses $W_1$ through $W_4$, including pure-integer $W_1$ lifted to all $n \ge 2, 2 \le i \le n$), and immediate scalar blow-up for $p > 1$ ($W_6, W_7$).
2. **Theorem 1.2 (Complete three-regime spectral-condition exponent phase transition):** Across all $n \ge 1$, $1 \le j \le n$, and $p \in (0, 1)$, the optimal exponent $\alpha^*(n, j, p)$ in $\sigma_j(C_p) \le C\,\sigma_1(A + B)^\alpha \sigma_j(A + B)^{1-\alpha}$ obeys:
   - $j = 1$: $\alpha^*(n, 1, p) = 0$ (sharp constant $1$);
   - $j = 2$ (all $n \ge 2$): $\alpha^*(n, 2, p) = \min(p, 1 - p)$ (universal upper bound $\sigma_2(C_p) \le 8\,\sigma_1^{\min(p,1-p)}\sigma_2^{\max(p,1-p)}$ + sharp rank-one lower bound);
   - $3 \le j \le n$ (all $n \ge 3$): $\alpha^*(n, j, p) = 1/2$ independently of $p \in (0, 1)$ (self-contained universal geometric-mean ceiling $\sigma_j(C_p) \le \sqrt{\sigma_1\sigma_j}$ with sharp constant $1$, matched for every $p \in (0, 1)$ by a tilted-plane singular-$2\times 2$ construction, plus explicit rational $3 \times 3$ Cayley witness $W_5$ at $p = 1/4$).
3. **Theorem 1.3 (Exact shifted-index boundedness threshold):** For $p \in (0, 1)$, $i = 2j - 1$ is the exact boundedness threshold: unbounded blow-up holds for every $j \ge 2$, $1 \le i \le 2j - 2$, and every fixed $n \ge \max(i, j)$, whereas $\sigma_i(C_p) \le 2\max(p, 1 - p)\,\sigma_j(A + B)$ holds for every $i \ge 2j - 1$ (with exact constant $1$ at $p = 1/2$ and at $j = 1$).
4. **Theorem 1.4 (Sharp dimension-2 threshold for eigenbasis compression and separation from $H_p$):** $|\langle C_p u_j, u_j \rangle| \le \lambda_j(A + B)$ holds universally for $n = 2$, all $p \in [0, 1]$ (and for all $n \ge 1$ at $p = 1/2$), whereas for every $n \ge 3$, $3 \le j \le n$, and $p \in (0, 1) \setminus \{1/2\}$ it blows up at rate $t^{|1/2 - p|}$ with certified rational $3 \times 3$ witness $W_8$ at $p = 1/4$ ($|\langle C_{1/4} u_3, u_3 \rangle| / \lambda_3 > 3$).

## Verification Layers

```bash
python verify/verify_zero_float.py
PYTHONPATH=verify python verify/hp_check.py
pytest -W error -v tests/test_verification.py
cd lean && lake build && lake env lean AuditAxioms.lean
```

The Lean 4.36.0 (`Init`-only) package formalizes integer/rational matrix certificates ($W_1, W_5, W_6, W_7, W_8$) and core algebraic identities under standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$; all analytic proofs live in `paper/main.tex`.
