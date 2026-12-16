# Complete Resolution of the Audenaert-Kittaneh Singular-Value Problem for Crossed-Heinz Means

**Author:** Lluis Eriksson  
**License:** MIT  

This repository contains the complete paper (`paper/main.tex`, `paper/main.pdf`) and four independent verification layers resolving **Audenaert and Kittaneh (2012/2017), Problem 4** (`arXiv:1201.5232`; *Banach Center Publications* 112, 2017):

> Given positive semidefinite matrices $A, B \in M_n^+(\mathbb{C})$ and $p > 0$, is it true that
> $$\sigma_i\bigl(A^p B^{1-p} + B^p A^{1-p}\bigr) \le \sigma_i(A + B)$$
> for every $i = 1, \dots, n$?

## Summary of Main Theorems

1. **Theorem 1.1 (Complete resolution of Audenaert-Kittaneh Problem 4):**
   - Positive regime: equality at $p = 1$, $n = 1$ with $p \in (0, 1)$, and $i = 1$ with $p \in (0, 1)$ for all $n \ge 1$.
   - Complete refutation with unbounded blow-up for all $n \ge 2$, $2 \le i \le n$, and $p \in (0, 1)$, with explicit finite rational strictly positive-definite witnesses (including a pure-integer witness $W_1$ at $p = 1/2$ certifying $\sigma_2(C_{1/2}) > 1105 > 432 > \sigma_2(A + B)$, lifted to all $n \ge 2, 2 \le i \le n$, plus exact rational witnesses for $p \in \{1/3, 1/4, 2/5\}$).
   - Unbounded blow-up for all $p > 1$, all $n \ge 1$, and all $1 \le i \le n$ (for $A, B \succ 0$).
2. **Theorem 1.2 (Sharp shifted-index phase transition):** For $p \in (0, 1)$, $i = 2j - 1$ is the exact phase boundary: unbounded blow-up holds for every $j \ge 2$, $1 \le i \le 2j - 2$, and every fixed $n \ge \max(i, j)$, whereas $\sigma_i(C_p(A, B)) \le 2\max(p, 1 - p)\,\sigma_j(A + B)$ holds for every $j \ge 1$ and $i \ge 2j - 1$ (with exact optimal constant $1$ at $p = 1/2$ and at $j = 1$).
3. **Theorem 1.3 (Universal geometric-mean ceiling and dimension-3 separation):** $\sigma_j(C_p(A, B)) \le \sqrt{\sigma_1(A + B)\,\sigma_j(A + B)}$ holds with exact constant $1$ for all $n \ge 1$, $1 \le j \le n$, and $p \in (0, 1)$ (self-contained proof), with sharp exponent $1/2$ at $p = 1/2$ (golden-ratio asymptotic constant $\phi^{-5/2}$), while an explicit $3 \times 3$ rational PD Cayley witness $W_5$ at $p = 1/4$ refutes the sharper exponent-$\min(p, 1 - p)$ ceiling ($\sigma_3(C_{1/4})^4 > 358^4 = 16426010896 > 12177216000 = 261000 \cdot 36^3 > \sigma_1(A + B)\,\sigma_3(A + B)^3$).
4. **Theorem 1.4 (Exact $2 \times 2$ spectral-projection compression and separation from $H_p$):** $|\langle C_p(A, B) u_2, u_2 \rangle| \le \lambda_2(A + B)$ for all $A, B \in M_2^+(\mathbb{C})$ and $p \in [0, 1]$, and unbounded separation $\sup_{A, B \succ 0} \sigma_i(C_p)/\sigma_i(H_p) = +\infty$ for all $n \ge 2$, $2 \le i \le n$, $p \in (0, 1)$ (certified factor $> 1105/4 > 276$ on $W_1$).

## Verification Layers

```bash
# Layer 1: Zero-float exact rational certificate over Q (AST audited: (0, 0, 0) floats)
python verify/verify_zero_float.py

# Layer 2: 50-digit arbitrary-precision cross-check (mpmath)
PYTHONPATH=verify python verify/hp_check.py

# Layer 3: Adversarial pytest suite + paper constant parity (-W error)
pytest -W error -v tests/test_verification.py

# Layer 4: Pure Init-only Lean 4.36.0 formalization (-DwarningAsError=true, axioms <= {propext, Quot.sound})
cd lean && lake build && lake env lean AuditAxioms.lean
```

## Lean 4 Formalization Scope

The Lean 4.36.0 (`Init`-only) package in `lean/CrossedHeinz/` certifies the exact algebraic identities, rational orthogonalities ($U_2 \in O(2, \mathbb{Q})$, $U_3 \in SO(3, \mathbb{Q})$), pure-integer $W_1$ matrix/PD/Gram/eigenvalue/Heinz/lift certificates, $p > 1$ witnesses, $W_5$ fourth-power margin, shifted-index direct-sum counting, and the universal algebraic core lemmas behind Theorems 1.3 and 1.4. All 17 declarations depend only on standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$ with zero `sorry`, zero `admit`, and zero `native_decide`. Analytic limit, continuity, Lowner-Heinz, and variational steps are proved in full in `paper/main.tex`.
