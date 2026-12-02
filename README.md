# A proof of Hambleton’s Conjecture 2.1

A binomial difference introduced by Samuel A. Hambleton detects the least prime divisor of an odd integer.
The proof shows why its residue stays nonzero in the range Hambleton conjectured.
In that range, the difference has **exactly one fewer factor of $p$ than $n$**, where $p$ is the least prime divisor.
The [Lean proof](lean/Hambleton.lean) checks the original conjecture and the stronger valuation result.
The [companion proof](lean/HambletonBeyond.lean) characterises exactly when the residue is zero beyond that range.

The [visual walkthrough](GUIDE.md) shows where the theorem applies, how the residues change, and where the prime factor enters the proof.

## What Hambleton asked

For odd $n \gt 1$ and $0\le r\le (n-1)/2$, put $m=(n-1)/2$, $s=\lfloor r/2\rfloor$, and $t=r-s=\lceil r/2\rceil$. Define

$$
\beta(n,r)=(-1)^s\binom{m-t}{s}-(-2)^r\binom mr,
\qquad
\alpha(n,r)=\beta(n,r)\bmod n,
$$

Here $\alpha$ is the least nonnegative residue. Hambleton obtained $\beta$ by comparing coefficients
of two polynomials arising from Pell conics. He proved that $\alpha(n,r)=0$ for $r \lt p$ and that
$\alpha(n,p)=n/p$ when $p$ is the least prime divisor.
**Conjecture 2.1** asserts that $\alpha(n,r) \gt 0$ whenever $2\sqrt{n} \lt 3p$ and $p \lt r \lt \sqrt{n}$.
Together these statements justify his bisection search for $p$. [Hambleton’s 2011 preprint](https://arxiv.org/abs/1107.5709)

## Proof

We work locally. Let $p$ be any prime divisor of odd $n$, and assume

$$
2r+1\le n,\qquad p\le r,\qquad 2r \lt 3p+1.
$$

### Clear the factorial

Split the first $r$ odd constants at $t$, and shift each by $x$.

$$
V(x)=\prod_{i=0}^{t-1}(2i+1-x),\qquad
U(x)=\prod_{i=t}^{r-1}(2i+1-x).
$$

At $x=n$ each factor is $-2(m-i)$. The products are falling factorials, so

$$
U(n)=(-2)^s s!\binom{m-t}{s},
\qquad
U(n)V(n)=(-2)^r r!\binom mr.
$$

The odd factors of $r!$ multiply to $V(0)$, and the even factors multiply to $2^s s!$. Thus $U(n)V(0)=r!(-1)^s\binom{m-t}{s}$. Subtracting the two terms gives the exact integer identity

$$
r!\,\beta(n,r)=U(n)\bigl(V(0)-V(n)\bigr).
$$

### Isolate the multiple of $p$

The odd constants range from $1$ to $2r-1 \lt 3p$. The only multiple of $p$ among them is $p$, since $2p$ is even. The largest odd constant in $V$ is the largest odd integer at most $r$, so $p$ lies in $V$. Write $V(x)=(p-x)W(x)$. Every factor of $W(n)$ and $U(n)$ is prime to $p$, since shifting by $n$ preserves its residue modulo $p$.

Reducing each factor of $W(n)$ modulo $n$ gives $W(n)-W(0)=nZ$. Hence

$$
V(0)-V(n)=pW(0)-(p-n)W(n)
          =n\bigl(W(n)-pZ\bigr).
$$

The quantity $W(n)-pZ$ is congruent to $W(n)$ modulo $p$ and is therefore prime to $p$. We obtain the certificate

$$
\boxed{r!\,\beta(n,r)=nC,\qquad p\nmid C},
\qquad C=U(n)\bigl(W(n)-pZ\bigr).
$$

If $\beta(n,r)=na$, cancellation gives $C=r!a$, which contradicts $p\nmid C$ because $p\le r$. Moreover, the bounds imply $r \lt 2p$, so $p$ occurs once in $r!$. Taking $p$-adic valuations in the certificate yields $v_p(\beta(n,r))=v_p(n)-1$.

### Recover Conjecture 2.1

The original hypotheses give $2r \lt 2\sqrt{n} \lt 3p$ and $r^2 \lt n$. Since $r \gt p\ge3$, we have $2r\le r^2$, so $2r+1\le n$. The local theorem applies and the least nonnegative residue is positive.

The first excluded local endpoint can fail. With $n=27$, $p=3$, and $r=5=(3p+1)/2$, the residue is zero. At that index $3p=9$ has entered the odd product.

## When the residue is zero

Let $p$ be the least prime divisor of odd $n \gt 1$ and keep $2r+1\le n$.
**For $r \lt 2p$, the residue is zero exactly when no prime divisor $q$ of $n$ lies in the interval**

~~~math
\frac{2r-1}{3} \lt q \le r.
~~~

Each prime $q$ in the interval accounts for one factor missing from the gcd.
Divide $n$ by the product of those distinct primes to get $\gcd(n,\beta(n,r))$.
The factorial removes one copy of each prime divisor $q\le r$. The upper product replaces it once $3q\le 2r-1$.
For $n=91$, the interval contains no prime divisor at $r=11$ or $12$, so both residues are zero.
At $r=13$, it contains $13$, and the gcd is $7$.

**For every index in the binomial domain**, take each prime $q$ dividing $n$ and put $e=v_q(n)$.
The residue is zero exactly when all of these congruences hold:

~~~math
V(0)\equiv V(n)\pmod{q^{\max(0,\,e+v_q(r!)-v_q(U(n)))}}.
~~~

The exponent comes from requiring $e+v_q(r!)$ copies of $q$ in the cleared product and counting
how many $U(n)$ already supplies. The [guide](GUIDE.md#9-when-the-residue-is-zero-beyond-hambletons-range)
proves both rules and shows how to check the remaining congruence using selected odd factors.

## The exact residue for balanced composites

Suppose $n$ is odd and composite, $p$ is its least prime divisor, and $2\sqrt{n} \lt 3p$. For $r=p+k\le\lfloor\sqrt{n}\rfloor$ with $k\ge0$, the same certificate gives

$$
\boxed{\alpha(n,p+k)=\frac{n}{p}
       \left(2^{-k}\binom{2k}{k}\bmod p\right)}.
$$

Here the parenthesis is the least nonnegative residue, and the inverse of $2^k$ is taken modulo $p$. At $k=0$, the formula gives Hambleton’s $n/p$.

The balance bound gives $n \lt 9p^2/4 \lt p^3$, so $n=pq$ for a prime $q\ge p$. If $q \gt p$, then
$r\le\sqrt{pq} \lt q$. Thus $A=r!/p$ is prime to $n$ and the certificate reads $A\beta=(n/p)C$.
The residue is $n/p$ times the least residue of $A^{-1}C$ modulo $p$.

In the expression for $C$, reduction modulo $p$ leaves the product of all odd constants except $p$.
The first $p$ odd constants run once through every residue modulo $p$, so their nonzero factors
contribute $(p-1)!$. The remaining $k$ contribute $1\cdot 3\cdots(2k-1)$, with empty product $1$
when $k=0$. Since $A\equiv(p-1)!k!\pmod p$, the quotient is $2^{-k}\binom{2k}{k}$ modulo $p$.

Because $2k \lt p$, this quotient is nonzero modulo $p$. Consequently $\gcd(n,\alpha(n,r))=n/p$ throughout the indicated range. For example, $n=91$ has $p=7$ and $\lfloor\sqrt{n}\rfloor=9$.

| $r$ | $6$ | $7$ | $8$ | $9$ |
| :--- | ---: | ---: | ---: | ---: |
| $\alpha(91,r)$ | $0$ | $13$ | $13$ | $65$ |
| $\gcd(91,\alpha(91,r))$ | $91$ | $13$ | $13$ | $13$ |

One residue evaluation at $r=\lfloor\sqrt{n}\rfloor$ followed by a gcd therefore suffices for these composites. The cost of computing that residue is a separate question. Direct products near $\sqrt{n}$ have a number of factors exponential in the bit length of $n$.

## Check the Lean proof

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root.

~~~sh
cd lean
lake exe cache get Mathlib.Algebra.BigOperators.ModEq Mathlib.Analysis.Real.Sqrt \
  Mathlib.Algebra.BigOperators.Group.Finset.Piecewise Mathlib.Data.Nat.Choose.Basic \
  Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.Nat.Prime.Factorial Mathlib.Data.Nat.Prime.Int \
  Mathlib.NumberTheory.Padics.PadicVal.Basic Mathlib.Tactic.IntervalCases \
  Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build
lake env leanchecker Hambleton
lake env leanchecker HambletonBeyond
~~~

The project pins Lean 4.36.0 and Mathlib v4.36.0.
[Hambleton.lean](lean/Hambleton.lean) proves the original results, and
[HambletonBeyond.lean](lean/HambletonBeyond.lean) proves the two vanishing criteria.

| Declaration | Statement |
| :--- | :--- |
| `product_identity` | Clearing the factorial gives $U(n)(V(0)-V(n))$. |
| `local_certificate` | The cleared difference is $nC$ with $p\nmid C$. |
| `local_nonvanishing`, `local_valuation` | The signed difference is indivisible by $n$ and has valuation $v_p(n)-1$. |
| `conjecture_2_1` | Hambleton’s statement with real square roots and the least prime divisor. |
| `first_excluded_endpoint` | $\alpha(27,5)=0$. |
| `alpha_eq_zero_iff_no_prime_in_interval` | The exact interval rule for $r \lt 2p$. |
| `alpha_eq_zero_iff_prime_power_checks` | The prime-power test for the full binomial domain. |

The axiom audit reports only Lean’s standard axioms. The written proofs of the gcd formula and
the reduction to selected factors are in the [guide](GUIDE.md#9-when-the-residue-is-zero-beyond-hambletons-range).
The balanced-composite residue formula is proved above.

## License

The original proof text and Lean code are released under the [CC0 1.0 Universal public domain dedication](LICENSE).
Mathlib and the other dependencies carry their own licenses.
