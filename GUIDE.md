# A visual walkthrough of Hambleton’s binomial conjecture

**Static edition · 2 December 2026**

This walkthrough connects three things: **where the theorem applies**, **what the remainders do**, and **why the proof works**. It uses exact small examples so that every number can be checked.

The subject is Conjecture 2.1 in Samuel A. Hambleton’s 2011 preprint, *A binomial identity on the least prime factor of an integer* [1]. The argument proves a stronger local nondivisibility statement. The [Lean proof](lean/Hambleton.lean) checks the conjecture, the local theorem, and the exact valuation result.

[Section 9](#9-when-the-residue-is-zero-beyond-hambletons-range) characterises when the residue is zero.
The [companion Lean proof](lean/HambletonBeyond.lean) verifies the interval rule and the full-range prime-power test.

## Using this document

The four figures are stored in [`assets/`](assets/). The [editable SVGs](assets/vector/), [exact numerical data](assets/figure_data.json), and [figure generator](assets/generate_figures.py) are available alongside them. The two Mermaid diagrams appear inline on GitHub, and the surrounding text explains their logic.

---

## 1. The quantities we are looking at

The central distinction is between **a factor** and **an index**.

| Symbol | Meaning |
|---|---|
| $n$ | The odd integer being studied. |
| $p$ | A prime dividing $n$; in the paper’s conjecture it is the smallest prime divisor. |
| $r$ | An integer index we choose when evaluating the binomial expression. |
| $\beta(n,r)$ | Hambleton’s signed binomial expression, defined in Appendix A. It may be negative. |
| $\alpha(n,r)$ | The least nonnegative remainder of $\beta(n,r)$ modulo $n$. |
| $v_p(z)$ | The number of copies of $p$ dividing a nonzero integer $z$. |

The remainder satisfies

$$
0 \le \alpha(n,r) \lt n.
$$

Its interpretation is simple:

$$
\alpha(n,r)=0
\quad\Longleftrightarrow\quad
n\mid\beta(n,r).
$$

Therefore, the claim $\alpha(n,r) \gt 0$ means **the expression is not divisible by $n$**. It does not mean the signed integer $\beta(n,r)$ is positive.

The examples use known factorizations to reveal the structure of the proof. We will mainly use

$$
91=7\cdot13
$$

and the prime power

$$
27=3^3.
$$

## 2. The map: where the theorem lives

### Turn the inequalities into coordinates

Define

$$
x=\frac{r}{p},
\qquad
y=\frac{\sqrt{n}}{p}.
$$

The horizontal coordinate measures how far the index $r$ has moved relative to the prime $p$.

The vertical coordinate measures how large $\sqrt{n}$ is relative to $p$. For a semiprime $n=pq$,

$$
y^2=\frac qp.
$$

Thus, in the semiprime case, a larger vertical coordinate means the two primes are farther apart in size. This prime-ratio interpretation does not apply to $27=3^3$, although the coordinate $\sqrt{n}/p$ is still well defined.

### The original conjecture is a triangle

Hambleton’s conditions are

~~~math
2\sqrt{n} \lt 3p,
\qquad
p \lt r \lt \sqrt{n}.
~~~

In the new coordinates they become

~~~math
\boxed{1 \lt x \lt y \lt \frac{3}{2}}.
~~~

This is the open triangular region in Figure 1 [1].

### The stronger local theorem is a broader band

The local theorem gives nonvanishing when

$$
p \le r \lt \frac{3p+1}{2},
\qquad
n\ge2r+1.
$$

In the same coordinates this is

$$
\boxed{
1 \le x \lt \frac{3p+1}{2p},
\qquad
y\ge\frac{\sqrt{2px+1}}p.
}
$$

The curved lower boundary is the condition that keeps the binomial coefficients in their ordinary nonnegative-integer range.

![Figure 1. Parameter-space maps for n=91 with p=7 and n=27 with p=3. The original conjecture is the small open triangle. The proved local range is the broader vertical band above the binomial-domain curve.](assets/01_parameter_space.png)

**Figure 1 — How to read the examples.**

For $n=91$ and $p=7$, the square root is approximately $9.539$:

| Index | Original conjecture? | Stronger local theorem? | What this illustrates |
|---:|---|---|---|
| $r=9$ | Yes | Yes | An example covered by both statements. |
| $r=10$ | No: $10 \gt \sqrt{91}$ | Yes | The local theorem proves more than the original conjecture asks. |
| $r=11$ | No | No | The first excluded integer at the upper boundary. |

For $n=27$ and $p=3$, the original balance condition fails because

$$
2\sqrt{27} \gt 9.
$$

Nevertheless, $r=4$ is covered by the stronger local theorem. The next index, $r=5$, is excluded.

### The map is a picture of discrete mathematics

The shading shows inequalities continuously, but valid arithmetic inputs are discrete: $r$ and $n$ are integers, $n$ is odd, and $p$ is a prime divisor of $n$.

Since $p$ is odd, the last permitted integer index is

$$
r_{\mathrm{last}}=\frac{3p-1}{2},
$$

and the first excluded one is

$$
r_{\mathrm{next}}=\frac{3p+1}{2}.
$$

These are consecutive integers. The narrow shaded portion beyond $x=1.5$ does not contain additional integer indices. The labelled dots, not every point of the shaded region, are actual numerical examples.

## 3. The remainders: what nonvanishing looks like

For each chosen index, compute

$$
\alpha(n,r)=\beta(n,r)\bmod n.
$$

In Figure 2, a cross on the zero line means exact divisibility by $n$. A filled point above zero means nondivisibility.

The shaded interval marks the indices for which the local theorem guarantees a nonzero result.

![Figure 2. Exact remainder values for n=91 and n=27 at consecutive integer indices. The theorem's guaranteed integer interval is shaded; values outside it can be zero or nonzero.](assets/02_residue_landscape.png)

**Figure 2 — The theorem guarantees a window, not global monotonicity.**

For $n=91$ and $p=7$:

| $r$ | $\alpha(91,r)$ | $\gcd(91,\beta(91,r))$ |
|---:|---:|---:|
| 7 | 13 | 13 |
| 8 | 13 | 13 |
| 9 | 65 | 13 |
| 10 | 78 | 13 |
| 11 | 0 | 91 |
| 12 | 0 | 91 |
| 13 | 7 | 7 |

The guaranteed interval is $7\le r\le10$. All four remainders are nonzero.

At $r=11$, the remainder becomes zero. At $r=13$, it is nonzero again. Therefore, **leaving the guaranteed interval does not mean that all later remainders vanish**.
These changes are predicted by the [interval rule in Section 9](#below-twice-the-least-prime-divisor).

For $n=27$:

$$
\alpha(27,4)=9,
\qquad
\alpha(27,5)=0.
$$

This gives a compact before-and-after example of the upper boundary. It is not a counterexample to Hambleton’s conjecture, because $n=27$ does not satisfy that conjecture’s balance condition.

The plotted values at still larger indices are exact computations. The boundary diagram below assumes $p \le r \lt 2p$; plotted values beyond that range are not claims of the local theorem.

## 4. The products: where the missing prime factor goes

The binomial expression can be rewritten using two finite products. Set

$$
s=\left\lfloor\frac r2\right\rfloor,
\qquad
t=r-s=\left\lceil\frac r2\right\rceil,
$$

and define

$$
V(X)=\prod_{i=0}^{t-1}(2i+1-X),
\qquad
U(X)=\prod_{i=t}^{r-1}(2i+1-X).
$$

Expanding the binomial coefficients gives the exact identity

$$
\boxed{
r!\,\beta(n,r)=U(n)\bigl(V(0)-V(n)\bigr).
}
$$

The circles in Figure 3 show the odd constants $a$ in these products. Their evaluated factors are $a-n$.

![Figure 3. Odd constants in V and U for n=91 at r=10 and r=11. The constant 7 occurs in V. At r=11, the new constant 21=3p enters U.](assets/03_product_mechanism.png)

**Figure 3 — The first new multiple of the selected prime enters $U$.**

For $n=91$, $p=7$:

| Index | Constants in $V$ | Constants in $U$ |
|---:|---|---|
| $r=10$ | $1,3,5,\mathbf7,9$ | $11,13,15,17,19$ |
| $r=11$ | $1,3,5,\mathbf7,9,11$ | $13,15,17,19,\mathbf{21}$ |

At $r=10$, none of the constants in $U$ is divisible by $7$.

At $r=11$, the constant $21=3p$ enters. Its evaluated factor is

$$
21-91=-70=-7\cdot10,
$$

which supplies a factor of $7$.

The interval bounds explain why this is the critical change. Before that entry, every constant in $U$ is an odd integer strictly between $p$ and $3p$. The only multiple of $p$ strictly between them is $2p$, which is even. Thus no such constant can be divisible by $p$.

Because $p\mid n$, subtracting $n$ preserves divisibility by $p$. This proves that $U(n)$ contains no factor of $p$ throughout the guaranteed interval.

Other primes are not being tracked in this argument. A neutral constant in the figure may still be divisible by some prime other than the selected $p$.

## 5. The counts: exactly one copy is missing

Let

$$
e=v_p(n).
$$

Within the local theorem’s range, three facts hold:

1. $V(0)-V(n)$ contains exactly $e$ copies of $p$.
2. $U(n)$ contains no copies of $p$.
3. $r!$ contains exactly one copy of $p$, because $p \le r \lt 2p$.

Taking prime-factor counts in the product identity gives

$$
\underbrace{1}_{r!}
+
\underbrace{v_p(\beta)}_{\beta}
=
\underbrace{0}_{U(n)}
+
\underbrace{e}_{V(0)-V(n)}.
$$

Therefore,

$$
\boxed{v_p(\beta)=e-1.}
$$

This is the central mechanism: **the expression has one fewer copy of $p$ than $n$ has**, so $n$ cannot divide it.

![Figure 4. Counts of the selected prime before and at the first excluded index. In the guaranteed interval beta has one fewer copy of p than n. At the boundary the new factor in U supplies additional copies.](assets/04_prime_factor_counts.png)

**Figure 4 — The deficit disappears at the shown endpoints.**

For $n=91$, $p=7$:

- At $r=10$, $n$ has one copy of $7$ and $\beta$ has none.
- At $r=11$, $U(n)$ contributes one copy of $7$, and $\beta$ now has one.

For $n=27$, $p=3$:

- At $r=4$, $n$ has three copies of $3$ and $\beta$ has two.
- At $r=5$, the new factor in $U$ is

  $$
  9-27=-18=-2\cdot3^2.
  $$

  It contributes **two copies of $3$**, so $\beta$ has four.

One entering constant can therefore contribute more than one copy of the prime.

A deficit of a prime factor is enough to establish nondivisibility. Removing that deficit does not, by itself, prove divisibility by the whole of $n$: other prime factors may still matter. The exact remainders in Figure 2 confirm that the particular boundary examples shown here do vanish.

### The boundary logic

In this diagram, assume $n$ is odd, $p$ is an odd prime divisor, $n\ge2r+1$, and $p \le r \lt 2p$.

~~~mermaid
flowchart TD
    A["Increase the integer index r"]
    A --> B{"Has the constant 3p entered U?"}
    B -->|"No"| C["U(n) contributes no factor of p"]
    B -->|"Yes"| D["U(n) includes the factor 3p − n"]
    C --> E["β has one fewer copy of p than n"]
    D --> F["The deficit of p is removed"]
    E --> G["The remainder must be nonzero"]
    F --> H["The remainder may be zero or nonzero"]
~~~

## 6. Why the difference has the required prime-factor count

The count for $V(0)-V(n)$ needs an argument; it does not follow just from counting factors in $V(n)$.

The constant $p$ occurs exactly once in $V$. Isolate it:

$$
V(X)=(p-X)W(X).
$$

All the other constants in $W$ are nonzero modulo $p$. Consequently,

$$
p\nmid W(0),
\qquad
W(n)\equiv W(0)\pmod p.
$$

Also, the integer $n$ divides $W(n)-W(0)$: every factor evaluated at $n$ is congruent modulo $n$ to the corresponding factor evaluated at $0$.

Thus, for some integer $Z$,

$$
W(n)-W(0)=nZ.
$$

Now expand:

$$
\begin{aligned}
V(0)-V(n)
&=pW(0)-(p-n)W(n)\\
&=nW(n)-p\bigl(W(n)-W(0)\bigr)\\
&=n\bigl(W(n)-pZ\bigr).
\end{aligned}
$$

The final bracket is nonzero modulo $p$, because it is congruent to $W(n)$.

Therefore $V(0)-V(n)$ contains **exactly the same number of copies of $p$ as $n$**. This establishes the first count used in Figure 4.

## 7. The shortest logical proof

For formalisation, the nondivisibility conclusion can be proved without introducing valuations.

The preceding argument gives an integer $T$ such that

$$
V(0)-V(n)=nT,\qquad p\nmid T.
$$

Since $p\nmid U(n)$, set $C=U(n)T$. Then

$$
\boxed{
r!\,\beta(n,r)=nC,\qquad p\nmid C.
}
$$

Suppose $\beta(n,r)=nk$ for an integer $k$. Cancelling the nonzero integer $n$ gives

$$
r!k=C.
$$

But $p\le r$, so $p\mid r!$, which forces $p\mid C$. This is a contradiction.

~~~mermaid
flowchart TD
    P["Exact product identity"]
    T["The difference equals nT, with p not dividing T"]
    P --> E["Certificate: r!β = nC"]
    T --> E
    U["p divides neither U(n) nor T"] --> C["p does not divide C"]
    E --> H["Suppose β = nk"]
    H --> S["Cancel n: r!k = C"]
    S --> L["The left side is divisible by p"]
    F["p ≤ r, so p divides r!"] --> L
    S --> R["The right side is not divisible by p"]
    C --> R
    L --> X["Contradiction"]
    R --> X
    X --> N["Therefore n does not divide β"]
~~~

The two sides of an equality cannot disagree about divisibility by $p$. That contradiction is the core of the proof.

## 8. What the pictures establish

The figures illustrate the following local statement:

> For odd $n$, an odd prime divisor $p$, and an integer index satisfying
> $$
> n\ge2r+1,\qquad p \le r \lt \frac{3p+1}{2},
> $$
> the binomial expression is not divisible by $n$. More precisely, it contains one fewer copy of $p$ than $n$ does.

Hambleton’s conjectured region lies inside this range. Its inequalities give

$$
p \lt r \lt \sqrt{n} \lt \frac{3}{2}p,
$$

and they also imply $n\ge2r+1$. The local theorem therefore proves the conjectured nonzero remainder.

The computations and plots illustrate the algebraic argument. The [Lean proof](lean/Hambleton.lean) verifies the local theorem and Hambleton’s original statement. The cost of evaluating large binomial residues is a separate question.

## 9. When the residue is zero beyond Hambleton’s range

Keep $n>1$ odd and $0\le r\le (n-1)/2$. We use the same lower and upper odd products, $V$ and $U$.

### Below twice the least prime divisor

Let $p$ be the least prime divisor of $n$. If $r \lt 2p$, put into $P$ every prime divisor $q$ of $n$ that satisfies

~~~math
\frac{2r-1}{3} \lt q\le r.
~~~

Then

~~~math
\boxed{\gcd(n,\beta(n,r))=\frac{n}{\displaystyle\prod_{q\in P}q}}.
~~~

In particular, $\alpha(n,r)=0$ exactly when $P$ is empty.

To see why, take a prime divisor $q$ of $n$ and put $e=v_q(n)$.
The difference $V(0)-V(n)$ is divisible by $n$, since each shifted factor agrees with its unshifted
value modulo $n$. If $q \gt r$, then $r!$ contains no copy of $q$, so $\beta(n,r)$ keeps all $e$ copies.

If $q\le r$, we have $q\le r \lt 2p\le 2q$. The lower product has exactly one constant divisible by $q$,
namely $q$ itself. The calculation in Section 6 therefore gives $v_q(V(0)-V(n))=e$.
The factorial removes exactly one copy of $q$. Among the odd constants in $U$, the only possible
multiple of $q$ is $3q$, since they are greater than $q$ and less than $4q$.
The factor $3q-n$ supplies at least one copy of $q$ precisely when $3q\le 2r-1$.
Otherwise $\beta(n,r)$ has just $e-1$ copies, so the gcd loses one copy of $q$.

For $n=91$, the prime $7$ leaves the interval at $r=11$, and the prime $13$ enters at $r=13$.
That explains the zero residues at $r=11$ and $12$ and the return to a nonzero residue at $r=13$ in Figure 2.

### A test for every index

For a prime divisor $q$ of $n$, let

~~~math
e=v_q(n),\qquad f=v_q(r!),\qquad u=v_q(U(n)),\qquad h=e+f-u.
~~~

The product identity says that $q^e$ divides $\beta(n,r)$ exactly when

~~~math
V(0)\equiv V(n)\pmod{q^{\max(0,h)}}.
~~~

Indeed, $r!\,\beta(n,r)$ needs $e+f$ copies of $q$, and $U(n)$ already supplies $u$ of them.
When $h\le0$, the congruence is modulo $1$ and always holds.
**The residue is zero exactly when the congruence holds for every prime divisor of $n$.**
It takes the prime factorisation of $n$ as input.

### Checking the congruence

Let $a=v_q(V(0))$ and $b=v_q(V(n))$. The counts can be calculated from
Legendre’s formula $F_q(k)=v_q(k!)=\sum_{j\ge1}\lfloor k/q^j\rfloor$.

| Count | Formula |
|---|---|
| $f$ in $r!$ | $F_q(r)$ |
| $u$ in $U(n)$ | $F_q(m-t)-F_q(m-r)$ |
| $a$ in $V(0)$ | $F_q(2t)-F_q(t)$ |
| $b$ in $V(n)$ | $F_q(m)-F_q(m-t)$ |

The formulas for the shifted products follow from $2i+1-n=-2(m-i)$.
For $V(0)$, the even factors removed from $(2t)!$ contribute $t!$ times a power of $2$.
Here $q$ is odd, so powers of $2$ contribute nothing to any count.

1. If $h\le\min(a,b)$, both products are divisible by the required power, so the congruence holds.
2. If $h \gt \min(a,b)$ and $a\ne b$, their difference has valuation $\min(a,b)$, so the congruence fails.
3. If $a=b \lt h$, divide both products by $q^a$ and compare the resulting units modulo $q^d$, where $d=h-a$.

In the third case only odd constants $j$ in $V$ divisible by $q^{e-d+1}$ need to be considered.
For each of those constants, strip all factors of $q$ from both $j$ and $j-n$ and compare the
products of the stripped factors modulo $q^d$.

Here is why the other factors can be cancelled. For an omitted constant $j$, put $k=v_q(j)\le e-d$.
Both $j$ and $j-n$ have valuation $k$. After dividing by $q^k$, they are equal modulo $q^d$ because
$q^d$ divides $n/q^k$. They are also invertible modulo $q^d$, so their contribution cancels.
The exponent satisfies $d\le e$ since $U(n)V(0)/r!$ is an integer, which gives $u+a\ge f$.
If no constants are selected, both products are empty and equal to $1$.

**Two examples at $r=6$** show why the full test is useful. For $n=39$ and $q=3$, the counts are
$h=2$, $a=1$, and $b=2$. The second case applies, so the residue is nonzero. Its value is $13$.
For $n=27$ and $q=3$, the counts are $h=3$ and $a=b=1$. We compare units modulo $3^2$.
The lower product has constants $1,3,5$, and none is divisible by $3^{e-d+1}=9$, so the comparison
passes. Since $3$ is the only prime divisor of $27$, the residue is zero.

---

## Appendix A. The binomial expression

With

$$
m=\frac{n-1}{2},\qquad
s=\left\lfloor\frac r2\right\rfloor,\qquad
t=\left\lceil\frac r2\right\rceil,
$$

Hambleton’s expression is

$$
\boxed{
\beta(n,r)
=
(-1)^s\binom{m-t}{s}
-
(-2)^r\binom mr.
}
$$

The ordinary binomial range used here is $n\ge2r+1$, equivalent to $m\ge r$.

For the endpoint example,

$$
\begin{aligned}
\beta(27,5)
&=\binom{10}{2}+32\binom{13}{5}\\
&=45+41184\\
&=41229\\
&=27\cdot1527.
\end{aligned}
$$

Thus its least nonnegative remainder is zero.

For the preceding index,

$$
\beta(27,4)=-11385,
\qquad
-11385=(-422)\cdot27+9,
$$

so the least nonnegative remainder is $9$, even though the expression is negative.

## Appendix B. Reproducing the images

The repository includes the following figure files.

| File | Purpose |
|---|---|
| [`01_parameter_space.png`](assets/01_parameter_space.png) | Inequality regions and selected integer cases. |
| [`02_residue_landscape.png`](assets/02_residue_landscape.png) | Exact remainder values. |
| [`03_product_mechanism.png`](assets/03_product_mechanism.png) | Odd constants before and at the boundary. |
| [`04_prime_factor_counts.png`](assets/04_prime_factor_counts.png) | Counts of the selected prime. |
| [`vector/`](assets/vector/) | Editable SVG copies of the four figures. |
| [`figure_data.json`](assets/figure_data.json) | Exact values underlying the figures. |
| [`generate_figures.py`](assets/generate_figures.py) | Recreates the PNGs, SVGs, and data. |

To regenerate the figures, run this command from the repository root with Python 3.10 or later, NumPy, and Matplotlib.

~~~sh
python assets/generate_figures.py
~~~

The arithmetic uses Python’s exact integers. Floating-point values are used only for geometric placement on the plots. The script checks the product identity and the displayed theorem cases before exporting.

Large integer quantities in the JSON are stored as decimal strings to preserve them in tools that otherwise use floating-point numbers.

## Sources and status

**[1] Samuel A. Hambleton.** *A binomial identity on the least prime factor of an integer.* arXiv:1107.5709 [math.NT], 2011.

- [Paper record](https://arxiv.org/abs/1107.5709)
- [PDF](https://arxiv.org/pdf/1107.5709)
- [HTML, version 1](https://arxiv.org/html/1107.5709v1)
- [DOI](https://doi.org/10.48550/arXiv.1107.5709)

The binomial expression is Equation (1), on PDF page 1. The target is Conjecture 2.1, on PDF page 4.

The [README](README.md) gives the written proof and instructions for running Lean. Independent mathematical review and historical priority remain open.
