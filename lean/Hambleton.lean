module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Int
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Hambleton's Conjecture 2.1

The proof clears the factorial, isolates the factor `p - n` in the lower
odd product, and shows that the resulting quotient by `n` is prime to `p`.
-/

public section

namespace Hambleton

open scoped BigOperators

/-- Hambleton's signed binomial difference, arXiv:1107.5709, equation (1). -/
@[expose] def beta (n r : ℕ) : ℤ :=
  let m := (n - 1) / 2
  let s := r / 2
  let t := r - s
  (-1 : ℤ) ^ s * ((m - t).choose s : ℤ) - (-2 : ℤ) ^ r * (m.choose r : ℤ)

/-- The least nonnegative residue when the modulus is positive. -/
@[expose] def alpha (n r : ℕ) : ℤ := beta n r % (n : ℤ)

/-- The product of the shifted odd constants with indices from a through a + k - 1. -/
@[expose] def oddProduct (a k : ℕ) (x : ℤ) : ℤ :=
  ∏ i ∈ Finset.range k, (↑(2 * (a + i) + 1 : ℕ) - x)

/-- The lower product, over the first `⌈r/2⌉` odd constants. -/
@[expose] def V (r : ℕ) (x : ℤ) : ℤ := oddProduct 0 (r - r / 2) x

/-- The upper product, over the remaining `⌊r/2⌋` odd constants. -/
@[expose] def U (r : ℕ) (x : ℤ) : ℤ := oddProduct (r - r / 2) (r / 2) x

/-! ## Factorial and binomial products -/

private theorem oddProduct_succ (a k : ℕ) (x : ℤ) :
    oddProduct a (k + 1) x = oddProduct a k x * (↑(2 * (a + k) + 1 : ℕ) - x) :=
  Finset.prod_range_succ _ _

private theorem oddProduct_split (t s : ℕ) (x : ℤ) :
    oddProduct 0 (t + s) x = oddProduct 0 t x * oddProduct t s x := by
  unfold oddProduct
  rw [Finset.prod_range_add]
  simp only [zero_add]

private theorem factorial_even (s : ℕ) :
    (2 : ℤ) ^ s * (s.factorial : ℤ) * oddProduct 0 s 0 = ((2 * s).factorial : ℤ) := by
  induction s with
  | zero => simp [oddProduct]
  | succ s ih =>
    rw [oddProduct_succ, pow_succ, show 2 * (s + 1) = (2 * s + 1) + 1 by omega]
    simp only [zero_add, sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    linear_combination (2 * (s : ℤ) + 1) * (2 * (s : ℤ) + 2) * ih

private theorem factorial_split (r : ℕ) :
    (2 : ℤ) ^ (r / 2) * ((r / 2).factorial : ℤ) * oddProduct 0 (r - r / 2) 0 =
      (r.factorial : ℤ) := by
  let s := r / 2
  have hs : r / 2 = s := rfl
  have hparity : r = 2 * s ∨ r = 2 * s + 1 := by omega
  rcases hparity with he | ho
  · rw [hs, show r - s = s by omega, he]
    exact factorial_even s
  · rw [hs, show r - s = s + 1 by omega, ho, oddProduct_succ, Nat.factorial_succ]
    simp only [zero_add, sub_zero, Nat.cast_mul]
    rw [← mul_assoc, factorial_even]
    ring

private theorem oddProduct_at_odd (m a k : ℕ) (h : a + k ≤ m) :
    oddProduct a k ((2 * m + 1 : ℕ) : ℤ) =
      (-2 : ℤ) ^ k * (k.factorial : ℤ) * ((m - a).choose k : ℤ) := by
  have hprod : oddProduct a k ((2 * m + 1 : ℕ) : ℤ) =
      (-2 : ℤ) ^ k * ((m - a).descFactorial k : ℤ) := by
    induction k with
    | zero => simp [oddProduct]
    | succ k ih =>
      rw [oddProduct_succ, ih (by omega), Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
      push_cast [Nat.cast_sub (show a ≤ m by omega),
        Nat.cast_sub (show k ≤ m - a by omega)]
      ring
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

/-- The exact integer identity obtained by clearing the factorial in the binomials. -/
theorem product_identity {n r : ℕ} (hn : Odd n) (hrn : 2 * r + 1 ≤ n) :
    (r.factorial : ℤ) * beta n r = U r n * (V r 0 - V r n) := by
  obtain ⟨m, rfl⟩ := hn
  let s := r / 2
  let t := r - s
  have halves : t + s = r := by
    dsimp [t, s]
    omega
  have hrm : r ≤ m := by omega
  have upperProduct := oddProduct_at_odd m t s (by omega)
  have fullProduct : oddProduct 0 t ((2 * m + 1 : ℕ) : ℤ) *
      oddProduct t s ((2 * m + 1 : ℕ) : ℤ) =
      (-2 : ℤ) ^ r * (r.factorial : ℤ) * (m.choose r : ℤ) := by
    rw [← oddProduct_split, halves, oddProduct_at_odd m 0 r (by omega), Nat.sub_zero]
  have firstTerm : oddProduct t s ((2 * m + 1 : ℕ) : ℤ) * oddProduct 0 t 0 =
      (r.factorial : ℤ) * ((-1 : ℤ) ^ s * ((m - t).choose s : ℤ)) := by
    have factorial : (2 : ℤ) ^ s * (s.factorial : ℤ) * oddProduct 0 t 0 =
        (r.factorial : ℤ) := factorial_split r
    rw [upperProduct, show (-2 : ℤ) = 2 * (-1) by decide, mul_pow]
    linear_combination ((-1 : ℤ) ^ s * ((m - t).choose s : ℤ)) * factorial
  unfold beta U V
  change (r.factorial : ℤ) * _ = oddProduct t s _ * (oddProduct 0 t 0 - oddProduct 0 t _)
  rw [show (2 * m + 1 - 1) / 2 = m by omega]
  simp only [mul_sub]
  rw [firstTerm, mul_comm (oddProduct t s _), fullProduct]
  ring

/-! ## The local divisibility certificate -/

private theorem prime_not_dvd_prod {p : ℤ} (hp : Prime p) (S : Finset ℕ) (f : ℕ → ℤ)
    (h : ∀ i ∈ S, ¬ p ∣ f i) : ¬ p ∣ ∏ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact h i (Finset.mem_insert_self _ _) hd
    · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hd

/-- The only positive odd multiple of `p` below `3 * p` is `p` itself. -/
private theorem odd_constant_not_dvd {p i : ℕ}
    (hi : 2 * i + 1 < 3 * p) (hne : 2 * i + 1 ≠ p) : ¬ p ∣ 2 * i + 1 := by
  rintro ⟨q, hq⟩
  have hq₂ : q ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases q <;> omega

private theorem shifted_odd_not_dvd {n p i : ℕ} (hpn : (p : ℤ) ∣ (n : ℤ))
    (hi : 2 * i + 1 < 3 * p) (hne : 2 * i + 1 ≠ p) :
    ¬ (p : ℤ) ∣ ((2 * i + 1 : ℕ) : ℤ) - (n : ℤ) := by
  intro h
  have hc := dvd_add h hpn
  rw [sub_add_cancel] at hc
  exact odd_constant_not_dvd hi hne (by exact_mod_cast hc)

/-- The cleared binomial difference equals `n` times a factor prime to `p`. -/
theorem local_certificate {n p r : ℕ} (hn : Odd n) (hp : p.Prime) (hpn : p ∣ n)
    (hrn : 2 * r + 1 ≤ n) (hpr : p ≤ r) (hrp : 2 * r < 3 * p + 1) :
    ∃ C : ℤ, (r.factorial : ℤ) * beta n r = (n : ℤ) * C ∧ ¬ (p : ℤ) ∣ C := by
  let s := r / 2
  let t := r - s
  have halves : t + s = r := by
    dsimp [t, s]
    omega
  have ceilBounds : r ≤ 2 * t ∧ 2 * t ≤ r + 1 := by
    dsimp [t, s]
    omega
  have primeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have pDvdN : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpn
  -- Remove the one factor whose odd constant equals p.
  obtain ⟨j, hj⟩ := hn.of_dvd_nat hpn
  have hjt : j < t := by omega
  let S := (Finset.range t).erase j
  let W (x : ℤ) := ∏ i ∈ S, (↑(2 * i + 1 : ℕ) - x)
  have splitV (x : ℤ) : V r x = ((p : ℤ) - x) * W x := by
    simpa only [V, oddProduct, W, S, zero_add, ← hj] using
      (Finset.mul_prod_erase (Finset.range t) (fun i => ↑(2 * i + 1 : ℕ) - x)
        (Finset.mem_range.mpr hjt)).symm
  -- Every factor of W and U has an odd constant below 3p and different from p.
  have pNotDvdW : ¬ (p : ℤ) ∣ W n := by
    apply prime_not_dvd_prod primeInt
    intro i hi
    obtain ⟨iNeJ, iInLowerRange⟩ := Finset.mem_erase.mp hi
    have iLtT := Finset.mem_range.mp iInLowerRange
    exact shifted_odd_not_dvd pDvdN (by omega) (by omega)
  have pNotDvdU : ¬ (p : ℤ) ∣ U r n := by
    change ¬ (p : ℤ) ∣ oddProduct t s n
    apply prime_not_dvd_prod primeInt
    intro i hi
    have iLtS := Finset.mem_range.mp hi
    have upperConstant : 2 * (t + i) + 1 < 3 * p := by omega
    have aboveP : p < 2 * (t + i) + 1 := by omega
    exact shifted_odd_not_dvd pDvdN upperConstant aboveP.ne'
  have sameW : W 0 ≡ W n [ZMOD (n : ℤ)] := by
    apply Int.ModEq.prod
    intro i _
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1, by ring⟩
  obtain ⟨Z, hZ⟩ := sameW.dvd
  -- The quotient of V(0) - V(n) by n is congruent to W(n) modulo p.
  let T : ℤ := W n - (p : ℤ) * Z
  have pNotDvdT : ¬ (p : ℤ) ∣ T := by
    intro hd
    have hadd := dvd_add hd (dvd_mul_right (p : ℤ) Z)
    exact pNotDvdW (by simpa [T] using hadd)
  have differenceV : V r 0 - V r n = (n : ℤ) * T := by
    rw [splitV, splitV, sub_zero]
    dsimp [T]
    linear_combination -(p : ℤ) * hZ
  refine ⟨U r n * T, ?_, fun hd => (primeInt.dvd_mul.mp hd).elim pNotDvdU pNotDvdT⟩
  rw [product_identity hn hrn, differenceV]
  ring

theorem local_nonvanishing {n p r : ℕ} (hn : Odd n) (hp : p.Prime) (hpn : p ∣ n)
    (hrn : 2 * r + 1 ≤ n) (hpr : p ≤ r) (hrp : 2 * r < 3 * p + 1) :
    ¬ (n : ℤ) ∣ beta n r := by
  obtain ⟨C, hC, hnpC⟩ := local_certificate hn hp hpn hrn hpr hrp
  rintro ⟨a, ha⟩
  -- If beta = n * a, cancellation gives C = r! * a, which is divisible by p.
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : (r.factorial : ℤ) * a = C := by
    apply mul_left_cancel₀ hnZ
    rw [← hC, ha]
    ring
  have hpF : (p : ℤ) ∣ (r.factorial : ℤ) := by
    exact_mod_cast Nat.dvd_factorial hp.pos hpr
  apply hnpC
  rw [← he]
  exact dvd_mul_of_dvd_left hpF a

/-- In the local range the binomial difference has one fewer factor of p than n. -/
theorem local_valuation {n p r : ℕ} (hn : Odd n) (hp : p.Prime) (hpn : p ∣ n)
    (hrn : 2 * r + 1 ≤ n) (hpr : p ≤ r) (hrp : 2 * r < 3 * p + 1) :
    padicValInt p (beta n r) = padicValInt p (n : ℤ) - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  -- The only multiple of p among the factors of r! is p itself.
  have hdiv : r / p = 1 := Nat.div_eq_of_lt_le (by simpa using hpr) (by
    have := hp.two_le
    omega)
  have hF : padicValInt p (r.factorial : ℤ) = 1 := by
    rw [padicValInt.of_nat, ← multiplicity_mul_div_factorial r, hdiv,
      multiplicity_factorial_mul]
    simp
  obtain ⟨C, hC, hnpC⟩ := local_certificate hn hp hpn hrn hpr hrp
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hCZ : C ≠ 0 := fun h => hnpC (h ▸ dvd_zero _)
  have hbeta : beta n r ≠ 0 := by
    intro h
    exact mul_ne_zero hnZ hCZ (by simpa [h] using hC.symm)
  have hFZ : (r.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hval := congrArg (padicValInt p) hC
  rw [padicValInt.mul hFZ hbeta, padicValInt.mul hnZ hCZ, hF,
    padicValInt.eq_zero_of_not_dvd hnpC] at hval
  omega

/-! ## The original conjecture -/

theorem conjecture_2_1_integer {n p r : ℕ} (hn : Odd n) (hp : p.Prime) (hpn : p ∣ n)
    (hbalance : 4 * n < 9 * p ^ 2) (hpr : p < r) (hrn : r ^ 2 < n) :
    0 < alpha n r := by
  have hsq : (2 * r) ^ 2 < (3 * p) ^ 2 := by nlinarith only [hbalance, hrn]
  have hupper := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hsq
  have hr2 : 2 ≤ r := by have := hp.two_le; omega
  have hdomain : 2 * r + 1 ≤ n := by
    have := Nat.mul_le_mul_right r hr2
    nlinarith only [hrn, this]
  have hnd := local_nonvanishing hn hp hpn hdomain hpr.le (by omega)
  have hnZ : 0 < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_le_of_ne (Int.emod_nonneg _ hnZ.ne') (by
    intro h
    exact hnd (Int.dvd_of_emod_eq_zero h.symm))

/-- Conjecture 2.1 with the original real square-root inequalities and least prime divisor. -/
theorem conjecture_2_1 {n r : ℕ} (hn₁ : 1 < n) (hn : Odd n)
    (hbalance : 2 * Real.sqrt (n : ℝ) < 3 * (n.minFac : ℝ))
    (hpr : n.minFac < r) (hrn : (r : ℝ) < Real.sqrt (n : ℝ)) : 0 < alpha n r := by
  have hs : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hb := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hbalance
  have hr := (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hrn
  apply conjecture_2_1_integer hn (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n) _ hpr _
  · exact_mod_cast (show (4 : ℝ) * n < 9 * (n.minFac : ℝ) ^ 2 by nlinarith only [hb, hs])
  · rw [hs] at hr
    exact_mod_cast hr

/-- The first excluded local endpoint can have zero residue. -/
theorem first_excluded_endpoint : alpha 27 5 = 0 := by decide

#print axioms Hambleton.product_identity
#print axioms Hambleton.local_certificate
#print axioms Hambleton.local_nonvanishing
#print axioms Hambleton.local_valuation
#print axioms Hambleton.conjecture_2_1_integer
#print axioms Hambleton.conjecture_2_1
#print axioms Hambleton.first_excluded_endpoint

end Hambleton
