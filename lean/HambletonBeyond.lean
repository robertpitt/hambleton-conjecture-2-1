module

public import Hambleton
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial

public section

/-!
# Vanishing beyond Hambleton’s original range

The first theorem characterizes vanishing up to twice the least prime factor.
The second theorem reduces vanishing in the full binomial domain to one
prime-power divisibility test on the lower odd products for each prime of n.
-/

namespace Hambleton

open scoped BigOperators

private theorem V_difference_dvd (n r : ℕ) :
    (n : ℤ) ∣ V r 0 - V r n := by
  have congruent : V r n ≡ V r 0 [ZMOD (n : ℤ)] := by
    unfold V oddProduct
    apply Int.ModEq.prod
    intro i _
    apply Int.modEq_iff_dvd.mpr
    exact ⟨1, by omega⟩
  exact congruent.dvd

private theorem prime_dvd_U_of_three {n p r : ℕ} (hn : Odd n) (hpn : p ∣ n)
    (hr : r < 2 * p) (hthree : 3 * p + 1 ≤ 2 * r) : (p : ℤ) ∣ U r n := by
  obtain ⟨j, hj⟩ := hn.of_dvd_nat hpn
  let s := r / 2
  let t := r - s
  have ht : t ≤ 3 * j + 1 := by dsimp [t, s]; omega
  let i := 3 * j + 1 - t
  have hi : i ∈ Finset.range s := by
    rw [Finset.mem_range]
    dsimp [i, t, s]
    omega
  have constant : 2 * (t + i) + 1 = 3 * p := by dsimp [i]; omega
  change (p : ℤ) ∣ oddProduct t s n
  unfold oddProduct
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem
    (fun x => (↑(2 * (t + x) + 1 : ℕ) : ℤ) - n) hi)
  rw [constant, Nat.cast_mul]
  apply dvd_sub
  · exact dvd_mul_left (p : ℤ) (3 : ℤ)
  · exact_mod_cast hpn

private theorem factorial_valuation_le_one {p r : ℕ} (hp : p.Prime) (hr : r < 2 * p) :
    padicValInt p (r.factorial : ℤ) ≤ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases included : p ≤ r
  · have quotient : r / p = 1 := Nat.div_eq_of_lt_le (by simpa using included) (by simpa using hr)
    rw [padicValInt.of_nat, ← multiplicity_mul_div_factorial r, quotient,
      multiplicity_factorial_mul]
    simp
  · have h : ¬ (p : ℤ) ∣ (r.factorial : ℤ) := by
      exact_mod_cast (fun d => included (hp.dvd_factorial.mp d))
    simp [padicValInt.eq_zero_of_not_dvd h]

private theorem prime_power_dvd_beta {n p r k : ℕ} (hn : Odd n) (hp : p.Prime)
    (hpn : p ∣ n) (hrn : 2 * r + 1 ≤ n)
    (hk : (p : ℤ) ^ k ∣ (n : ℤ))
    (hgood : r < p ∨ (r < 2 * p ∧ 3 * p + 1 ≤ 2 * r)) :
    (p : ℤ) ^ k ∣ beta n r := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases betaZero : beta n r = 0
  · simp [betaZero]
  obtain ⟨Z, hZ⟩ := V_difference_dvd n r
  let C : ℤ := U r n * Z
  have certificate : (r.factorial : ℤ) * beta n r = (n : ℤ) * C := by
    rw [product_identity hn hrn, hZ]
    dsimp [C]
    ring
  have factNe : (r.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have nNe : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have cNe : C ≠ 0 := by
    intro h
    exact mul_ne_zero factNe betaZero (by simpa [h] using certificate)
  have factLeC : padicValInt p (r.factorial : ℤ) ≤ padicValInt p C := by
    rcases hgood with before | after
    · have noFactor : ¬ (p : ℤ) ∣ (r.factorial : ℤ) := by
        exact_mod_cast (fun d => (not_le_of_gt before) (hp.dvd_factorial.mp d))
      simp [padicValInt.eq_zero_of_not_dvd noFactor]
    · have pDvdU := prime_dvd_U_of_three hn hpn after.1 after.2
      have pDvdC : (p : ℤ) ^ 1 ∣ C := by
        rw [pow_one]
        exact dvd_mul_of_dvd_left pDvdU Z
      have oneLeC := ((padicValInt_dvd_iff 1 C).mp pDvdC).resolve_left cNe
      exact (factorial_valuation_le_one hp after.1).trans oneLeC
  have valuations := congrArg (padicValInt p) certificate
  rw [padicValInt.mul factNe betaZero, padicValInt.mul nNe cNe] at valuations
  have kLeN := ((padicValInt_dvd_iff k (n : ℤ)).mp hk).resolve_left nNe
  exact (padicValInt_dvd_iff k (beta n r)).mpr (Or.inr (by omega))

/-- Within twice the least prime factor, absence of primes in the specified
interval is equivalent to vanishing of Hambleton's residue. -/
theorem alpha_eq_zero_iff_no_prime_in_interval {n r : ℕ} (hn : Odd n)
    (hrn : 2 * r + 1 ≤ n) (hr : r < 2 * n.minFac) :
    alpha n r = 0 ↔ ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≤ r ∧ 2 * r < 3 * p + 1 := by
  constructor
  · rintro zero ⟨p, hp, hpn, hpr, upper⟩
    exact local_nonvanishing hn hp hpn hrn hpr upper (Int.dvd_of_emod_eq_zero zero)
  · intro noPrime
    apply Int.emod_eq_zero_of_dvd
    rw [Int.ofNat_dvd_left, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    cases k with
    | zero => simp
    | succ k =>
      have pDvdN : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hk
      have minLe : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le pDvdN
      have good : r < p ∨ (r < 2 * p ∧ 3 * p + 1 ≤ 2 * r) := by
        by_cases included : p ≤ r
        · apply Or.inr
          refine ⟨by omega, ?_⟩
          exact le_of_not_gt (fun upper => noPrime ⟨p, hp, pDvdN, included, upper⟩)
        · exact Or.inl (lt_of_not_ge included)
      have hkZ : (p : ℤ) ^ (k + 1) ∣ (n : ℤ) := by exact_mod_cast hk
      have answer := prime_power_dvd_beta hn hp pDvdN hrn hkZ good
      apply Int.ofNat_dvd_left.mp
      exact_mod_cast answer

private theorem U_ne_zero {n r : ℕ} (hrn : 2 * r + 1 ≤ n) : U r n ≠ 0 := by
  unfold U oddProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have index := Finset.mem_range.mp hi
  have below : 2 * (r - r / 2 + i) + 1 < n := by omega
  apply sub_ne_zero.mpr
  exact_mod_cast below.ne

/-- A prime-power divisibility condition on beta reduces to one on the
difference of the lower products. -/
theorem prime_pow_dvd_beta_iff_dvd_V_difference {n p r k : ℕ} (hn : Odd n) (hp : p.Prime)
    (hrn : 2 * r + 1 ≤ n) :
    (p : ℤ) ^ k ∣ beta n r ↔
      (p : ℤ) ^ (k + padicValInt p (r.factorial : ℤ) - padicValInt p (U r n))
        ∣ V r 0 - V r n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have uNe := U_ne_zero hrn
  have identity := product_identity hn hrn
  by_cases betaZero : beta n r = 0
  · have differenceZero : V r 0 - V r n = 0 := by
      apply (mul_eq_zero.mp _).resolve_left uNe
      simpa [betaZero] using identity.symm
    simp [betaZero, differenceZero]
  have factorialNe : (r.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have differenceNe : V r 0 - V r n ≠ 0 := by
    intro h
    exact mul_ne_zero factorialNe betaZero (by simpa [h] using identity)
  have values := congrArg (padicValInt p) identity
  rw [padicValInt.mul factorialNe betaZero, padicValInt.mul uNe differenceNe] at values
  rw [padicValInt_dvd_iff, padicValInt_dvd_iff, or_iff_right betaZero, or_iff_right differenceNe]
  omega

/-- For the entire ordinary binomial domain, vanishing is equivalent to
one divisibility check on the lower products for each prime divisor of n. -/
theorem alpha_eq_zero_iff_prime_power_checks {n r : ℕ} (hn : Odd n) (hrn : 2 * r + 1 ≤ n) :
    alpha n r = 0 ↔
      ∀ p : ℕ, p.Prime → p ∣ n →
        (p : ℤ) ^ (padicValInt p (n : ℤ) + padicValInt p (r.factorial : ℤ) -
          padicValInt p (U r n)) ∣ V r 0 - V r n := by
  constructor
  · intro zero p hp _
    exact (prime_pow_dvd_beta_iff_dvd_V_difference hn hp hrn).mp
      ((padicValInt_dvd (n : ℤ)).trans (Int.dvd_of_emod_eq_zero zero))
  · intro checks
    apply Int.emod_eq_zero_of_dvd
    rw [Int.ofNat_dvd_left, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    let _ : Fact p.Prime := ⟨hp⟩
    cases k with
    | zero => simp
    | succ k =>
      have pDvdN : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hk
      have nNe : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hkZ : (p : ℤ) ^ (k + 1) ∣ (n : ℤ) := by exact_mod_cast hk
      have exponent := ((padicValInt_dvd_iff (k + 1) (n : ℤ)).mp hkZ).resolve_left nNe
      have full := (prime_pow_dvd_beta_iff_dvd_V_difference hn hp hrn).mpr
        (checks p hp pDvdN)
      have dividesBeta := (pow_dvd_pow (p : ℤ) exponent).trans full
      apply Int.ofNat_dvd_left.mp
      exact_mod_cast dividesBeta

#print axioms Hambleton.alpha_eq_zero_iff_no_prime_in_interval
#print axioms Hambleton.alpha_eq_zero_iff_prime_power_checks

end Hambleton
