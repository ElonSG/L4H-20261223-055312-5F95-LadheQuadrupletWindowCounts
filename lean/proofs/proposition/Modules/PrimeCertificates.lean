-- Generic primality certificate lemmas reused from the 3AA6 research record.
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

namespace QuadExtension

theorem prime_divisor_mem_factors (p : ℕ) (factors : List ℕ)
    (hp : p.Prime) (primes : ∀ q ∈ factors, Nat.Prime q)
    (dvd : p ∣ factors.prod) : p ∈ factors := by
  induction factors with
  | nil =>
    simp only [List.prod_nil] at dvd
    exact (hp.not_dvd_one dvd).elim
  | cons q rest ih =>
    have hq := primes q (by simp)
    rw [List.prod_cons] at dvd
    rcases hp.dvd_mul.mp dvd with h|h
    · have eq := ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
      simp [eq]
    · exact List.mem_cons_of_mem q (ih (fun r hr => primes r (List.mem_cons_of_mem q hr)) h)

theorem prime_from_lucas (m base : ℕ) (factors : List ℕ)
    (hm : 1 < m) (product : factors.prod = m-1)
    (primes : ∀ q ∈ factors, Nat.Prime q)
    (one : Nat.powMod base (m-1) m = 1)
    (distinct : ∀ q ∈ factors, Nat.powMod base ((m-1)/q) m ≠ 1) :
    Nat.Prime m := by
  refine lucas_primality m (base : ZMod m) ?_ ?_
  · rw [← Nat.cast_pow]
    have eq : (↑(base^(m-1)) : ZMod m) = ↑(1 : ℕ) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rwa [← Nat.powMod_def, Nat.mod_eq_of_lt hm])
    simpa only [Nat.cast_one] using eq
  · intro q hq hd eq
    rw [← Nat.cast_pow] at eq
    have eq' : (↑(base^((m-1)/q)) : ZMod m) = ↑(1 : ℕ) := by
      simpa only [Nat.cast_one] using eq
    have rem := (ZMod.natCast_eq_natCast_iff' _ _ _).1 eq'
    rw [← Nat.powMod_def, Nat.mod_eq_of_lt hm] at rem
    have hmem := prime_divisor_mem_factors q factors hq primes (product.symm ▸ hd)
    exact distinct q hmem rem

theorem prime_from_partial_factorization (m base factor : ℕ)
    (hm : 1 < m) (factorLarge : m < factor*factor) (factorDvd : factor ∣ m-1)
    (one : Nat.powMod base (m-1) m = 1)
    (witness : ∀ q, q.Prime → q ∣ factor →
      Nat.Coprime (Nat.powMod base ((m-1)/q) m + (m-1)) m) :
    Nat.Prime m := by
  by_contra nonprime
  let r := m.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrDvd : r ∣ m := Nat.minFac_dvd m
  have hrSmall : r*r ≤ m := by
    calc
      r*r ≤ r*(m/r) := Nat.mul_le_mul_left _ (Nat.minFac_le_div (by omega) nonprime)
      _ = m := Nat.mul_div_cancel' hrDvd
  let primeField : Fact r.Prime := ⟨hr⟩
  let a : ZMod r := base
  have castPow (e : ℕ) : a^e = 1 ↔ base^e ≡ 1 [MOD r] := by
    rw [show a=(base : ZMod r) from rfl, ← Nat.cast_pow]
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (base^e) 1 r)
  have haPow : a^(m-1) = 1 := by
    apply (castPow _).2
    have reduction := Nat.mod_modEq (base^(m-1)) m
    rw [← Nat.powMod_def, one] at reduction
    exact reduction.symm.of_dvd hrDvd
  let t := orderOf a
  have htDvd : t ∣ m-1 := orderOf_dvd_of_pow_eq_one haPow
  have htProd : t*((m-1)/t) = m-1 := Nat.mul_div_cancel' htDvd
  have hcop : factor.Coprime ((m-1)/t) := by
    apply Nat.coprime_of_dvd
    intro q pr qfactor qquot
    have qM : q ∣ m-1 := qfactor.trans factorDvd
    have htExp : t ∣ (m-1)/q := by
      obtain ⟨k,hk⟩ := qquot
      have hM : m-1 = (t*k)*q := by rw [← htProd, hk]; ac_rfl
      exact (Nat.dvd_div_iff_mul_dvd qM).2 ⟨k, by rw [hM]; ac_rfl⟩
    have hpow := (castPow _).1 (orderOf_dvd_iff_pow_eq_one.mp htExp)
    have hrem := (Nat.mod_modEq (base^((m-1)/q)) m).of_dvd hrDvd
    rw [← Nat.powMod_def] at hrem
    have hsum : Nat.powMod base ((m-1)/q) m + (m-1) ≡ m [MOD r] := by
      have h := (hrem.trans hpow).add_right (m-1)
      rw [show 1+(m-1)=m by omega] at h
      exact h
    have badDvd : r ∣ Nat.powMod base ((m-1)/q) m + (m-1) :=
      (hsum.dvd_iff dvd_rfl).2 hrDvd
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt badDvd hrDvd (witness q pr qfactor)
  have factorOrder : factor ∣ t := by
    apply hcop.dvd_of_dvd_mul_right
    rwa [htProd]
  have anzero : a ≠ 0 := by
    intro eq
    rw [eq, zero_pow (by omega)] at haPow
    exact zero_ne_one haPow
  have htR : t ∣ r-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one anzero)
  have hpositive : 0 < r-1 := by have h := hr.one_lt; omega
  have hsmall := Nat.le_of_dvd hpositive (factorOrder.trans htR)
  have hle : factor ≤ r := by omega
  exact (not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hrSmall)) factorLarge

theorem prime_from_partial_factors (m base : ℕ) (factors : List ℕ)
    (hm : 1 < m) (large : m < factors.prod*factors.prod) (factorDvd : factors.prod ∣ m-1)
    (primes : ∀ q ∈ factors, Nat.Prime q)
    (one : Nat.powMod base (m-1) m = 1)
    (witness : ∀ q ∈ factors,
      Nat.Coprime (Nat.powMod base ((m-1)/q) m + (m-1)) m) : Nat.Prime m :=
  prime_from_partial_factorization m base factors.prod hm large factorDvd one
    (fun q prime dvd => witness q (prime_divisor_mem_factors q factors prime primes dvd))

end QuadExtension
