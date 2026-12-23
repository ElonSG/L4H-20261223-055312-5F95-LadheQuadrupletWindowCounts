import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace QuadExtension

def factorTree : ℕ → ℕ → ℕ
  | 0, start => start
  | k + 1, start => factorTree k start * factorTree k (start + 2 ^ k)

theorem dvd_factorTree (k start d : ℕ) (lo : start ≤ d) (hi : d < start + 2 ^ k) :
    d ∣ factorTree k start := by
  induction k generalizing start with
  | zero =>
    simp only [pow_zero] at hi
    rw [show d = start by omega, factorTree]
  | succ k ih =>
    rw [factorTree]
    rw [pow_succ] at hi
    by_cases left : d < start + 2 ^ k
    · exact dvd_mul_of_dvd_left (ih start lo left) _
    · exact dvd_mul_of_dvd_right (ih (start + 2 ^ k) (by omega) (by omega)) _

def batchProduct (starts : List ℕ) : ℕ :=
  (starts.map fun p => p * (p + 2) * (p + 6) * (p + 8)).prod

private theorem row_dvd_batch {starts : List ℕ} {p : ℕ} (hp : p ∈ starts) :
    p * (p + 2) * (p + 6) * (p + 8) ∣ batchProduct starts := by
  unfold batchProduct
  exact List.dvd_prod (List.mem_map_of_mem hp)

theorem batch_prime {starts : List ℕ} {inverse : ℕ}
    (verified : (factorTree 17 1 * inverse) % batchProduct starts = 1)
    {p : ℕ} (hp : p ∈ starts) (lo : 2 ≤ p) (hi : p < 10000000000) : quadStart p := by
  have divisor := row_dvd_batch hp
  have prime (value : ℕ) (small : 2 ≤ value) (large : value ≤ 10000000008)
      (valueDvd : value ∣ batchProduct starts) : Nat.Prime value := by
    by_contra composite
    let d := value.minFac
    have dp : Nat.Prime d := Nat.minFac_prime (by omega)
    have dv : d ∣ value := Nat.minFac_dvd _
    have ds : d * d ≤ value := by
      calc
        d * d ≤ d * (value / d) :=
          Nat.mul_le_mul_left _ (Nat.minFac_le_div (by omega) composite)
        _ = value := Nat.mul_div_cancel' dv
    have dsmall : d < 1 + 2 ^ 17 := by
      by_contra! h
      have hh := Nat.mul_le_mul h h
      norm_num at hh
      omega
    have screen := dvd_mul_of_dvd_left (dvd_factorTree 17 1 d dp.one_lt.le dsmall) inverse
    have cert := Nat.mod_mod_of_dvd (factorTree 17 1 * inverse) (dv.trans valueDvd)
    rw [verified, Nat.mod_eq_zero_of_dvd screen, Nat.mod_eq_of_lt dp.one_lt] at cert
    omega
  refine ⟨prime p lo (by omega) ?_, prime (p + 2) (by omega) (by omega) ?_,
    prime (p + 6) (by omega) (by omega) ?_, prime (p + 8) (by omega) (by omega) ?_⟩
  · exact (dvd_mul_right p _).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans divisor))
  · exact (dvd_mul_left (p + 2) _).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans divisor))
  · exact (dvd_mul_left (p + 6) _).trans ((dvd_mul_right _ _).trans divisor)
  · exact (dvd_mul_left (p + 8) _).trans divisor

end QuadExtension
