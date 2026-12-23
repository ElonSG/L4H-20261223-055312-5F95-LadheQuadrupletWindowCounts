-- Adapted from the Lean proof posted by chronoai-shining in the topic's issue 2.
-- Keep the original count and exact rank argument. The certificate arrays use List.toArray.
import CountBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

theorem prime_not_small_mod {p d : ℕ} (hp : p.Prime) (hd : 2≤d) (hlt : d<p) : p%d ≠ 0 := by
  intro he
  have h := (Nat.dvd_prime_two_le hp hd).mp (Nat.dvd_of_mod_eq_zero he)
  omega

theorem quad_wheel {p : ℕ} (hp : quadStart p) (h : 5<p) : p%30 = 11 := by
  obtain ⟨h0,h2,h6,h8⟩ := hp
  have a2 := prime_not_small_mod h0 (by decide : 2≤2) (by omega : 2<p)
  have a3 := prime_not_small_mod h0 (by decide : 2≤3) (by omega : 3<p)
  have b3 := prime_not_small_mod h2 (by decide : 2≤3) (by omega : 3<p+2)
  have a5 := prime_not_small_mod h0 (by decide : 2≤5) (by omega : 5<p)
  have b5 := prime_not_small_mod h2 (by decide : 2≤5) (by omega : 5<p+2)
  have c5 := prime_not_small_mod h6 (by decide : 2≤5) (by omega : 5<p+6)
  have d5 := prime_not_small_mod h8 (by decide : 2≤5) (by omega : 5<p+8)
  have h2 : p%30%2 = p%2 := Nat.mod_mod_of_dvd _ (by decide)
  have h3 : p%30%3 = p%3 := Nat.mod_mod_of_dvd _ (by decide)
  have h5 : p%30%5 = p%5 := Nat.mod_mod_of_dvd _ (by decide)
  have he3 : (p%30+2)%3=(p+2)%3 := by rw [Nat.add_mod (p%30),Nat.add_mod p,h3]
  have he5 (k : ℕ) : (p%30+k)%5=(p+k)%5 := by rw [Nat.add_mod (p%30),Nat.add_mod p,h5]
  have hm : ∀ r : Fin 30, r.val%2 ≠ 0 → r.val%3 ≠ 0 → (r.val+2)%3 ≠ 0 →
      r.val%5 ≠ 0 → (r.val+2)%5 ≠ 0 → (r.val+6)%5 ≠ 0 → (r.val+8)%5 ≠ 0 → r.val=11 := by
    intro r
    fin_cases r <;> norm_num
  exact hm ⟨p%30,Nat.mod_lt _ (by decide)⟩ (by simpa only [h2] using a2) (by simpa only [h3] using a3)
    (by simpa only [he3] using b3) (by simpa only [h5] using a5) (by simpa only [he5] using b5)
    (by simpa only [he5] using c5) (by simpa only [he5] using d5)


theorem small_start {p : ℕ} (h : p≤5) : quadStart p ↔ p=5 := by
  interval_cases p <;> decide +kernel

def wheelCandidates (b : ℕ) : List ℕ := (List.range b).map fun k => 30*k+11

theorem wheel_candidates_complete {p b : ℕ} (hp : quadStart p) (h5 : 5<p) (hb : p<30*b+11) : p ∈ wheelCandidates b := by
  have hw := quad_wheel hp h5
  apply List.mem_map.mpr
  refine ⟨p/30,List.mem_range.mpr (by omega),by omega⟩

-- The positive code encodes a nontrivial divisor and one of the four shifts.
def rejectCode (p code : ℕ) : Bool :=
  let h := code%4
  let d := code/4
  let value := p + ([0,2,6,8] : List ℕ).getD h 0
  decide (2≤d ∧ d<value ∧ value%d=0)

theorem rejectCode_sound {p code : ℕ} (h : rejectCode p code = true) : ¬ quadStart p := by
  unfold rejectCode at h
  have hc := of_decide_eq_true h
  intro hp
  have hprim (v : ℕ) (hv : v = p + ([0,2,6,8] : List ℕ).getD (code%4) 0) : v.Prime := by
    have hmod : code%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases he : code%4 <;> simp at hv
    · exact hv.symm ▸ hp.1
    · exact hv.symm ▸ hp.2.1
    · exact hv.symm ▸ hp.2.2.1
    · exact hv.symm ▸ hp.2.2.2
  have hv := hprim _ rfl
  have he := (Nat.dvd_prime_two_le hv hc.1).mp (Nat.dvd_of_mod_eq_zero hc.2.2)
  omega

def rejectBlock (b : ℕ) (codes : List ℕ) : Bool :=
  (codes.zipIdx.all fun (code,k) => code == 0 || rejectCode (30*(100*b+k)+11) code)
