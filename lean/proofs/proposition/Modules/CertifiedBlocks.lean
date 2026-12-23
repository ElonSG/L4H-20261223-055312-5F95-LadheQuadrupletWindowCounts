import BatchPrime
import FinalReduction
import Mathlib.Data.List.Chain

namespace QuadExtension

def CertifiedBlock (lo hi count : ℕ) : Prop :=
  ∃ starts : List ℕ, count ≤ starts.length ∧ starts.Nodup ∧
    ∀ p ∈ starts, lo ≤ p ∧ p < hi ∧ quadStart p

theorem certified_of_batch (starts : List ℕ) (lo hi count inverse : ℕ)
    (verification : (screeningProduct * inverse) % batchProduct starts = 1)
    (size : count ≤ starts.length)
    (order : starts.IsChain (· < ·))
    (bounds : starts.all (fun p => decide (lo ≤ p ∧ p < hi)) = true)
    (lower : 2 ≤ lo) (upper : hi ≤ 10000000000) :
    CertifiedBlock lo hi count := by
  have pairwise : starts.Pairwise (· < ·) := List.isChain_iff_pairwise.mp order
  refine ⟨starts, size, pairwise.imp Nat.ne_of_lt, ?_⟩
  intro p hp
  have interval := of_decide_eq_true (List.all_eq_true.mp bounds p hp)
  exact ⟨interval.1, interval.2,
    batch_prime verification hp (lower.trans interval.1) (interval.2.trans_le upper)⟩

theorem join_certified {a b c n m : ℕ}
    (left : CertifiedBlock a b n) (right : CertifiedBlock b c m)
    (ab : a ≤ b) (bc : b ≤ c) :
    CertifiedBlock a c (n + m) := by
  obtain ⟨l, lenL, distinctL, validL⟩ := left
  obtain ⟨r, lenR, distinctR, validR⟩ := right
  -- The shared boundary sits in the right interval, so no start is duplicated.
  have unique : (l ++ r).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_append]
    exact ⟨distinctL, distinctR, fun p hp q hq => by
      have before := (validL p hp).2.1
      have after := (validR q hq).1
      omega⟩
  refine ⟨l ++ r, by simpa using Nat.add_le_add lenL lenR, unique, ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨lo, hi, valid⟩ := validL p h
    exact ⟨lo, hi.trans_le bc, valid⟩
  · obtain ⟨lo, hi, valid⟩ := validR p h
    exact ⟨ab.trans lo, hi, valid⟩

theorem target_of_certified_block {lo count : ℕ}
    (block : CertifiedBlock lo 10000000000 count) (enough : 102950 ≤ count) :
    RequestedClassification := by
  obtain ⟨starts, len, nodup, valid⟩ := block
  exact target_of_certified_starts starts (enough.trans len) nodup fun p hp =>
    ⟨(valid p hp).2.2, (valid p hp).2.1⟩

end QuadExtension
