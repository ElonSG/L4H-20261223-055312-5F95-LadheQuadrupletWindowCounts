import PrefixProof
import Mathlib.Tactic

namespace QuadExtension

def startCountBelow (bound : ℕ) : ℕ := Nat.count quadStart bound

private theorem room_of_bounded_count {bound n : ℕ} (hn : 1 ≤ n)
    (many : n ≤ startCountBelow bound) :
    ∀ hf : (Set.ofPred quadStart).Finite, n - 1 < hf.toFinset.card := by
  intro hf
  have countLe : startCountBelow bound ≤ hf.toFinset.card := by
    unfold startCountBelow
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro p hp
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  omega

theorem exists_and_below_of_count {bound n : ℕ} (hn : 1 ≤ n)
    (many : n ≤ startCountBelow bound) : quadStart (quadAt n) ∧ quadAt n < bound := by
  refine ⟨Nat.nth_mem (n - 1) (room_of_bounded_count hn many), ?_⟩
  exact Nat.nth_lt_of_lt_count (p := quadStart) (by unfold startCountBelow at many; omega)

theorem twelfth_start : quadAt 12 = 9431 := by
  exact at_from_certificate 12 9431
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem twelfth_le_of_large_rank {bound n : ℕ} (hn : 12 ≤ n)
    (many : n ≤ startCountBelow bound) : 9431 ≤ quadAt n := by
  rw [← twelfth_start]
  have order : 12 - 1 ≤ n - 1 := by omega
  exact Nat.nth_le_nth' (p := quadStart) order (room_of_bounded_count (by omega) many)

theorem example_third :
    quadAt 3 = 101 ∧ quadAt 3 + 8 = 109 ∧ 2 * (quadAt 3 + 8) = 218 ∧
      quadWindow (quadAt 3) = {191} := by
  exact ⟨third_at, by rw [third_at], by rw [third_at], third_window_exact⟩

end QuadExtension
