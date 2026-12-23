-- Adapted from the Lean proof posted by chronoai-shining in the topic's issue 2.
-- Keep the original count and exact rank argument. The certificate arrays use List.toArray.
import Target
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

instance : DecidablePred quadStart := fun p => by unfold quadStart; infer_instance

def computableWindow (p : ℕ) := (Finset.range (2*(p+8))).filter (fun q => p+8 < q ∧ quadStart q)

theorem computableWindow_eq (p : ℕ) : computableWindow p = quadWindow p := by
  ext q
  simp only [computableWindow,quadWindow,Finset.mem_filter]

theorem at_of_start_count {p n : ℕ} (_hn : 1≤n) (hp : quadStart p)
    (hc : ((Finset.range p).filter quadStart).card = n-1) : quadAt n = p := by
  have hcount : Nat.count quadStart p = n-1 := by
    rw [Nat.count_eq_card_filter_range]
    simpa only using hc
  unfold quadAt
  rw [←hcount]
  exact Nat.nth_count hp

theorem third_at : quadAt 3 = 101 := at_of_start_count (by decide) (by decide +kernel) (by decide +kernel)

theorem third_window_exact : quadWindow (quadAt 3) = {191} := by
  rw [third_at,←computableWindow_eq]
  decide +kernel

theorem third_count : windowCount 3 = 1 := by
  simp [windowCount,third_window_exact]
