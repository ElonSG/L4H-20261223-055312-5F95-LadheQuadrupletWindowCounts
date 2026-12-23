import Target
import Mathlib.Tactic

namespace QuadExtension

def DoubleCoverage (a b : ℕ) : Prop :=
  ∀ p, a ≤ p → p < b → 2 ≤ (quadWindow p).card

theorem double_step {a b q r : ℕ} (hq : quadStart q) (hr : quadStart r)
    (boundary : b + 8 ≤ q) (different : q < r) (overlap : r < 2 * (a + 8)) :
    DoubleCoverage a b := by
  intro p lo hi
  have first : q ∈ quadWindow p := by
    classical
    simpa only [quadWindow, Finset.mem_filter, Finset.mem_range] using
      (show q < 2 * (p + 8) ∧ p + 8 < q ∧ quadStart q from ⟨by omega, by omega, hq⟩)
  have second : r ∈ quadWindow p := by
    classical
    simpa only [quadWindow, Finset.mem_filter, Finset.mem_range] using
      (show r < 2 * (p + 8) ∧ p + 8 < r ∧ quadStart r from ⟨by omega, by omega, hr⟩)
  have sub : ({q, r} : Finset ℕ) ⊆ quadWindow p := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact first
    · exact second
  have pair : ({q, r} : Finset ℕ).card = 2 := Finset.card_pair different.ne
  exact pair ▸ Finset.card_le_card sub

theorem join_double {a b c : ℕ} (left : DoubleCoverage a b) (right : DoubleCoverage b c) :
    DoubleCoverage a c := by
  intro p start stop
  by_cases before : p < b
  · exact left p start before
  · exact right p (Nat.le_of_not_gt before) stop

end QuadExtension
