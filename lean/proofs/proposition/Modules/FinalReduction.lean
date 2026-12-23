import Rank
import DoubleCover

namespace QuadExtension

def RequestedClassification : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 102950 →
    quadStart (quadAt n) ∧
    (windowCount n = 0 ↔ n ∈ [1, 2, 4]) ∧
    (windowCount n = 1 ↔ n ∈ [3, 5, 10, 11])) ∧
  (List.range 71).map (fun k => windowCount (k + 1)) =
    [0,0,1,0,1,2,3,2,2,1,1,5,9,8,7,7,7,6,5,4,4,3,5,6,10,13,13,15,14,14,14,
     13,13,12,11,13,14,14,15,15,15,14,15,20,22,26,26,25,26,31,32,31,36,35,
     38,39,44,43,43,43,44,44,43,44,45,46,46,47,46,47,46] ∧
  quadAt 3 = 101 ∧ quadAt 3 + 8 = 109 ∧ 2 * (quadAt 3 + 8) = 218 ∧
  quadWindow (quadAt 3) = {191}

def printedCounts : List ℕ :=
  [0,0,1,0,1,2,3,2,2,1,1,5,9,8,7,7,7,6,5,4,4,3,5,6,10,13,13,15,14,14,14,
   13,13,12,11,13,14,14,15,15,15,14,15,20,22,26,26,25,26,31,32,31,36,35,
   38,39,44,43,43,43,44,44,43,44,45,46,46,47,46,47,46]

private theorem small_classification
    (printed : (List.range 71).map (fun k => windowCount (k + 1)) = printedCounts)
    {n : ℕ} (positive : 1 ≤ n) (small : n ≤ 11) :
    (windowCount n = 0 ↔ n ∈ [1, 2, 4]) ∧ (windowCount n = 1 ↔ n ∈ [3, 5, 10, 11]) := by
  have index : n - 1 < 71 := by omega
  have held := congrArg (fun rows : List ℕ => rows[n - 1]?) printed
  rw [List.getElem?_map, List.getElem?_range index] at held
  simp only [Option.map_some, Nat.sub_add_cancel positive] at held
  have finite : ∀ i : Fin 11,
      (printedCounts[i.val]? = some 0 ↔ i.val + 1 ∈ [1, 2, 4]) ∧
      (printedCounts[i.val]? = some 1 ↔ i.val + 1 ∈ [3, 5, 10, 11]) := by
    decide +kernel
  have fact := finite ⟨n - 1, by omega⟩
  change
    (printedCounts[n - 1]? = some 0 ↔ n - 1 + 1 ∈ [1, 2, 4]) ∧
    (printedCounts[n - 1]? = some 1 ↔ n - 1 + 1 ∈ [3, 5, 10, 11]) at fact
  rw [← held] at fact
  simpa only [Option.some.injEq, Nat.sub_add_cancel positive] using fact

theorem target_of_count_and_printed
    (count : 102950 ≤ startCountBelow 10000000000)
    (printed : (List.range 71).map (fun k => windowCount (k + 1)) = printedCounts) :
    RequestedClassification := by
  unfold RequestedClassification
  refine ⟨?_, printed, example_third⟩
  intro n positive bound
  have many := bound.trans count
  obtain ⟨valid, under⟩ := exists_and_below_of_count positive many
  refine ⟨valid, ?_⟩
  by_cases small : n ≤ 11
  · exact small_classification printed positive small
  have after := twelfth_le_of_large_rank (by omega : 12 ≤ n) many
  have two := double_through_ten_billion (quadAt n) after under
  change 2 ≤ windowCount n at two
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  omega

theorem target_of_count (count : 102950 ≤ startCountBelow 10000000000) :
    RequestedClassification :=
  target_of_count_and_printed count p71_counts

theorem target_of_certified_starts (starts : List ℕ) (enough : 102950 ≤ starts.length)
    (unique : starts.Nodup) (valid : ∀ p ∈ starts, quadStart p ∧ p < 10000000000) :
    RequestedClassification := by
  apply target_of_count
  unfold startCountBelow
  rw [Nat.count_eq_card_filter_range]
  have sub : starts.toFinset ⊆ (Finset.range 10000000000).filter quadStart := by
    intro p hp
    obtain ⟨hs, hb⟩ := valid p (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hs⟩
  rw [← List.toFinset_card_of_nodup unique] at enough
  exact enough.trans (Finset.card_le_card sub)

end QuadExtension
