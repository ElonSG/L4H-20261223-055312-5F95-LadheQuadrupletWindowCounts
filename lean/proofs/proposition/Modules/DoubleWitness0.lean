import Target
import PrimeCertificates

namespace QuadExtension

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime16061 : Nat.Prime 16061 := by
  apply prime_from_lucas 16061 12 [2,2,5,11,73]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime73
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime2677 : Nat.Prime 2677 := by norm_num
private theorem prime16063 : Nat.Prime 16063 := by
  apply prime_from_lucas 16063 5 [2,3,2677]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime2677
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime277 : Nat.Prime 277 := by norm_num
private theorem prime16067 : Nat.Prime 16067 := by
  apply prime_from_lucas 16067 2 [2,29,277]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime29
    · exact prime277
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime16069 : Nat.Prime 16069 := by
  apply prime_from_lucas 16069 2 [2,2,3,13,103]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime103
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness16061 : quadStart 16061 := ⟨prime16061, prime16063, prime16067, prime16069⟩

private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime18041 : Nat.Prime 18041 := by
  apply prime_from_lucas 18041 3 [2,2,2,5,11,41]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime41
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime18043 : Nat.Prime 18043 := by
  apply prime_from_lucas 18043 2 [2,3,31,97]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime97
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime1289 : Nat.Prime 1289 := by norm_num
private theorem prime18047 : Nat.Prime 18047 := by
  apply prime_from_lucas 18047 5 [2,7,1289]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime1289
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime18049 : Nat.Prime 18049 := by
  apply prime_from_lucas 18049 13 [2,2,2,2,2,2,2,3,47]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime47
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness18041 : quadStart 18041 := ⟨prime18041, prime18043, prime18047, prime18049⟩

private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime25301 : Nat.Prime 25301 := by
  apply prime_from_lucas 25301 3 [2,2,5,5,11,23]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime11
    · exact prime23
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime4217 : Nat.Prime 4217 := by norm_num
private theorem prime25303 : Nat.Prime 25303 := by
  apply prime_from_lucas 25303 3 [2,3,4217]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime4217
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime3163 : Nat.Prime 3163 := by norm_num
private theorem prime12653 : Nat.Prime 12653 := by
  apply prime_from_lucas 12653 2 [2,2,3163]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3163
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime25307 : Nat.Prime 25307 := by
  apply prime_from_lucas 25307 2 [2,12653]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    · exact prime2
    · exact prime12653
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> decide +kernel
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime25309 : Nat.Prime 25309 := by
  apply prime_from_lucas 25309 13 [2,2,3,3,19,37]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime19
    · exact prime37
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness25301 : quadStart 25301 := ⟨prime25301, prime25303, prime25307, prime25309⟩

private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime31721 : Nat.Prime 31721 := by
  apply prime_from_lucas 31721 11 [2,2,2,5,13,61]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime61
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime311 : Nat.Prime 311 := by norm_num
private theorem prime31723 : Nat.Prime 31723 := by
  apply prime_from_lucas 31723 3 [2,3,17,311]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime311
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime547 : Nat.Prime 547 := by norm_num
private theorem prime31727 : Nat.Prime 31727 := by
  apply prime_from_lucas 31727 5 [2,29,547]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime29
    · exact prime547
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime661 : Nat.Prime 661 := by norm_num
private theorem prime31729 : Nat.Prime 31729 := by
  apply prime_from_lucas 31729 7 [2,2,2,2,3,661]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime661
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness31721 : quadStart 31721 := ⟨prime31721, prime31723, prime31727, prime31729⟩

private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime34841 : Nat.Prime 34841 := by
  apply prime_from_lucas 34841 3 [2,2,2,5,13,67]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime67
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime5807 : Nat.Prime 5807 := by norm_num
private theorem prime34843 : Nat.Prime 34843 := by
  apply prime_from_lucas 34843 2 [2,3,5807]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5807
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime34847 : Nat.Prime 34847 := by
  apply prime_from_lucas 34847 7 [2,7,19,131]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime19
    · exact prime131
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime34849 : Nat.Prime 34849 := by
  apply prime_from_lucas 34849 7 [2,2,2,2,2,3,3,11,11]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime11
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness34841 : quadStart 34841 := ⟨prime34841, prime34843, prime34847, prime34849⟩

private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime43781 : Nat.Prime 43781 := by
  apply prime_from_lucas 43781 2 [2,2,5,11,199]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime199
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7297 : Nat.Prime 7297 := by norm_num
private theorem prime43783 : Nat.Prime 43783 := by
  apply prime_from_lucas 43783 3 [2,3,7297]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime7297
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime421 : Nat.Prime 421 := by norm_num
private theorem prime21893 : Nat.Prime 21893 := by
  apply prime_from_lucas 21893 2 [2,2,13,421]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime13
    · exact prime421
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime43787 : Nat.Prime 43787 := by
  apply prime_from_lucas 43787 2 [2,21893]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    · exact prime2
    · exact prime21893
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> decide +kernel
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime43789 : Nat.Prime 43789 := by
  apply prime_from_lucas 43789 6 [2,2,3,41,89]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime41
    · exact prime89
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness43781 : quadStart 43781 := ⟨prime43781, prime43783, prime43787, prime43789⟩

private theorem prime67211 : Nat.Prime 67211 := by
  apply prime_from_lucas 67211 2 [2,5,11,13,47]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime13
    · exact prime47
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1867 : Nat.Prime 1867 := by norm_num
private theorem prime67213 : Nat.Prime 67213 := by
  apply prime_from_lucas 67213 2 [2,2,3,3,1867]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime1867
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime4201 : Nat.Prime 4201 := by norm_num
private theorem prime67217 : Nat.Prime 67217 := by
  apply prime_from_lucas 67217 3 [2,2,2,2,4201]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime4201
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime659 : Nat.Prime 659 := by norm_num
private theorem prime67219 : Nat.Prime 67219 := by
  apply prime_from_lucas 67219 11 [2,3,17,659]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime659
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness67211 : quadStart 67211 := ⟨prime67211, prime67213, prime67217, prime67219⟩

end QuadExtension
