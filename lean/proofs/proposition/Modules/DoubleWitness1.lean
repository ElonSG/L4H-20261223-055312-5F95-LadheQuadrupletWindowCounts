import Target
import PrimeCertificates

namespace QuadExtension

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime6949 : Nat.Prime 6949 := by norm_num
private theorem prime69491 : Nat.Prime 69491 := by
  apply prime_from_lucas 69491 2 [2,5,6949]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime6949
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5791 : Nat.Prime 5791 := by norm_num
private theorem prime69493 : Nat.Prime 69493 := by
  apply prime_from_lucas 69493 2 [2,2,3,5791]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime5791
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime69497 : Nat.Prime 69497 := by
  apply prime_from_lucas 69497 3 [2,2,2,7,17,73]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime7
    · exact prime17
    · exact prime73
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime69499 : Nat.Prime 69499 := by
  apply prime_from_lucas 69499 3 [2,3,3,3,3,3,11,13]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime13
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness69491 : quadStart 69491 := ⟨prime69491, prime69493, prime69497, prime69499⟩

private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime119291 : Nat.Prime 119291 := by
  apply prime_from_lucas 119291 2 [2,5,79,151]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime79
    · exact prime151
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime9941 : Nat.Prime 9941 := by norm_num
private theorem prime119293 : Nat.Prime 119293 := by
  apply prime_from_lucas 119293 5 [2,2,3,9941]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime9941
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime233 : Nat.Prime 233 := by norm_num
private theorem prime119297 : Nat.Prime 119297 := by
  apply prime_from_lucas 119297 3 [2,2,2,2,2,2,2,2,2,233]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime233
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime337 : Nat.Prime 337 := by norm_num
private theorem prime119299 : Nat.Prime 119299 := by
  apply prime_from_lucas 119299 2 [2,3,59,337]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime59
    · exact prime337
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness119291 : quadStart 119291 := ⟨prime119291, prime119293, prime119297, prime119299⟩

private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime122201 : Nat.Prime 122201 := by
  apply prime_from_lucas 122201 3 [2,2,2,5,5,13,47]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime13
    · exact prime47
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime122203 : Nat.Prime 122203 := by
  apply prime_from_lucas 122203 2 [2,3,3,3,31,73]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime31
    · exact prime73
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime122207 : Nat.Prime 122207 := by
  apply prime_from_lucas 122207 7 [2,7,7,29,43]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime7
    · exact prime29
    · exact prime43
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime122209 : Nat.Prime 122209 := by
  apply prime_from_lucas 122209 7 [2,2,2,2,2,3,19,67]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime67
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness122201 : quadStart 122201 := ⟨prime122201, prime122203, prime122207, prime122209⟩

private theorem prime217361 : Nat.Prime 217361 := by
  apply prime_from_lucas 217361 6 [2,2,2,2,5,11,13,19]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime13
    · exact prime19
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime2131 : Nat.Prime 2131 := by norm_num
private theorem prime217363 : Nat.Prime 217363 := by
  apply prime_from_lucas 217363 2 [2,3,17,2131]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime2131
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime251 : Nat.Prime 251 := by norm_num
private theorem prime433 : Nat.Prime 433 := by norm_num
private theorem prime217367 : Nat.Prime 217367 := by
  apply prime_from_lucas 217367 5 [2,251,433]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime251
    · exact prime433
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime3019 : Nat.Prime 3019 := by norm_num
private theorem prime217369 : Nat.Prime 217369 := by
  apply prime_from_lucas 217369 17 [2,2,2,3,3,3019]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3019
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness217361 : quadStart 217361 := ⟨prime217361, prime217363, prime217367, prime217369⟩

private theorem prime593 : Nat.Prime 593 := by norm_num
private theorem prime225341 : Nat.Prime 225341 := by
  apply prime_from_lucas 225341 2 [2,2,5,19,593]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime19
    · exact prime593
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime107 : Nat.Prime 107 := by norm_num
private theorem prime225343 : Nat.Prime 225343 := by
  apply prime_from_lucas 225343 3 [2,3,3,3,3,13,107]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime13
    · exact prime107
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime569 : Nat.Prime 569 := by norm_num
private theorem prime10243 : Nat.Prime 10243 := by
  apply prime_from_lucas 10243 7 [2,3,3,569]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime569
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime225347 : Nat.Prime 225347 := by
  apply prime_from_lucas 225347 5 [2,11,10243]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime11
    · exact prime10243
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime211 : Nat.Prime 211 := by norm_num
private theorem prime225349 : Nat.Prime 225349 := by
  apply prime_from_lucas 225349 2 [2,2,3,89,211]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime89
    · exact prime211
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness225341 : quadStart 225341 := ⟨prime225341, prime225343, prime225347, prime225349⟩

private theorem prime443 : Nat.Prime 443 := by norm_num
private theorem prime420851 : Nat.Prime 420851 := by
  apply prime_from_lucas 420851 2 [2,5,5,19,443]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime19
    · exact prime443
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime2063 : Nat.Prime 2063 := by norm_num
private theorem prime420853 : Nat.Prime 420853 := by
  apply prime_from_lucas 420853 2 [2,2,3,17,2063]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime2063
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1697 : Nat.Prime 1697 := by norm_num
private theorem prime420857 : Nat.Prime 420857 := by
  apply prime_from_lucas 420857 3 [2,2,2,31,1697]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime31
    · exact prime1697
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime227 : Nat.Prime 227 := by norm_num
private theorem prime420859 : Nat.Prime 420859 := by
  apply prime_from_lucas 420859 2 [2,3,3,103,227]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime103
    · exact prime227
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness420851 : quadStart 420851 := ⟨prime420851, prime420853, prime420857, prime420859⟩

private theorem prime971 : Nat.Prime 971 := by norm_num
private theorem prime427241 : Nat.Prime 427241 := by
  apply prime_from_lucas 427241 3 [2,2,2,5,11,971]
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
    · exact prime971
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime2297 : Nat.Prime 2297 := by norm_num
private theorem prime427243 : Nat.Prime 427243 := by
  apply prime_from_lucas 427243 2 [2,3,31,2297]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime2297
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime213623 : Nat.Prime 213623 := by
  apply prime_from_lucas 213623 5 [2,17,61,103]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime17
    · exact prime61
    · exact prime103
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime427247 : Nat.Prime 427247 := by
  apply prime_from_lucas 427247 5 [2,213623]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    · exact prime2
    · exact prime213623
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> decide +kernel
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime427249 : Nat.Prime 427249 := by
  apply prime_from_lucas 427249 19 [2,2,2,2,3,3,3,23,43]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime23
    · exact prime43
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness427241 : quadStart 427241 := ⟨prime427241, prime427243, prime427247, prime427249⟩

end QuadExtension
