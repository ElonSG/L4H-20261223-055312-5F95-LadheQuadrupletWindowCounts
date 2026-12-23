import Target
import PrimeCertificates

namespace QuadExtension

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime181 : Nat.Prime 181 := by norm_num
private theorem prime3607 : Nat.Prime 3607 := by norm_num
private theorem prime6528671 : Nat.Prime 6528671 := by
  apply prime_from_lucas 6528671 7 [2,5,181,3607]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime181
    · exact prime3607
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime1889 : Nat.Prime 1889 := by norm_num
private theorem prime22669 : Nat.Prime 22669 := by
  apply prime_from_lucas 22669 2 [2,2,3,1889]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime1889
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6528673 : Nat.Prime 6528673 := by
  apply prime_from_lucas 6528673 10 [2,2,2,2,2,3,3,22669]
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
    · exact prime3
    · exact prime22669
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime6528677 : Nat.Prime 6528677 := by
  apply prime_from_lucas 6528677 2 [2,2,7,11,11,41,47]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime7
    · exact prime11
    · exact prime11
    · exact prime41
    · exact prime47
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime83701 : Nat.Prime 83701 := by
  apply prime_from_lucas 83701 6 [2,2,3,3,3,5,5,31]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime5
    · exact prime5
    · exact prime31
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6528679 : Nat.Prime 6528679 := by
  apply prime_from_lucas 6528679 11 [2,3,13,83701]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime83701
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness6528671 : quadStart 6528671 := ⟨prime6528671, prime6528673, prime6528677, prime6528679⟩

private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime457 : Nat.Prime 457 := by norm_num
private theorem prime259577 : Nat.Prime 259577 := by
  apply prime_from_lucas 259577 3 [2,2,2,71,457]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime71
    · exact prime457
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime12978851 : Nat.Prime 12978851 := by
  apply prime_from_lucas 12978851 2 [2,5,5,259577]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime259577
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime179 : Nat.Prime 179 := by norm_num
private theorem prime20407 : Nat.Prime 20407 := by
  apply prime_from_lucas 20407 5 [2,3,19,179]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime179
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime12978853 : Nat.Prime 12978853 := by
  apply prime_from_lucas 12978853 2 [2,2,3,53,20407]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime53
    · exact prime20407
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime523 : Nat.Prime 523 := by norm_num
private theorem prime147487 : Nat.Prime 147487 := by
  apply prime_from_lucas 147487 3 [2,3,47,523]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime523
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime12978857 : Nat.Prime 12978857 := by
  apply prime_from_lucas 12978857 3 [2,2,2,11,147487]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime11
    · exact prime147487
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime313 : Nat.Prime 313 := by norm_num
private theorem prime6911 : Nat.Prime 6911 := by norm_num
private theorem prime12978859 : Nat.Prime 12978859 := by
  apply prime_from_lucas 12978859 3 [2,3,313,6911]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime313
    · exact prime6911
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness12978851 : quadStart 12978851 := ⟨prime12978851, prime12978853, prime12978857, prime12978859⟩

private theorem prime3167 : Nat.Prime 3167 := by norm_num
private theorem prime12984701 : Nat.Prime 12984701 := by
  apply prime_from_lucas 12984701 2 [2,2,5,5,41,3167]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime41
    · exact prime3167
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime127301 : Nat.Prime 127301 := by
  apply prime_from_lucas 127301 2 [2,2,5,5,19,67]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime19
    · exact prime67
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime12984703 : Nat.Prime 12984703 := by
  apply prime_from_lucas 12984703 3 [2,3,17,127301]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime127301
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime3581 : Nat.Prime 3581 := by norm_num
private theorem prime12984707 : Nat.Prime 12984707 := by
  apply prime_from_lucas 12984707 2 [2,7,7,37,3581]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime7
    · exact prime37
    · exact prime3581
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime98369 : Nat.Prime 98369 := by
  apply prime_from_lucas 98369 3 [2,2,2,2,2,2,29,53]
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
    · exact prime2
    · exact prime29
    · exact prime53
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime12984709 : Nat.Prime 12984709 := by
  apply prime_from_lucas 12984709 6 [2,2,3,11,98369]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime98369
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness12984701 : quadStart 12984701 := ⟨prime12984701, prime12984703, prime12984707, prime12984709⟩

private theorem prime433 : Nat.Prime 433 := by norm_num
private theorem prime58889 : Nat.Prime 58889 := by
  apply prime_from_lucas 58889 3 [2,2,2,17,433]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime17
    · exact prime433
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime25911161 : Nat.Prime 25911161 := by
  apply prime_from_lucas 25911161 3 [2,2,2,5,11,58889]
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
    · exact prime58889
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime293 : Nat.Prime 293 := by norm_num
private theorem prime25911163 : Nat.Prime 25911163 := by
  apply prime_from_lucas 25911163 5 [2,3,3,17,17,17,293]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime17
    · exact prime17
    · exact prime17
    · exact prime293
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7603 : Nat.Prime 7603 := by norm_num
private theorem prime182473 : Nat.Prime 182473 := by
  apply prime_from_lucas 182473 5 [2,2,2,3,7603]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime7603
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime25911167 : Nat.Prime 25911167 := by
  apply prime_from_lucas 25911167 5 [2,71,182473]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime71
    · exact prime182473
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime5623 : Nat.Prime 5623 := by norm_num
private theorem prime67477 : Nat.Prime 67477 := by
  apply prime_from_lucas 67477 2 [2,2,3,5623]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime5623
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime25911169 : Nat.Prime 25911169 := by
  apply prime_from_lucas 25911169 17 [2,2,2,2,2,2,2,3,67477]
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
    · exact prime67477
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness25911161 : quadStart 25911161 := ⟨prime25911161, prime25911163, prime25911167, prime25911169⟩

private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime30161 : Nat.Prime 30161 := by
  apply prime_from_lucas 30161 3 [2,2,2,2,5,13,29]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime29
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime25938461 : Nat.Prime 25938461 := by
  apply prime_from_lucas 25938461 2 [2,2,5,43,30161]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime43
    · exact prime30161
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3853 : Nat.Prime 3853 := by norm_num
private theorem prime393007 : Nat.Prime 393007 := by
  apply prime_from_lucas 393007 3 [2,3,17,3853]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime3853
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime25938463 : Nat.Prime 25938463 := by
  apply prime_from_lucas 25938463 3 [2,3,11,393007]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime393007
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime653 : Nat.Prime 653 := by norm_num
private theorem prime331 : Nat.Prime 331 := by norm_num
private theorem prime19861 : Nat.Prime 19861 := by
  apply prime_from_lucas 19861 11 [2,2,3,5,331]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime331
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime25938467 : Nat.Prime 25938467 := by
  apply prime_from_lucas 25938467 2 [2,653,19861]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime653
    · exact prime19861
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime223 : Nat.Prime 223 := by norm_num
private theorem prime359 : Nat.Prime 359 := by norm_num
private theorem prime25938469 : Nat.Prime 25938469 := by
  apply prime_from_lucas 25938469 10 [2,2,3,3,3,3,223,359]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime223
    · exact prime359
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness25938461 : quadStart 25938461 := ⟨prime25938461, prime25938463, prime25938467, prime25938469⟩

private theorem prime197 : Nat.Prime 197 := by norm_num
private theorem prime2389 : Nat.Prime 2389 := by norm_num
private theorem prime51769631 : Nat.Prime 51769631 := by
  apply prime_from_lucas 51769631 7 [2,5,11,197,2389]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime197
    · exact prime2389
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime2963 : Nat.Prime 2963 := by norm_num
private theorem prime539267 : Nat.Prime 539267 := by
  apply prime_from_lucas 539267 2 [2,7,13,2963]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime13
    · exact prime2963
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime51769633 : Nat.Prime 51769633 := by
  apply prime_from_lucas 51769633 13 [2,2,2,2,2,3,539267]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime539267
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime12942409 : Nat.Prime 12942409 := by
  apply prime_from_lucas 12942409 11 [2,2,2,3,539267]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime539267
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime51769637 : Nat.Prime 51769637 := by
  apply prime_from_lucas 51769637 2 [2,2,12942409]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime12942409
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime277 : Nat.Prime 277 := by norm_num
private theorem prime3461 : Nat.Prime 3461 := by norm_num
private theorem prime51769639 : Nat.Prime 51769639 := by
  apply prime_from_lucas 51769639 3 [2,3,3,3,277,3461]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime277
    · exact prime3461
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness51769631 : quadStart 51769631 := ⟨prime51769631, prime51769633, prime51769637, prime51769639⟩

private theorem prime1097 : Nat.Prime 1097 := by norm_num
private theorem prime4721 : Nat.Prime 4721 := by norm_num
private theorem prime51789371 : Nat.Prime 51789371 := by
  apply prime_from_lucas 51789371 2 [2,5,1097,4721]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime1097
    · exact prime4721
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime601 : Nat.Prime 601 := by norm_num
private theorem prime51789373 : Nat.Prime 51789373 := by
  apply prime_from_lucas 51789373 2 [2,2,3,43,167,601]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime167
    · exact prime601
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime233 : Nat.Prime 233 := by norm_num
private theorem prime51789377 : Nat.Prime 51789377 := by
  apply prime_from_lucas 51789377 3 [2,2,2,2,2,2,23,151,233]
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
    · exact prime23
    · exact prime151
    · exact prime233
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime109 : Nat.Prime 109 := by norm_num
private theorem prime137 : Nat.Prime 137 := by norm_num
private theorem prime29867 : Nat.Prime 29867 := by
  apply prime_from_lucas 29867 2 [2,109,137]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime109
    · exact prime137
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime51789379 : Nat.Prime 51789379 := by
  apply prime_from_lucas 51789379 2 [2,3,17,17,29867]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime17
    · exact prime29867
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness51789371 : quadStart 51789371 := ⟨prime51789371, prime51789373, prime51789377, prime51789379⟩

end QuadExtension
