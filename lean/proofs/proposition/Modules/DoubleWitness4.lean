import Target
import PrimeCertificates

namespace QuadExtension

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime1637 : Nat.Prime 1637 := by norm_num
private theorem prime6323 : Nat.Prime 6323 := by norm_num
private theorem prime103507511 : Nat.Prime 103507511 := by
  apply prime_from_lucas 103507511 7 [2,5,1637,6323]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime1637
    · exact prime6323
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime139123 : Nat.Prime 139123 := by
  apply prime_from_lucas 139123 2 [2,3,3,59,131]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime59
    · exact prime131
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime103507513 : Nat.Prime 103507513 := by
  apply prime_from_lucas 103507513 5 [2,2,2,3,31,139123]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime139123
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime3671 : Nat.Prime 3671 := by norm_num
private theorem prime103507517 : Nat.Prime 103507517 := by
  apply prime_from_lucas 103507517 2 [2,2,7,19,53,3671]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime7
    · exact prime19
    · exact prime53
    · exact prime3671
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime17251253 : Nat.Prime 17251253 := by
  apply prime_from_lucas 17251253 2 [2,2,31,139123]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime31
    · exact prime139123
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime103507519 : Nat.Prime 103507519 := by
  apply prime_from_lucas 103507519 6 [2,3,17251253]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17251253
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
theorem witness103507511 : quadStart 103507511 := ⟨prime103507511, prime103507513, prime103507517, prime103507519⟩

private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime12323 : Nat.Prime 12323 := by
  apply prime_from_lucas 12323 2 [2,61,101]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime61
    · exact prime101
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime10351321 : Nat.Prime 10351321 := by
  apply prime_from_lucas 10351321 11 [2,2,2,3,5,7,12323]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime12323
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime103513211 : Nat.Prime 103513211 := by
  apply prime_from_lucas 103513211 6 [2,5,10351321]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime10351321
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime6079 : Nat.Prime 6079 := by norm_num
private theorem prime103513213 : Nat.Prime 103513213 := by
  apply prime_from_lucas 103513213 6 [2,2,3,3,11,43,6079]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime43
    · exact prime6079
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1373 : Nat.Prime 1373 := by norm_num
private theorem prime103513217 : Nat.Prime 103513217 := by
  apply prime_from_lucas 103513217 3 [2,2,2,2,2,2,2,19,31,1373]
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
    · exact prime19
    · exact prime31
    · exact prime1373
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime1873 : Nat.Prime 1873 := by norm_num
private theorem prime103513219 : Nat.Prime 103513219 := by
  apply prime_from_lucas 103513219 2 [2,3,61,151,1873]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime61
    · exact prime151
    · exact prime1873
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness103513211 : quadStart 103513211 := ⟨prime103513211, prime103513213, prime103513217, prime103513219⟩

private theorem prime5519 : Nat.Prime 5519 := by norm_num
private theorem prime827851 : Nat.Prime 827851 := by
  apply prime_from_lucas 827851 10 [2,3,5,5,5519]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime5
    · exact prime5519
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime206962751 : Nat.Prime 206962751 := by
  apply prime_from_lucas 206962751 7 [2,5,5,5,827851]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime5
    · exact prime827851
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime431 : Nat.Prime 431 := by norm_num
private theorem prime206962753 : Nat.Prime 206962753 := by
  apply prime_from_lucas 206962753 11 [2,2,2,2,2,2,3,41,61,431]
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
    · exact prime3
    · exact prime41
    · exact prime61
    · exact prime431
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime206962757 : Nat.Prime 206962757 := by
  apply prime_from_lucas 206962757 2 [2,2,7,11,11,13,37,127]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime7
    · exact prime11
    · exact prime11
    · exact prime13
    · exact prime37
    · exact prime127
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime421 : Nat.Prime 421 := by norm_num
private theorem prime881 : Nat.Prime 881 := by norm_num
private theorem prime206962759 : Nat.Prime 206962759 := by
  apply prime_from_lucas 206962759 6 [2,3,3,31,421,881]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime31
    · exact prime421
    · exact prime881
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness206962751 : quadStart 206962751 := ⟨prime206962751, prime206962753, prime206962757, prime206962759⟩

private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime367 : Nat.Prime 367 := by norm_num
private theorem prime517471 : Nat.Prime 517471 := by
  apply prime_from_lucas 517471 3 [2,3,5,47,367]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime47
    · exact prime367
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime206988401 : Nat.Prime 206988401 := by
  apply prime_from_lucas 206988401 3 [2,2,2,2,5,5,517471]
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
    · exact prime5
    · exact prime517471
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime2707 : Nat.Prime 2707 := by norm_num
private theorem prime584713 : Nat.Prime 584713 := by
  apply prime_from_lucas 584713 5 [2,2,2,3,3,3,2707]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime2707
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime206988403 : Nat.Prime 206988403 := by
  apply prime_from_lucas 206988403 3 [2,3,59,584713]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime59
    · exact prime584713
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1367 : Nat.Prime 1367 := by norm_num
private theorem prime701 : Nat.Prime 701 := by norm_num
private theorem prime75709 : Nat.Prime 75709 := by
  apply prime_from_lucas 75709 2 [2,2,3,3,3,701]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime701
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime206988407 : Nat.Prime 206988407 := by
  apply prime_from_lucas 206988407 5 [2,1367,75709]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime1367
    · exact prime75709
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime1033 : Nat.Prime 1033 := by norm_num
private theorem prime206988409 : Nat.Prime 206988409 := by
  apply prime_from_lucas 206988409 7 [2,2,2,3,3,11,11,23,1033]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime11
    · exact prime23
    · exact prime1033
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness206988401 : quadStart 206988401 := ⟨prime206988401, prime206988403, prime206988407, prime206988409⟩

private theorem prime383 : Nat.Prime 383 := by norm_num
private theorem prime413842991 : Nat.Prime 413842991 := by
  apply prime_from_lucas 413842991 7 [2,5,11,11,19,47,383]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime11
    · exact prime19
    · exact prime47
    · exact prime383
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime5039 : Nat.Prime 5039 := by norm_num
private theorem prime413842993 : Nat.Prime 413842993 := by
  apply prime_from_lucas 413842993 10 [2,2,2,2,3,29,59,5039]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime59
    · exact prime5039
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime4391 : Nat.Prime 4391 := by norm_num
private theorem prime14780107 : Nat.Prime 14780107 := by
  apply prime_from_lucas 14780107 3 [2,3,3,11,17,4391]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime17
    · exact prime4391
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime413842997 : Nat.Prime 413842997 := by
  apply prime_from_lucas 413842997 2 [2,2,7,14780107]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime7
    · exact prime14780107
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime68973833 : Nat.Prime 68973833 := by
  apply prime_from_lucas 68973833 3 [2,2,2,29,59,5039]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime29
    · exact prime59
    · exact prime5039
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime413842999 : Nat.Prime 413842999 := by
  apply prime_from_lucas 413842999 15 [2,3,68973833]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime68973833
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
theorem witness413842991 : quadStart 413842991 := ⟨prime413842991, prime413842993, prime413842997, prime413842999⟩

private theorem prime15233 : Nat.Prime 15233 := by
  apply prime_from_lucas 15233 3 [2,2,2,2,2,2,2,7,17]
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
    · exact prime7
    · exact prime17
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime413880611 : Nat.Prime 413880611 := by
  apply prime_from_lucas 413880611 2 [2,5,11,13,19,15233]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime13
    · exact prime19
    · exact prime15233
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1699 : Nat.Prime 1699 := by norm_num
private theorem prime98543 : Nat.Prime 98543 := by
  apply prime_from_lucas 98543 5 [2,29,1699]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime29
    · exact prime1699
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime34490051 : Nat.Prime 34490051 := by
  apply prime_from_lucas 34490051 2 [2,5,5,7,98543]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime7
    · exact prime98543
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime413880613 : Nat.Prime 413880613 := by
  apply prime_from_lucas 413880613 2 [2,2,3,34490051]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime34490051
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime241 : Nat.Prime 241 := by norm_num
private theorem prime581293 : Nat.Prime 581293 := by
  apply prime_from_lucas 581293 2 [2,2,3,3,67,241]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime67
    · exact prime241
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime413880617 : Nat.Prime 413880617 := by
  apply prime_from_lucas 413880617 3 [2,2,2,89,581293]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime89
    · exact prime581293
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime467 : Nat.Prime 467 := by norm_num
private theorem prime373 : Nat.Prime 373 := by norm_num
private theorem prime147709 : Nat.Prime 147709 := by
  apply prime_from_lucas 147709 2 [2,2,3,3,11,373]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime373
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime413880619 : Nat.Prime 413880619 := by
  apply prime_from_lucas 413880619 10 [2,3,467,147709]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime467
    · exact prime147709
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness413880611 : quadStart 413880611 := ⟨prime413880611, prime413880613, prime413880617, prime413880619⟩

private theorem prime20681 : Nat.Prime 20681 := by
  apply prime_from_lucas 20681 3 [2,2,2,5,11,47]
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
    · exact prime47
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime124087 : Nat.Prime 124087 := by
  apply prime_from_lucas 124087 3 [2,3,20681]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime20681
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime827660291 : Nat.Prime 827660291 := by
  apply prime_from_lucas 827660291 2 [2,5,23,29,124087]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime23
    · exact prime29
    · exact prime124087
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime137 : Nat.Prime 137 := by norm_num
private theorem prime26497 : Nat.Prime 26497 := by
  apply prime_from_lucas 26497 5 [2,2,2,2,2,2,2,3,3,23]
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
    · exact prime3
    · exact prime3
    · exact prime23
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime827660293 : Nat.Prime 827660293 := by
  apply prime_from_lucas 827660293 2 [2,2,3,19,137,26497]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime137
    · exact prime26497
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1153 : Nat.Prime 1153 := by norm_num
private theorem prime1693 : Nat.Prime 1693 := by norm_num
private theorem prime827660297 : Nat.Prime 827660297 := by
  apply prime_from_lucas 827660297 3 [2,2,2,53,1153,1693]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime53
    · exact prime1153
    · exact prime1693
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime137943383 : Nat.Prime 137943383 := by
  apply prime_from_lucas 137943383 5 [2,19,137,26497]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime19
    · exact prime137
    · exact prime26497
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime827660299 : Nat.Prime 827660299 := by
  apply prime_from_lucas 827660299 2 [2,3,137943383]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime137943383
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
theorem witness827660291 : quadStart 827660291 := ⟨prime827660291, prime827660293, prime827660297, prime827660299⟩

end QuadExtension
