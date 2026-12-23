import Target
import PrimeCertificates

namespace QuadExtension

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime4993 : Nat.Prime 4993 := by norm_num
private theorem prime60185623 : Nat.Prime 60185623 := by
  apply prime_from_lucas 60185623 5 [2,3,7,7,41,4993]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime7
    · exact prime41
    · exact prime4993
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13240837061 : Nat.Prime 13240837061 := by
  apply prime_from_lucas 13240837061 3 [2,2,5,11,60185623]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime60185623
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1123 : Nat.Prime 1123 := by norm_num
private theorem prime557 : Nat.Prime 557 := by norm_num
private theorem prime655033 : Nat.Prime 655033 := by
  apply prime_from_lucas 655033 10 [2,2,2,3,7,7,557]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime7
    · exact prime557
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13240837063 : Nat.Prime 13240837063 := by
  apply prime_from_lucas 13240837063 3 [2,3,3,1123,655033]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime1123
    · exact prime655033
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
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
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime137 : Nat.Prime 137 := by norm_num
private theorem prime162209 : Nat.Prime 162209 := by
  apply prime_from_lucas 162209 3 [2,2,2,2,2,37,137]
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
    · exact prime37
    · exact prime137
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime324419 : Nat.Prime 324419 := by
  apply prime_from_lucas 324419 2 [2,162209]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    · exact prime2
    · exact prime162209
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> decide +kernel
private theorem prime13240837067 : Nat.Prime 13240837067 := by
  apply prime_from_lucas 13240837067 2 [2,20407,324419]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime20407
    · exact prime324419
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime719 : Nat.Prime 719 := by norm_num
private theorem prime130859 : Nat.Prime 130859 := by
  apply prime_from_lucas 130859 2 [2,7,13,719]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime13
    · exact prime719
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1103403089 : Nat.Prime 1103403089 := by
  apply prime_from_lucas 1103403089 3 [2,2,2,2,17,31,130859]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime17
    · exact prime31
    · exact prime130859
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13240837069 : Nat.Prime 13240837069 := by
  apply prime_from_lucas 13240837069 2 [2,2,3,1103403089]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime1103403089
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness13240837061 : quadStart 13240837061 := ⟨prime13240837061, prime13240837063, prime13240837067, prime13240837069⟩

private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime8073829 : Nat.Prime 8073829 := by
  apply prime_from_lucas 8073829 2 [2,2,3,3,7,7,23,199]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime7
    · exact prime7
    · exact prime23
    · exact prime199
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime662053979 : Nat.Prime 662053979 := by
  apply prime_from_lucas 662053979 2 [2,41,8073829]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime41
    · exact prime8073829
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime13241079581 : Nat.Prime 13241079581 := by
  apply prime_from_lucas 13241079581 2 [2,2,5,662053979]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime662053979
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1493 : Nat.Prime 1493 := by norm_num
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime173 : Nat.Prime 173 := by norm_num
private theorem prime92383 : Nat.Prime 92383 := by
  apply prime_from_lucas 92383 3 [2,3,89,173]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime89
    · exact prime173
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1478129 : Nat.Prime 1478129 := by
  apply prime_from_lucas 1478129 3 [2,2,2,2,92383]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime92383
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13241079583 : Nat.Prime 13241079583 := by
  apply prime_from_lucas 13241079583 3 [2,3,1493,1478129]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime1493
    · exact prime1478129
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime2011 : Nat.Prime 2011 := by norm_num
private theorem prime4799 : Nat.Prime 4799 := by norm_num
private theorem prime67187 : Nat.Prime 67187 := by
  apply prime_from_lucas 67187 2 [2,7,4799]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime4799
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime13241079587 : Nat.Prime 13241079587 := by
  apply prime_from_lucas 13241079587 2 [2,7,7,2011,67187]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime7
    · exact prime2011
    · exact prime67187
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1021 : Nat.Prime 1021 := by norm_num
private theorem prime307 : Nat.Prime 307 := by norm_num
private theorem prime12281 : Nat.Prime 12281 := by
  apply prime_from_lucas 12281 3 [2,2,2,5,307]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime307
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime100311209 : Nat.Prime 100311209 := by
  apply prime_from_lucas 100311209 3 [2,2,2,1021,12281]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime1021
    · exact prime12281
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13241079589 : Nat.Prime 13241079589 := by
  apply prime_from_lucas 13241079589 2 [2,2,3,11,100311209]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime100311209
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness13241079581 : quadStart 13241079581 := ⟨prime13241079581, prime13241079583, prime13241079587, prime13241079589⟩

end QuadExtension
