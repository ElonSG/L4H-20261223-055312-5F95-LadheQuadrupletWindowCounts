import Target
import PrimeCertificates

namespace QuadExtension

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime263 : Nat.Prime 263 := by norm_num
private theorem prime317 : Nat.Prime 317 := by norm_num
private theorem prime833711 : Nat.Prime 833711 := by
  apply prime_from_lucas 833711 13 [2,5,263,317]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime263
    · exact prime317
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime1579 : Nat.Prime 1579 := by norm_num
private theorem prime833713 : Nat.Prime 833713 := by
  apply prime_from_lucas 833713 10 [2,2,2,2,3,11,1579]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime1579
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime16033 : Nat.Prime 16033 := by
  apply prime_from_lucas 16033 5 [2,2,2,2,2,3,167]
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
    · exact prime167
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime833717 : Nat.Prime 833717 := by
  apply prime_from_lucas 833717 2 [2,2,13,16033]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime13
    · exact prime16033
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime283 : Nat.Prime 283 := by norm_num
private theorem prime491 : Nat.Prime 491 := by norm_num
private theorem prime833719 : Nat.Prime 833719 := by
  apply prime_from_lucas 833719 6 [2,3,283,491]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime283
    · exact prime491
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness833711 : quadStart 833711 := ⟨prime833711, prime833713, prime833717, prime833719⟩

private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime137 : Nat.Prime 137 := by norm_num
private theorem prime837071 : Nat.Prime 837071 := by
  apply prime_from_lucas 837071 7 [2,5,13,47,137]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime47
    · exact prime137
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime5813 : Nat.Prime 5813 := by norm_num
private theorem prime837073 : Nat.Prime 837073 := by
  apply prime_from_lucas 837073 7 [2,2,2,2,3,3,5813]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime5813
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime209269 : Nat.Prime 209269 := by
  apply prime_from_lucas 209269 2 [2,2,3,3,5813]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime5813
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime837077 : Nat.Prime 837077 := by
  apply prime_from_lucas 837077 2 [2,2,209269]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime209269
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime1153 : Nat.Prime 1153 := by norm_num
private theorem prime837079 : Nat.Prime 837079 := by
  apply prime_from_lucas 837079 3 [2,3,11,11,1153]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime11
    · exact prime1153
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness837071 : quadStart 837071 := ⟨prime837071, prime837073, prime837077, prime837079⟩

private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime271 : Nat.Prime 271 := by norm_num
private theorem prime1653101 : Nat.Prime 1653101 := by
  apply prime_from_lucas 1653101 2 [2,2,5,5,61,271]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime61
    · exact prime271
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime1653103 : Nat.Prime 1653103 := by
  apply prime_from_lucas 1653103 5 [2,3,3,3,11,11,11,23]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime11
    · exact prime11
    · exact prime23
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime293 : Nat.Prime 293 := by norm_num
private theorem prime1653107 : Nat.Prime 1653107 := by
  apply prime_from_lucas 1653107 5 [2,7,13,31,293]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime13
    · exact prime31
    · exact prime293
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime347 : Nat.Prime 347 := by norm_num
private theorem prime397 : Nat.Prime 397 := by norm_num
private theorem prime1653109 : Nat.Prime 1653109 := by
  apply prime_from_lucas 1653109 2 [2,2,3,347,397]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime347
    · exact prime397
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness1653101 : quadStart 1653101 := ⟨prime1653101, prime1653103, prime1653107, prime1653109⟩

private theorem prime353 : Nat.Prime 353 := by norm_num
private theorem prime1659101 : Nat.Prime 1659101 := by
  apply prime_from_lucas 1659101 2 [2,2,5,5,47,353]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime5
    · exact prime47
    · exact prime353
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7681 : Nat.Prime 7681 := by norm_num
private theorem prime276517 : Nat.Prime 276517 := by
  apply prime_from_lucas 276517 2 [2,2,3,3,7681]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime7681
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1659103 : Nat.Prime 1659103 := by
  apply prime_from_lucas 1659103 3 [2,3,276517]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime276517
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime281 : Nat.Prime 281 := by norm_num
private theorem prime20233 : Nat.Prime 20233 := by
  apply prime_from_lucas 20233 5 [2,2,2,3,3,281]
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
    · exact prime281
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1659107 : Nat.Prime 1659107 := by
  apply prime_from_lucas 1659107 2 [2,41,20233]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime41
    · exact prime20233
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime1571 : Nat.Prime 1571 := by norm_num
private theorem prime12569 : Nat.Prime 12569 := by
  apply prime_from_lucas 12569 3 [2,2,2,1571]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime1571
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1659109 : Nat.Prime 1659109 := by
  apply prime_from_lucas 1659109 2 [2,2,3,11,12569]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime12569
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness1659101 : quadStart 1659101 := ⟨prime1659101, prime1659103, prime1659107, prime1659109⟩

private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime1327 : Nat.Prime 1327 := by norm_num
private theorem prime3277691 : Nat.Prime 3277691 := by
  apply prime_from_lucas 3277691 2 [2,5,13,19,1327]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime19
    · exact prime1327
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime3277693 : Nat.Prime 3277693 := by
  apply prime_from_lucas 3277693 2 [2,2,3,3,3,11,31,89]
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
    · exact prime11
    · exact prime31
    · exact prime89
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime883 : Nat.Prime 883 := by norm_num
private theorem prime3277697 : Nat.Prime 3277697 := by
  apply prime_from_lucas 3277697 3 [2,2,2,2,2,2,2,29,883]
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
    · exact prime29
    · exact prime883
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime546283 : Nat.Prime 546283 := by
  apply prime_from_lucas 546283 2 [2,3,3,11,31,89]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime31
    · exact prime89
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3277699 : Nat.Prime 3277699 := by
  apply prime_from_lucas 3277699 14 [2,3,546283]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime546283
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
theorem witness3277691 : quadStart 3277691 := ⟨prime3277691, prime3277693, prime3277697, prime3277699⟩

private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime3109 : Nat.Prime 3109 := by norm_num
private theorem prime3295541 : Nat.Prime 3295541 := by
  apply prime_from_lucas 3295541 3 [2,2,5,53,3109]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime53
    · exact prime3109
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime967 : Nat.Prime 967 := by norm_num
private theorem prime549257 : Nat.Prime 549257 := by
  apply prime_from_lucas 549257 3 [2,2,2,71,967]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime71
    · exact prime967
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3295543 : Nat.Prime 3295543 := by
  apply prime_from_lucas 3295543 3 [2,3,549257]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime549257
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime5843 : Nat.Prime 5843 := by norm_num
private theorem prime35059 : Nat.Prime 35059 := by
  apply prime_from_lucas 35059 10 [2,3,5843]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5843
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime3295547 : Nat.Prime 3295547 := by
  apply prime_from_lucas 3295547 2 [2,47,35059]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime47
    · exact prime35059
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime2953 : Nat.Prime 2953 := by norm_num
private theorem prime3295549 : Nat.Prime 3295549 := by
  apply prime_from_lucas 3295549 2 [2,2,3,3,31,2953]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime31
    · exact prime2953
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness3295541 : quadStart 3295541 := ⟨prime3295541, prime3295543, prime3295547, prime3295549⟩

private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime81401 : Nat.Prime 81401 := by
  apply prime_from_lucas 81401 3 [2,2,2,5,5,11,37]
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
    · exact prime11
    · exact prime37
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6512081 : Nat.Prime 6512081 := by
  apply prime_from_lucas 6512081 3 [2,2,2,2,5,81401]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime81401
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime251 : Nat.Prime 251 := by norm_num
private theorem prime47189 : Nat.Prime 47189 := by
  apply prime_from_lucas 47189 2 [2,2,47,251]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime47
    · exact prime251
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6512083 : Nat.Prime 6512083 := by
  apply prime_from_lucas 6512083 3 [2,3,23,47189]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime47189
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime461 : Nat.Prime 461 := by norm_num
private theorem prime1009 : Nat.Prime 1009 := by norm_num
private theorem prime6512087 : Nat.Prime 6512087 := by
  apply prime_from_lucas 6512087 5 [2,7,461,1009]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime461
    · exact prime1009
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime1451 : Nat.Prime 1451 := by norm_num
private theorem prime6512089 : Nat.Prime 6512089 := by
  apply prime_from_lucas 6512089 21 [2,2,2,3,11,17,1451]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime17
    · exact prime1451
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness6512081 : quadStart 6512081 := ⟨prime6512081, prime6512083, prime6512087, prime6512089⟩

end QuadExtension
