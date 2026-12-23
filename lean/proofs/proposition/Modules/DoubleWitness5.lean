import Target
import PrimeCertificates

namespace QuadExtension

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime1019 : Nat.Prime 1019 := by norm_num
private theorem prime827672561 : Nat.Prime 827672561 := by
  apply prime_from_lucas 827672561 3 [2,2,2,2,5,11,13,71,1019]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime13
    · exact prime71
    · exact prime1019
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime1489 : Nat.Prime 1489 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime30881 : Nat.Prime 30881 := by
  apply prime_from_lucas 30881 3 [2,2,2,2,2,5,193]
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
    · exact prime5
    · exact prime193
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime827672563 : Nat.Prime 827672563 := by
  apply prime_from_lucas 827672563 2 [2,3,3,1489,30881]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime1489
    · exact prime30881
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime241 : Nat.Prime 241 := by norm_num
private theorem prime1291 : Nat.Prime 1291 := by norm_num
private theorem prime12911 : Nat.Prime 12911 := by
  apply prime_from_lucas 12911 23 [2,5,1291]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime1291
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime827672567 : Nat.Prime 827672567 := by
  apply prime_from_lucas 827672567 10 [2,7,19,241,12911]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime19
    · exact prime241
    · exact prime12911
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime113 : Nat.Prime 113 := by norm_num
private theorem prime2963 : Nat.Prime 2963 := by norm_num
private theorem prime827672569 : Nat.Prime 827672569 := by
  apply prime_from_lucas 827672569 7 [2,2,2,3,103,113,2963]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime103
    · exact prime113
    · exact prime2963
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness827672561 : quadStart 827672561 := ⟨prime827672561, prime827672563, prime827672567, prime827672569⟩

private theorem prime2389 : Nat.Prime 2389 := by norm_num
private theorem prime2887 : Nat.Prime 2887 := by norm_num
private theorem prime41382259 : Nat.Prime 41382259 := by
  apply prime_from_lucas 41382259 2 [2,3,2389,2887]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime2389
    · exact prime2887
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1655290361 : Nat.Prime 1655290361 := by
  apply prime_from_lucas 1655290361 3 [2,2,2,5,41382259]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime41382259
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime4481 : Nat.Prime 4481 := by norm_num
private theorem prime1655290363 : Nat.Prime 1655290363 := by
  apply prime_from_lucas 1655290363 2 [2,3,11,29,193,4481]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime29
    · exact prime193
    · exact prime4481
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6113 : Nat.Prime 6113 := by norm_num
private theorem prime4513 : Nat.Prime 4513 := by norm_num
private theorem prime135391 : Nat.Prime 135391 := by
  apply prime_from_lucas 135391 3 [2,3,5,4513]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime4513
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1655290367 : Nat.Prime 1655290367 := by
  apply prime_from_lucas 1655290367 5 [2,6113,135391]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime6113
    · exact prime135391
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime7643 : Nat.Prime 7643 := by norm_num
private theorem prime1655290369 : Nat.Prime 1655290369 := by
  apply prime_from_lucas 1655290369 7 [2,2,2,2,2,2,2,2,2,3,3,47,7643]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime47
    · exact prime7643
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness1655290361 : quadStart 1655290361 := ⟨prime1655290361, prime1655290363, prime1655290367, prime1655290369⟩

private theorem prime163 : Nat.Prime 163 := by norm_num
private theorem prime577 : Nat.Prime 577 := by norm_num
private theorem prime15048161 : Nat.Prime 15048161 := by
  apply prime_from_lucas 15048161 3 [2,2,2,2,2,5,163,577]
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
    · exact prime5
    · exact prime163
    · exact prime577
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1655297711 : Nat.Prime 1655297711 := by
  apply prime_from_lucas 1655297711 7 [2,5,11,15048161]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime15048161
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime4637 : Nat.Prime 4637 := by norm_num
private theorem prime1655297713 : Nat.Prime 1655297713 := by
  apply prime_from_lucas 1655297713 7 [2,2,2,2,3,3,37,67,4637]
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
    · exact prime37
    · exact prime67
    · exact prime4637
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime367 : Nat.Prime 367 := by norm_num
private theorem prime18793 : Nat.Prime 18793 := by
  apply prime_from_lucas 18793 5 [2,2,2,3,3,3,3,29]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime29
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime187931 : Nat.Prime 187931 := by
  apply prime_from_lucas 187931 2 [2,5,18793]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime18793
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime1127587 : Nat.Prime 1127587 := by
  apply prime_from_lucas 1127587 5 [2,3,187931]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime187931
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime1655297717 : Nat.Prime 1655297717 := by
  apply prime_from_lucas 1655297717 2 [2,2,367,1127587]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime367
    · exact prime1127587
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime83 : Nat.Prime 83 := by norm_num
private theorem prime8501 : Nat.Prime 8501 := by norm_num
private theorem prime1655297719 : Nat.Prime 1655297719 := by
  apply prime_from_lucas 1655297719 6 [2,3,17,23,83,8501]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime23
    · exact prime83
    · exact prime8501
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness1655297711 : quadStart 1655297711 := ⟨prime1655297711, prime1655297713, prime1655297717, prime1655297719⟩

private theorem prime257 : Nat.Prime 257 := by norm_num
private theorem prime107 : Nat.Prime 107 := by norm_num
private theorem prime463 : Nat.Prime 463 := by norm_num
private theorem prime99083 : Nat.Prime 99083 := by
  apply prime_from_lucas 99083 2 [2,107,463]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime107
    · exact prime463
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime3310363031 : Nat.Prime 3310363031 := by
  apply prime_from_lucas 3310363031 19 [2,5,13,257,99083]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime257
    · exact prime99083
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime829 : Nat.Prime 829 := by norm_num
private theorem prime49741 : Nat.Prime 49741 := by
  apply prime_from_lucas 49741 2 [2,2,3,5,829]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime829
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3310363033 : Nat.Prime 3310363033 := by
  apply prime_from_lucas 3310363033 5 [2,2,2,3,47,59,49741]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime59
    · exact prime49741
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1609 : Nat.Prime 1609 := by norm_num
private theorem prime6197 : Nat.Prime 6197 := by norm_num
private theorem prime3310363037 : Nat.Prime 3310363037 := by
  apply prime_from_lucas 3310363037 2 [2,2,83,1609,6197]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime83
    · exact prime1609
    · exact prime6197
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime857 : Nat.Prime 857 := by norm_num
private theorem prime6637 : Nat.Prime 6637 := by norm_num
private theorem prime3310363039 : Nat.Prime 3310363039 := by
  apply prime_from_lucas 3310363039 3 [2,3,97,857,6637]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime97
    · exact prime857
    · exact prime6637
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness3310363031 : quadStart 3310363031 := ⟨prime3310363031, prime3310363033, prime3310363037, prime3310363039⟩

private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime109 : Nat.Prime 109 := by norm_num
private theorem prime3310568711 : Nat.Prime 3310568711 := by
  apply prime_from_lucas 3310568711 7 [2,5,23,37,43,83,109]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime23
    · exact prime37
    · exact prime43
    · exact prime83
    · exact prime109
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7451 : Nat.Prime 7451 := by norm_num
private theorem prime3310568713 : Nat.Prime 3310568713 := by
  apply prime_from_lucas 3310568713 5 [2,2,2,3,3,3,11,11,17,7451]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime11
    · exact prime17
    · exact prime7451
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime547 : Nat.Prime 547 := by norm_num
private theorem prime1279 : Nat.Prime 1279 := by norm_num
private theorem prime3310568717 : Nat.Prime 3310568717 := by
  apply prime_from_lucas 3310568717 3 [2,2,7,13,13,547,1279]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime7
    · exact prime13
    · exact prime13
    · exact prime547
    · exact prime1279
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime149 : Nat.Prime 149 := by norm_num
private theorem prime3310568719 : Nat.Prime 3310568719 := by
  apply prime_from_lucas 3310568719 3 [2,3,29,149,149,857]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime149
    · exact prime149
    · exact prime857
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness3310568711 : quadStart 3310568711 := ⟨prime3310568711, prime3310568713, prime3310568717, prime3310568719⟩

private theorem prime4621 : Nat.Prime 4621 := by norm_num
private theorem prime17909 : Nat.Prime 17909 := by
  apply prime_from_lucas 17909 2 [2,2,11,11,37]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime11
    · exact prime11
    · exact prime37
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6620599121 : Nat.Prime 6620599121 := by
  apply prime_from_lucas 6620599121 3 [2,2,2,2,5,4621,17909]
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
    · exact prime4621
    · exact prime17909
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1787 : Nat.Prime 1787 := by norm_num
private theorem prime102913 : Nat.Prime 102913 := by
  apply prime_from_lucas 102913 5 [2,2,2,2,2,2,2,2,2,3,67]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime67
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime1103433187 : Nat.Prime 1103433187 := by
  apply prime_from_lucas 1103433187 2 [2,3,1787,102913]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime1787
    · exact prime102913
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6620599123 : Nat.Prime 6620599123 := by
  apply prime_from_lucas 6620599123 2 [2,3,1103433187]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime1103433187
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime1655149781 : Nat.Prime 1655149781 := by
  apply prime_from_lucas 1655149781 2 [2,2,5,4621,17909]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime4621
    · exact prime17909
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime3310299563 : Nat.Prime 3310299563 := by
  apply prime_from_lucas 3310299563 2 [2,1655149781]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    · exact prime2
    · exact prime1655149781
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> decide +kernel
private theorem prime6620599127 : Nat.Prime 6620599127 := by
  apply prime_from_lucas 6620599127 5 [2,3310299563]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    · exact prime2
    · exact prime3310299563
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> decide +kernel
private theorem prime2621 : Nat.Prime 2621 := by norm_num
private theorem prime83873 : Nat.Prime 83873 := by
  apply prime_from_lucas 83873 3 [2,2,2,2,2,2621]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime2621
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6620599129 : Nat.Prime 6620599129 := by
  apply prime_from_lucas 6620599129 34 [2,2,2,3,11,13,23,83873]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime13
    · exact prime23
    · exact prime83873
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness6620599121 : quadStart 6620599121 := ⟨prime6620599121, prime6620599123, prime6620599127, prime6620599129⟩

private theorem prime269 : Nat.Prime 269 := by norm_num
private theorem prime189377 : Nat.Prime 189377 := by
  apply prime_from_lucas 189377 3 [2,2,2,2,2,2,11,269]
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
    · exact prime11
    · exact prime269
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime7196327 : Nat.Prime 7196327 := by
  apply prime_from_lucas 7196327 5 [2,19,189377]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact prime2
    · exact prime19
    · exact prime189377
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
private theorem prime6620620841 : Nat.Prime 6620620841 := by
  apply prime_from_lucas 6620620841 3 [2,2,2,5,23,7196327]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime5
    · exact prime23
    · exact prime7196327
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime449 : Nat.Prime 449 := by norm_num
private theorem prime677 : Nat.Prime 677 := by norm_num
private theorem prime74471 : Nat.Prime 74471 := by
  apply prime_from_lucas 74471 11 [2,5,11,677]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime677
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6620620843 : Nat.Prime 6620620843 := by
  apply prime_from_lucas 6620620843 3 [2,3,3,11,449,74471]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime11
    · exact prime449
    · exact prime74471
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime593 : Nat.Prime 593 := by norm_num
private theorem prime797473 : Nat.Prime 797473 := by
  apply prime_from_lucas 797473 7 [2,2,2,2,2,3,3,3,13,71]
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
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime13
    · exact prime71
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime6620620847 : Nat.Prime 6620620847 := by
  apply prime_from_lucas 6620620847 7 [2,7,593,797473]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime593
    · exact prime797473
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime487 : Nat.Prime 487 := by norm_num
private theorem prime4643 : Nat.Prime 4643 := by norm_num
private theorem prime6620620849 : Nat.Prime 6620620849 := by
  apply prime_from_lucas 6620620849 7 [2,2,2,2,3,61,487,4643]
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
    · exact prime61
    · exact prime487
    · exact prime4643
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem witness6620620841 : quadStart 6620620841 := ⟨prime6620620841, prime6620620843, prime6620620847, prime6620620849⟩

end QuadExtension
