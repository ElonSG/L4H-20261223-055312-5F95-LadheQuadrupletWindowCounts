import Chain
import DoubleWitness0
import DoubleWitness1
import DoubleWitness2
import DoubleWitness3
import DoubleWitness4
import DoubleWitness5
import DoubleWitness6

namespace QuadExtension

private theorem step0 : DoubleCoverage 9431 16053 :=
  double_step witness16061 witness18041 (by decide) (by decide) (by decide)

private theorem cover0 : DoubleCoverage 9431 16053 :=
  step0

private theorem step1 : DoubleCoverage 16053 25293 :=
  double_step witness25301 witness31721 (by decide) (by decide) (by decide)

private theorem cover1 : DoubleCoverage 9431 25293 :=
  join_double cover0 step1

private theorem step2 : DoubleCoverage 25293 34833 :=
  double_step witness34841 witness43781 (by decide) (by decide) (by decide)

private theorem cover2 : DoubleCoverage 9431 34833 :=
  join_double cover1 step2

private theorem step3 : DoubleCoverage 34833 67203 :=
  double_step witness67211 witness69491 (by decide) (by decide) (by decide)

private theorem cover3 : DoubleCoverage 9431 67203 :=
  join_double cover2 step3

private theorem step4 : DoubleCoverage 67203 119283 :=
  double_step witness119291 witness122201 (by decide) (by decide) (by decide)

private theorem cover4 : DoubleCoverage 9431 119283 :=
  join_double cover3 step4

private theorem step5 : DoubleCoverage 119283 217353 :=
  double_step witness217361 witness225341 (by decide) (by decide) (by decide)

private theorem cover5 : DoubleCoverage 9431 217353 :=
  join_double cover4 step5

private theorem step6 : DoubleCoverage 217353 420843 :=
  double_step witness420851 witness427241 (by decide) (by decide) (by decide)

private theorem cover6 : DoubleCoverage 9431 420843 :=
  join_double cover5 step6

private theorem step7 : DoubleCoverage 420843 833703 :=
  double_step witness833711 witness837071 (by decide) (by decide) (by decide)

private theorem cover7 : DoubleCoverage 9431 833703 :=
  join_double cover6 step7

private theorem step8 : DoubleCoverage 833703 1653093 :=
  double_step witness1653101 witness1659101 (by decide) (by decide) (by decide)

private theorem cover8 : DoubleCoverage 9431 1653093 :=
  join_double cover7 step8

private theorem step9 : DoubleCoverage 1653093 3277683 :=
  double_step witness3277691 witness3295541 (by decide) (by decide) (by decide)

private theorem cover9 : DoubleCoverage 9431 3277683 :=
  join_double cover8 step9

private theorem step10 : DoubleCoverage 3277683 6512073 :=
  double_step witness6512081 witness6528671 (by decide) (by decide) (by decide)

private theorem cover10 : DoubleCoverage 9431 6512073 :=
  join_double cover9 step10

private theorem step11 : DoubleCoverage 6512073 12978843 :=
  double_step witness12978851 witness12984701 (by decide) (by decide) (by decide)

private theorem cover11 : DoubleCoverage 9431 12978843 :=
  join_double cover10 step11

private theorem step12 : DoubleCoverage 12978843 25911153 :=
  double_step witness25911161 witness25938461 (by decide) (by decide) (by decide)

private theorem cover12 : DoubleCoverage 9431 25911153 :=
  join_double cover11 step12

private theorem step13 : DoubleCoverage 25911153 51769623 :=
  double_step witness51769631 witness51789371 (by decide) (by decide) (by decide)

private theorem cover13 : DoubleCoverage 9431 51769623 :=
  join_double cover12 step13

private theorem step14 : DoubleCoverage 51769623 103507503 :=
  double_step witness103507511 witness103513211 (by decide) (by decide) (by decide)

private theorem cover14 : DoubleCoverage 9431 103507503 :=
  join_double cover13 step14

private theorem step15 : DoubleCoverage 103507503 206962743 :=
  double_step witness206962751 witness206988401 (by decide) (by decide) (by decide)

private theorem cover15 : DoubleCoverage 9431 206962743 :=
  join_double cover14 step15

private theorem step16 : DoubleCoverage 206962743 413842983 :=
  double_step witness413842991 witness413880611 (by decide) (by decide) (by decide)

private theorem cover16 : DoubleCoverage 9431 413842983 :=
  join_double cover15 step16

private theorem step17 : DoubleCoverage 413842983 827660283 :=
  double_step witness827660291 witness827672561 (by decide) (by decide) (by decide)

private theorem cover17 : DoubleCoverage 9431 827660283 :=
  join_double cover16 step17

private theorem step18 : DoubleCoverage 827660283 1655290353 :=
  double_step witness1655290361 witness1655297711 (by decide) (by decide) (by decide)

private theorem cover18 : DoubleCoverage 9431 1655290353 :=
  join_double cover17 step18

private theorem step19 : DoubleCoverage 1655290353 3310363023 :=
  double_step witness3310363031 witness3310568711 (by decide) (by decide) (by decide)

private theorem cover19 : DoubleCoverage 9431 3310363023 :=
  join_double cover18 step19

private theorem step20 : DoubleCoverage 3310363023 6620599113 :=
  double_step witness6620599121 witness6620620841 (by decide) (by decide) (by decide)

private theorem cover20 : DoubleCoverage 9431 6620599113 :=
  join_double cover19 step20

private theorem step21 : DoubleCoverage 6620599113 13240837053 :=
  double_step witness13240837061 witness13241079581 (by decide) (by decide) (by decide)

private theorem cover21 : DoubleCoverage 9431 13240837053 :=
  join_double cover20 step21

theorem double_through_ten_billion : DoubleCoverage 9431 10000000000 := by
  intro p lo hi
  exact cover21 p lo (hi.trans_le (by decide))

end QuadExtension
