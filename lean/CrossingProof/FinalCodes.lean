import CrossingProof.FinalSoup
import CrossingProof.PageSize

/- Chapter 8. §8.7. Binary encodings for the second description separate the copied key from the short tables. All coordinate families are tagged. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns

abbrev tileCode := B.fmt.label.prod (tiny S.Cell)
abbrev colorCode := B.fmt.label.prod (tiny S.Dye)
abbrev rowCode := B.pageCode.sum S.tileCode
abbrev placeCode (B : Book s) := B.fmt.label.prod (tiny (Pos s))
abbrev stampCode (B : Book s) := B.fmt.label.prod (fin (listCap s+1))
abbrev msgCode (B : Book s) := (B.fmt.label.prod (tiny B.Pin)).prod bool
abbrev sockCode := S.colorCode.prod S.colorCode
abbrev insideCode := B.fmt.label.sum ((bool.prod (placeCode B)).sum
  ((bool.prod (stampCode B)).sum ((bool.prod (msgCode B)).sum S.sockCode)))
abbrev oldCode (B : Book s) := (tiny Unit).sum ((tiny Unit).sum ((tiny Unit).sum
  ((tiny Unit).sum B.fmt.coord)))
abbrev coordCode := S.insideCode.sum ((oldCode B).sum (tiny S.u.D))

end SumProductProof.Second.Stage

end

