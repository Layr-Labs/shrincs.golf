import ShrincsGolfCandidate.Caps2833.Occupancy.Filter

set_option Elab.async false
namespace F5Caps2833.Occupancy.Grid.Lite
private def geometric (x:Nat):Nat→Nat
| 0=>0
| n+1=>1+x*geometric x n
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def readPrefix (p i:Nat) := (p >>> (17*i))%131072

def pairAt (p mask depth:Nat) : List Nat→Nat→Nat→Nat→Nat→Nat→Nat×Nat
 | [],_,_,_,adr,other=>(readPrefix p adr,other)
 | D::rest,w,k,stride,adr,other=>
   let coordinate:=w%32
   let useMask:=mask.testBit k
   let addr':=if useMask then adr-(D-1-coordinate)*stride else adr
   let other':=if !useMask && decide (k<depth) then other+(2^(depth-k-1))*readPrefix p adr else other
   pairAt p mask depth rest (w/32) (k+1) (stride*D) addr' other'

def mixedChunk (r:Bool) (j:Nat) (axis:List Nat) (depth mask stride side p start count:Nat) : Nat :=
 let src:=cells r j
 let B:=2^stride
 (List.range count).foldl (fun total o=>
   let i:=start+o
   let w:=cell src.2 i / 65536
   let pair:=pairAt p mask depth axis w 0 1 (axis.prod-1) 0
   let G:=geometric (pair.1*B) side * geometric (pair.2*(B^side)) side
   total+expected r j i*G) 0
end F5Caps2833.Occupancy.Grid.Lite
