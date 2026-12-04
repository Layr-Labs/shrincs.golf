import ShrincsGolfCandidate.V3.Compact2941.Wire
import ShrincsGolfCandidate.V3.Requests

namespace ShrincsGolfCandidate.V3.Selective2940
open ShrincsGolf Requests

abbrev Public := Bytes 2939
abbrev Expanded := Bytes 2941
abbrev Salt := BitVec 112

def saltOf (reply:BitVec 256) : Salt := reply.extractLsb' 0 112
def nodeOfSalt (r:Salt) : Node := (r.extractLsb' 0 64,(r.extractLsb' 64 48).zeroExtend 64)

def splitAt (a b : Nat) (s : BitVec (a+b)) : BitVec a × BitVec b :=
  ((s.extractLsb' b a),(s.extractLsb' 0 b))

theorem split_join {a b : Nat} (x : BitVec a) (y : BitVec b) : splitAt a b (x++y) = (x,y) :=
  Prod.ext BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right

theorem join_split {a b : Nat} (s : BitVec (a+b)) : (splitAt a b s).1 ++ (splitAt a b s).2 = s :=
  BitVec.extractLsb'_append_extractLsb'

/-- Fields above the salt keep their byte addresses. The old last 16 bits occupy
    the two unused salt bytes on the public wire. -/
def put (middle:BitVec 23384) (top:BitVec 16) (r:Salt):Public := middle ++ (top ++ r)
def widen (s:Public):Expanded :=
  let p:=splitAt 23384 128 s
  let q:=splitAt 16 112 p.2
  q.1 ++ (p.1 ++ ((0#16) ++ q.2))
def compact (s:Expanded):Public :=
  let p:=splitAt 16 23512 s
  let q:=splitAt 23384 128 p.2
  put q.1 p.1 (splitAt 16 112 q.2).2
def normalized (s:Expanded):Prop :=
  (splitAt 16 112 (splitAt 23384 128 (splitAt 16 23512 s).2).2).1=0

theorem widen_put (middle:BitVec 23384) (top:BitVec 16) (r:Salt):
    widen (put middle top r)=top ++ (middle ++ ((0#16) ++ r)) := by
  unfold widen put
  simp only [@split_join 23384 128 middle (top ++ r),@split_join 16 112 top r]

theorem compact_parts (middle:BitVec 23384) (top pad:BitVec 16) (r:Salt):
    compact (top ++ (middle ++ (pad ++ r)))=put middle top r := by
  unfold compact
  simp only [@split_join 16 23512 top (middle ++ (pad ++ r)),
    @split_join 23384 128 middle (pad ++ r),@split_join 16 112 pad r]

theorem compact_widen (s:Public):compact (widen s)=s := by
  let p:=splitAt 23384 128 s
  let q:=splitAt 16 112 p.2
  have eq:put p.1 q.1 q.2=s:=by
    change p.1 ++ (q.1 ++ q.2)=s
    rw [show q.1 ++ q.2=p.2 from join_split _]
    exact join_split _
  rw [←eq,widen_put,compact_parts]

theorem widen_compact {s:Expanded} (h:normalized s):widen (compact s)=s := by
  let p:=splitAt 16 23512 s
  let q:=splitAt 23384 128 p.2
  let v:=splitAt 16 112 q.2
  change v.1=0 at h
  have eq:p.1 ++ (q.1 ++ (v.1 ++ v.2))=s:=by
    rw [show v.1 ++ v.2=q.2 from join_split _,
      show q.1 ++ q.2=p.2 from join_split _]
    exact join_split _
  conv_lhs => rw [←eq,compact_parts,widen_put]
  rw [h] at eq
  exact eq

def reduceWire (w : Compact2941.Wire.Long) : Option Public :=
  (Compact2941.Wire.pack w).map compact
end ShrincsGolfCandidate.V3.Selective2940
#print axioms ShrincsGolfCandidate.V3.Selective2940.widen_compact
