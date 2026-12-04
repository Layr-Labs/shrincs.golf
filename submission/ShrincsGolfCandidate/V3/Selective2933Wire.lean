import ShrincsGolfCandidate.V3.Requests

namespace ShrincsGolfCandidate.V3.Selective2933
open ShrincsGolf Requests

abbrev Public := Bytes 2933
abbrev Expanded := Bytes 2935
abbrev Salt := BitVec 112

/-- Two contiguous, little-endian fields. -/
def splitAt (hi lo : Nat) (x : BitVec (hi + lo)) : BitVec hi × BitVec lo :=
  (x.extractLsb' lo hi, x.extractLsb' 0 lo)

@[simp] theorem split_join {hi lo : Nat} (a : BitVec hi) (b : BitVec lo) :
    splitAt hi lo (a ++ b) = (a, b) :=
  Prod.ext BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right

@[simp] theorem join_split {hi lo : Nat} (x : BitVec (hi + lo)) :
    (splitAt hi lo x).1 ++ (splitAt hi lo x).2 = x :=
  BitVec.extractLsb'_append_extractLsb'

def saltOf (reply:BitVec 256) : Salt := reply.extractLsb' 0 112
def nodeOfSalt (r:Salt) : Node := (r.extractLsb' 0 64,(r.extractLsb' 64 48).zeroExtend 64)

/-- Fields above the salt keep their byte addresses. The old last 16 bits occupy
    the two unused salt bytes on the public wire. -/
def put (middle:BitVec 23336) (top:BitVec 16) (r:Salt):Public := middle ++ (top ++ r)
def widen (s:Public):Expanded :=
  let p:=splitAt 23336 128 s
  let q:=splitAt 16 112 p.2
  q.1 ++ (p.1 ++ ((0#16) ++ q.2))
def compact (s:Expanded):Public :=
  let p:=splitAt 16 23464 s
  let q:=splitAt 23336 128 p.2
  put q.1 p.1 (splitAt 16 112 q.2).2
def normalized (s:Expanded):Prop :=
  (splitAt 16 112 (splitAt 23336 128 (splitAt 16 23464 s).2).2).1=0

theorem widen_put (middle:BitVec 23336) (top:BitVec 16) (r:Salt):
    widen (put middle top r)=top ++ (middle ++ ((0#16) ++ r)) := by
  unfold widen put
  simp only [@split_join 23336 128 middle (top ++ r),@split_join 16 112 top r]

theorem compact_parts (middle:BitVec 23336) (top pad:BitVec 16) (r:Salt):
    compact (top ++ (middle ++ (pad ++ r)))=put middle top r := by
  unfold compact
  simp only [@split_join 16 23464 top (middle ++ (pad ++ r)),
    @split_join 23336 128 middle (pad ++ r),@split_join 16 112 pad r]

theorem compact_widen (s:Public):compact (widen s)=s := by
  let p:=splitAt 23336 128 s
  let q:=splitAt 16 112 p.2
  have eq:put p.1 q.1 q.2=s:=by
    change p.1 ++ (q.1 ++ q.2)=s
    rw [show q.1 ++ q.2=p.2 from join_split _]
    exact join_split _
  rw [←eq,widen_put,compact_parts]

theorem widen_compact {s:Expanded} (h:normalized s):widen (compact s)=s := by
  let p:=splitAt 16 23464 s
  let q:=splitAt 23336 128 p.2
  let v:=splitAt 16 112 q.2
  change v.1=0 at h
  have eq:p.1 ++ (q.1 ++ (v.1 ++ v.2))=s:=by
    rw [show v.1 ++ v.2=q.2 from join_split _,
      show q.1 ++ q.2=p.2 from join_split _]
    exact join_split _
  conv_lhs => rw [←eq,compact_parts,widen_put]
  rw [h] at eq
  exact eq

end ShrincsGolfCandidate.V3.Selective2933
#print axioms ShrincsGolfCandidate.V3.Selective2933.widen_compact
