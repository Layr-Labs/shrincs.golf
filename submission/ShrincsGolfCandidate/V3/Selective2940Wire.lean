import ShrincsGolfCandidate.V3.CounterWire
import ShrincsGolfCandidate.V3.Requests

namespace ShrincsGolfCandidate.V3.Selective2940
open ShrincsGolf Requests

abbrev Public := Bytes 2940
abbrev Expanded := Bytes 2942
abbrev Salt := BitVec 112

def saltOf (reply:BitVec 256) : Salt := reply.extractLsb' 0 112
def nodeOfSalt (r:Salt) : Node := (r.extractLsb' 0 64,(r.extractLsb' 64 48).zeroExtend 64)

def rank (fts a b c d:Nat) := a+25*(b+27*(c+26*(d+17*fts)))
def rankSize := 94*25*27*26*17

theorem rank_fits : rankSize<2^25 := by decide
theorem verifier_fits : 2411*5024≤2940*4121 := by decide

/-- Fields above the salt keep their byte addresses. The old last 16 bits occupy
    the two unused salt bytes on the public wire. -/
def put (middle:BitVec 23392) (top:BitVec 16) (r:Salt):Public := middle ++ (top ++ r)
def widen (s:Public):Expanded :=
  let p:=CounterWire.splitAt 23392 128 s
  let q:=CounterWire.splitAt 16 112 p.2
  q.1 ++ (p.1 ++ ((0#16) ++ q.2))
def compact (s:Expanded):Public :=
  let p:=CounterWire.splitAt 16 23520 s
  let q:=CounterWire.splitAt 23392 128 p.2
  put q.1 p.1 (CounterWire.splitAt 16 112 q.2).2
def normalized (s:Expanded):Prop :=
  (CounterWire.splitAt 16 112 (CounterWire.splitAt 23392 128 (CounterWire.splitAt 16 23520 s).2).2).1=0

theorem widen_put (middle:BitVec 23392) (top:BitVec 16) (r:Salt):
    widen (put middle top r)=top ++ (middle ++ ((0#16) ++ r)) := by
  unfold widen put
  simp only [@CounterWire.split_join 23392 128 middle (top ++ r),@CounterWire.split_join 16 112 top r]

theorem compact_parts (middle:BitVec 23392) (top pad:BitVec 16) (r:Salt):
    compact (top ++ (middle ++ (pad ++ r)))=put middle top r := by
  unfold compact
  simp only [@CounterWire.split_join 16 23520 top (middle ++ (pad ++ r)),
    @CounterWire.split_join 23392 128 middle (pad ++ r),@CounterWire.split_join 16 112 pad r]

theorem compact_widen (s:Public):compact (widen s)=s := by
  let p:=CounterWire.splitAt 23392 128 s
  let q:=CounterWire.splitAt 16 112 p.2
  have eq:put p.1 q.1 q.2=s:=by
    change p.1 ++ (q.1 ++ q.2)=s
    rw [show q.1 ++ q.2=p.2 from CounterWire.join_split _]
    exact CounterWire.join_split _
  rw [←eq,widen_put,compact_parts]

theorem widen_compact {s:Expanded} (h:normalized s):widen (compact s)=s := by
  let p:=CounterWire.splitAt 16 23520 s
  let q:=CounterWire.splitAt 23392 128 p.2
  let v:=CounterWire.splitAt 16 112 q.2
  change v.1=0 at h
  have eq:p.1 ++ (q.1 ++ (v.1 ++ v.2))=s:=by
    rw [show v.1 ++ v.2=q.2 from CounterWire.join_split _,
      show q.1 ++ q.2=p.2 from CounterWire.join_split _]
    exact CounterWire.join_split _
  conv_lhs => rw [←eq,compact_parts,widen_put]
  rw [h] at eq
  exact eq

end ShrincsGolfCandidate.V3.Selective2940
#print axioms ShrincsGolfCandidate.V3.Selective2940.widen_compact
