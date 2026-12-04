import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForest

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 500000

@[simp] theorem eval_queryH (h : Hash) (q : Query) : evalWithAnswerFn h (V3.Spec.queryH q)=h q := rfl

def search {α : Type} (query : Nat → Query) (read : BitVec 256 → Option α) :
    Nat → Nat → M (Option (Nat × α))
  | 0,_ => pure none
  | fuel+1,start => do
    let answer ← V3.Spec.queryH (query start)
    match read answer with
    | some value => pure (some (start,value))
    | none => search query read fuel (start+1)

theorem found {α : Type} (h : Hash) (q : Nat→Query) (read : BitVec 256→Option α)
    (fuel start c : Nat) (v : α) (e : evalWithAnswerFn h (search q read fuel start)=some (c,v)) :
    start≤c ∧ c<start+fuel ∧ read (h (q c))=some v := by
  induction fuel generalizing start with
  | zero => simp [search] at e
  | succ n ih =>
    simp only [search,evalWithAnswerFn_bind,eval_queryH] at e
    cases choose : read (h (q start)) with
    | none =>
      rw [choose] at e
      obtain ⟨a,b,d⟩:=ih (start+1) e
      exact ⟨by omega,by omega,d⟩
    | some w =>
      rw [choose] at e
      change some (start,w)=some (c,v) at e
      injection e with e
      cases e
      exact ⟨by omega,by omega,choose⟩

def readDigits (l : Fin 4) (a : BitVec 256) : Option (Fin (htL l) → Nat) :=
  let lo := a.extractLsb' 0 64
  let hi := a.extractLsb' 64 64
  if wotsAccept l lo hi then some (extractDigit l lo hi) else none

structure Acc where
  current : Label
  nodes : List Label
  counters : Fin 4 → Nat

def upperSign (sk : SecretKey) (pos : Position) (l : Fin 4) (acc : Acc) : M (Option Acc) := do
  let ix := pos.val/2^(_root_.Sparse2928.layerShift l)
  let leaf := ix%2^htH l
  let tree := BitVec.ofNat 64 (ix/2^htH l)
  let some (c,digits) ← search (fun c=>_root_.Sparse2928.wordQ l leaf c tree (flatten acc.current))
      (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0 | return none
  let (root,proof) ← htTree sk l leaf tree digits
  return some ⟨root,acc.nodes++proof,Function.update acc.counters l c⟩

def step (sk : SecretKey) (pos : Position) (acc : Option Acc) (l : Fin 4) : M (Option Acc) :=
  match acc with
  | none => pure none
  | some a => upperSign sk pos l a

def outputNode (nodes : List Label) (i : Fin 180) : Label :=
  let n := nodes.getD i.val zero
  if (Wire.lane i).isNone then Frames.asWide (node129To128 n) else n

def decoded (r : BitVec 128) (f : Nat) (acc : Acc) : Wire.Decoded :=
  ⟨r,outputNode acc.nodes,fun i e=>by simp only [outputNode,e,Option.isNone_none,if_true]; rfl,
   BitVec.ofNat 25 f,BitVec.ofNat 23 (acc.counters 0),BitVec.ofNat 23 (acc.counters 1),
   BitVec.ofNat 23 (acc.counters 2),BitVec.ofNat 22 (acc.counters 3)⟩

noncomputable def signDecoded (sk : SecretKey) (m : Message) : M (Option Wire.Decoded) := do
  let seed ← V3.Spec.queryH (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m)
  let r := _root_.Sparse2928.nonceOf seed
  let some (counter,t) ← search (fun i=>_root_.Sparse2928.digestQ i r m) SampleTape.decode
      (_root_.Sparse2928.trialCount none) 0 | return none
  let (bottom,proof) ← forestSign sk t
  let layers ← (List.finRange 4).foldlM (step sk t.1) (some ⟨bottom,proof,fun _=>0⟩)
  return layers.map (decoded r counter)

noncomputable def sign (sk : SecretKey) (m : Message) : M (Option Wire.Signature) :=
  (fun x=>x.map Wire.encodeNodes) <$> signDecoded sk m

theorem decoded_output (h : Hash) (sk : SecretKey) (m : Message) :
    (evalWithAnswerFn h (sign sk m)).bind Wire.decodeNodes = evalWithAnswerFn h (signDecoded sk m) := by
  simp only [sign,evalWithAnswerFn_map]
  cases e : evalWithAnswerFn h (signDecoded sk m) <;> simp [Wire.decode_encode_nodes]

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.decoded_output
