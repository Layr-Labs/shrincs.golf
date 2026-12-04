import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperTrace

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

structure Opening (l : Fin 4) where
  values : Fin (htL l) → Node129
  path : Fin (htH l) → Node129

def fromWire (p : Wire.Decoded) (l : Fin 4) : Opening l :=
  ⟨fun j=>p.nodes ⟨htStart l+j.val,by have:=htEnd l;omega⟩,
   fun j=>p.nodes ⟨htStart l+htL l+j.val,by have:=htEnd l;omega⟩⟩

private theorem lanes : ∀ (l : Fin 4) (j : Fin (htH l)),
    Wire.lane ⟨htStart l+htL l+j.val,by have:=htEnd l;omega⟩=none := by decide

theorem wire_narrow (p : Wire.Decoded) (l : Fin 4) (j : Fin (htH l)) :
    ((fromWire p l).path j).2.2=0 := p.canonical _ (lanes l j)

def ends (h : Hash) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) :
    Fin (htL l)→Node129 := fun j =>
  Frames.walk h 0 l i j t (htW l-1-d j) (a.values j) (d j)

def leafValue (h : Hash) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) :=
  Frames.asWide (loNode (h (Frames.leafRequest l i t (ends h l t i d a))))

def rootValue (h : Hash) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) :=
  climb h 2 l t 0 i (leafValue h l t i d a) (List.ofFn a.path)

def wordAnswer (h : Hash) (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur : Node129) :=
  h (_root_.Sparse2928.wordQ l (ix%2^htH l) (counter p l) (BitVec.ofNat 64 (ix/2^htH l)) (flatten cur))

theorem actual_upper (h : Hash) (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur : Node129) :
    run h (upper p l ix cur)=
      (readDigits l (wordAnswer h p l ix cur)).map (fun d=>rootValue h l
        (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l) d (fromWire p l)) := by
  let raw:=wordAnswer h p l ix cur
  let i:=ix%2^htH l
  let t:=BitVec.ofNat 64 (ix/2^htH l)
  let lo:=raw.extractLsb' 0 64
  let hi:=raw.extractLsb' 64 64
  let d:=extractDigit l lo hi
  let a:=fromWire p l
  change run h (upper p l ix cur)=(readDigits l raw).map (fun ds=>rootValue h l t i ds a)
  simp only [run,upper,evalWithAnswerFn_bind,eval_queryH]
  change evalWithAnswerFn h (if !(wotsAccept l lo hi) then _ else _) =
    (if wotsAccept l lo hi then some d else none).map _
  cases ok : wotsAccept l lo hi with
  | false => simp [evalWithAnswerFn_pure]
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false,if_true,Option.map_some,evalWithAnswerFn_bind,
      PublicKeygen.eval_gather,evalWithAnswerFn_pure,eval_queryH,eval_walk]
    apply congrArg some
    let x:=leafValue h l t i d a
    let sibling : Nat→Node129 := fun k=>if hk:k<htH l then a.path ⟨k,hk⟩ else zero
    have hd (k : Nat) (hk : k<(List.ofFn a.path).length) :
        sibling k = (List.ofFn a.path).getD k zero := by
      have bound : k<htH l := by simpa using hk
      simp [sibling,List.getD_eq_getElem?_getD,List.getElem?_ofFn,bound]
    have re:=auth_climb h 2 l t 0 i x (List.ofFn a.path) sibling hd
    rw [List.length_ofFn] at re
    change run h ((List.finRange (htH l)).foldlM _ x) = climb h 2 l t 0 i x (List.ofFn a.path)
    rw [←re]
    apply congrArg (run h)
    unfold authPath
    apply congrArg (fun f=> (List.finRange (htH l)).foldlM f x)
    funext y j
    simp only [sibling,j.isLt,dif_pos,Nat.zero_add]
    rfl

def pairedPath (l : Fin 4) (a b : Opening l) := List.ofFn (fun j=>(a.path j,b.path j))
def stepBound (l : Fin 4) : htW l≤128 ∧ htH l≤32 ∧ 2^htH l≤4096 := by revert l;decide
def lane (l : Fin 4) (j : Fin (htL l)) : Fin 32 := ⟨j.val,lt_of_lt_of_le j.isLt (range_width l).2.2.2⟩

/-- Each alternative names oracle inputs on the two concrete verification paths. -/
def BadComparison (h : Hash) (l : Fin 4) (t : Word) (i : Fin 4096) (d : Fin (htL l)→Nat)
    (a b : Opening l) : Prop :=
  (∃ pair∈pathTrace h l t i 0 (leafValue h l t i d a) (leafValue h l t i d b) (pairedPath l a b),
    Collision loNode h pair) ∨
  Collision loNode h (Frames.leafRequest l i t (ends h l t i d a),Frames.leafRequest l i t (ends h l t i d b)) ∨
  ∃ (j : Fin (htL l)) (pair : Query×Query),
    pair∈chainTrace h l t i (lane l j) (htW l-1-d j) (a.values j) (b.values j) (d j) ∧ Collision loNode129 h pair

theorem root_extract (h : Hash) (l : Fin 4) (t : Word) (i : Fin 4096) (d : Fin (htL l)→Nat)
    (a b : Opening l) (digits : ∀ j,d j≤htW l-1) (narrow : ∀ j,(a.path j).2.2=0 ∧ (b.path j).2.2=0)
    (same : rootValue h l t i d a=rootValue h l t i d b) : a=b ∨ BadComparison h l t i d a b := by
  let pairs:=pairedPath l a b
  have len:pairs.length=htH l := List.length_ofFn
  have sides (p) (mem:p∈pairs) : p.1.2.2=0 ∧ p.2.2.2=0 := by
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem;exact narrow j
  have eq : climb h 2 l t 0 i (leafValue h l t i d a) (pairs.map Prod.fst)=
      climb h 2 l t 0 i (leafValue h l t i d b) (pairs.map Prod.snd) := by
    simpa only [pairs,pairedPath,List.map_ofFn,Function.comp_def,rootValue] using same
  obtain path|bad:=path_extract h l t pairs i 0 _ _ i.isLt (by rw [len];have:=(stepBound l).2.1;omega) rfl rfl sides eq
  · have pathEq : a.path=b.path := by
      funext j
      exact path.2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    by_cases e : Frames.leafRequest l i t (ends h l t i d a)=Frames.leafRequest l i t (ends h l t i d b)
    · have sameEnds := Frames.leafRequest_injective (htL_le_22 l) l i t e
      by_cases v : a.values=b.values
      · left;cases a;cases b;simp_all
      · right;right;right
        obtain ⟨j,ne⟩ := Function.ne_iff.mp v
        have bd:htW l-1-d j+d j≤128 := by have:=digits j;have:=(stepBound l).1;omega
        obtain direct|⟨p,m,c⟩:=chain_extract h l t i (lane l j) (d j) (htW l-1-d j) (a.values j) (b.values j) bd (congrFun sameEnds j)
        · exact False.elim (ne direct)
        · exact ⟨j,p,m,c⟩
    · exact Or.inr (Or.inr (Or.inl ⟨e,congrArg node129To128 path.1⟩))
  · exact Or.inr (Or.inl bad)

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.actual_upper
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.root_extract
