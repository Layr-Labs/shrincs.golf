import ShrincsGolfCandidate.Sparse2928.Proof.SparseModel

namespace Sparse2928.Circuit
open ShrincsGolf ShrincsGolfCandidate.V3 Requests

abbrev Label := BitVec 129

def frame (n : Nat) (w : BitVec 64) (payload : Nat) : Query :=
  ⟨n, ((BitVec.ofNat (512*n+448) payload) ++ w).cast (by omega)⟩

theorem word_frame (n : Nat) (w : BitVec 64) (payload : Nat) : word0Of (frame n w payload) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [word0Of,frame,BitVec.getLsbD_extractLsb',Nat.zero_add,hj,decide_true,Bool.true_and,
    BitVec.getLsbD_cast,BitVec.getLsbD_append,if_true]

def request (h : GuidedHash) (n : Nat) (selector : Fin 2) (metadata payload : Nat) : BitVec 256 :=
  let w := BitVec.ofNat 64 (selector.val + 256*(metadata%2^56))
  h ⟨frame n w payload,by
    simp only [other,tag,word_frame,w,BitVec.toNat_ofNat]
    have := selector.isLt
    omega⟩

def lo (a : Label) := a.toNat % 2^128
def hi (a : Label) := a.toNat / 2^128

def vector (base : Nat) (f : Label → Nat) : List Label → Nat
  | [] => 0
  | a::as => f a + base * vector base f as

def node (h : GuidedHash) (kind layer address index depth step : Nat) (children : List Label) : Label :=
  let mask := vector 2 hi children
  let header := kind + 16*layer + 256*index + 2^20*depth + 2^25*step + 2^32*mask
  let body := address + 2^64*vector (2^128) lo children
  let raw := request h ((16+16*children.length+63)/64-1) 0 header body
  if kind=1 ∨ kind=2 ∨ kind=6 ∨ (kind=5 ∧ layer=0 ∧ depth=0)
  then (raw.extractLsb' 0 128).setWidth 129 else raw.extractLsb' 0 129

def seed (h : GuidedHash) (key : BitVec 128) (forest : Bool) (s address a b : Nat) : Label :=
  let kind := if forest then 1 else 0
  (request h 0 1 (kind+16*s+256*a+2^20*b) (address+2^64*key.toNat)).extractLsb' 0 129

def chain (h : GuidedHash) (kind s addr index depth : Nat) (start : Label) : Nat → Label
  | 0 => start
  | k+1 => node h kind s addr index depth k [chain h kind s addr index depth start k]

def treeFold (leaf : Nat → Label) (parent : Nat → Nat → Label → Label → Label) : Nat → Nat → Label
  | 0,i => leaf i
  | n+1,i => parent n i (treeFold leaf parent n (2*i)) (treeFold leaf parent n (2*i+1))

def upper (h : GuidedHash) (key : BitVec 128) (s : Fin 4) (address : Nat) : Label :=
  let tip (leaf j : Nat) := chain h 0 s.val address leaf j (seed h key false s.val address leaf j) (Digits.htW s-1)
  let leaf (i : Nat) := node h 1 s.val address i 0 0 ((List.range (Digits.htL s)).map (tip i))
  treeFold leaf (fun d i a b => node h 2 s.val address i d 0 [a,b]) (Digits.htH s) 0

def depth (s : Nat) := if s=10 then 3 else 4
def cap (s j : Nat) := if s=10 then (if j=3 then 11 else 7) else 6

def owner (h : GuidedHash) (key : BitVec 128) (s pos who : Nat) (next : Option (Nat → Label)) : Label :=
  let addr := pos + 2^48*who
  let leaf (i : Nat) :=
    let x := chain h 3 s addr i (depth s) (seed h key true s addr i 0) (cap s (depth s))
    node h 4 s addr i 0 0 (match next with | none => [x] | some f => [x,f (who%16*16+i)])
  let parent (hgt i : Nat) (a b : Label) :=
    let j := depth s-(hgt+1)
    node h 5 s addr i j 0 [chain h 3 s addr (2*i) j a (cap s j),chain h 3 s addr (2*i+1) j b (cap s j)]
  treeFold leaf parent (depth s) 0

def forestOwners (h : GuidedHash) (key : BitVec 128) (pos : Nat) : Nat → Nat → Label
  | 0,who => owner h key 10 pos who none
  | d+1,who => owner h key (9-d) pos who (some (forestOwners h key pos d))

def forest (h : GuidedHash) (key : BitVec 128) (pos : Nat) : Label :=
  treeFold (forestOwners h key pos 10) (fun d i a b => node h 6 0 pos i d 0 [a,b]) 6 0

def root (h : GuidedHash) (sk : SecretKey) (s : Fin 4) (t : Fin (layerPositions s)) : Label :=
  let key := sk.extractLsb' 128 128
  match s with
  | ⟨0,_⟩ => forest h key t.val
  | ⟨1,_⟩ => upper h key 0 t.val
  | ⟨2,_⟩ => upper h key 1 t.val
  | ⟨3,_⟩ => upper h key 2 t.val

end Sparse2928.Circuit
