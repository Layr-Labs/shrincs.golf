import ShrincsGolfCandidate.V3.Requests
import ShrincsGolfCandidate.V3.Spec
namespace ShrincsGolfCandidate.Sparse2928.Frames
open ShrincsGolf ShrincsGolfCandidate.V3.Requests
set_option maxHeartbeats 600000

/-- The low forty header bits are common to the physical seed and circuit frames. -/
def base (tag kind layer index digit step : Nat) : BitVec 40 :=
  BitVec.ofNat 40 (tag+256*kind+4096*layer+65536*index+2^28*digit+2^33*step)
def header (lo : BitVec 40) (mask : BitVec 64) : BitVec 64 := mask.extractLsb' 0 24 ++ lo

def seedRequest (seed : Node) (kind layer index digit : Nat) (address : BitVec 64) : Query :=
  qBlock1 (header (base 1 kind layer index digit 0) 0) address seed.1 seed.2 0 0 0 0

def stepRequest (kind layer index digit step : Nat) (addr : BitVec 64) (input : Node129) : Query :=
  qBlock1 (header (base 0 kind layer index digit step) (topBit64 input.2.2))
    addr input.1 input.2.1 0 0 0 0

def pairRequest (kind layer index level : Nat) (addr : BitVec 64) (a b : Node129) : Query :=
  qBlock1 (header (base 0 kind layer index level 0)
    (topBit64 a.2.2 ||| (topBit64 b.2.2 <<< 1))) addr a.1 a.2.1 b.1 b.2.1 0 0

/-- The machine puts all high bits in the header and zeroes every unused word. -/
def leafWords {l : Nat} (layer index : Nat) (address : BitVec 64) (ends : Fin l → Node129)
    (i : Fin 48) : BitVec 64 :=
  if _h0 : i.val=0 then header (base 0 1 layer index 0 0) (wotsTopMask ends)
  else if _h1 : i.val=1 then address
  else if h : i.val<2+2*l then
    let j : Fin l := ⟨(i.val-2)/2,by omega⟩
    if (i.val-2)%2=0 then (ends j).1 else (ends j).2.1
  else 0

def leafRequest {l : Nat} (layer index : Nat) (address : BitVec 64) (ends : Fin l → Node129) : Query :=
  ⟨5,packWords 48 (leafWords layer index address ends)⟩

theorem leafRequest_blocks {l : Nat} (layer index : Nat) (address : BitVec 64) (ends : Fin l → Node129) :
    (leafRequest layer index address ends).blocks=6 := rfl

theorem leafRequest_injective {l : Nat} (hl : l≤22) (layer index : Nat) (address : BitVec 64) :
    Function.Injective (leafRequest (l:=l) layer index address) := by
  intro a b eq
  have word (i : Fin 48) : leafWords layer index address a i=leafWords layer index address b i := by
    have e := congrArg (fun q : Query => q.2.extractLsb' (64*i.val) 64) eq
    change unpackWord (packWords 48 _) i=unpackWord (packWords 48 _) i at e
    simpa only [unpackWord_packWords] using e
  funext j
  have lo:=word ⟨2+2*j.val,by omega⟩
  have hi:=word ⟨3+2*j.val,by omega⟩
  have ja : (⟨(2+2*j.val-2)/2,by omega⟩ : Fin l)=j := Fin.ext (by dsimp;omega)
  have jb : (⟨(3+2*j.val-2)/2,by omega⟩ : Fin l)=j := Fin.ext (by dsimp;omega)
  simp (disch:=omega) only [leafWords,dif_neg,dif_pos,if_neg,if_pos,ja,jb] at lo hi
  have e := word 0
  change header (base 0 1 layer index 0 0) (wotsTopMask a)=header (base 0 1 layer index 0 0) (wotsTopMask b) at e
  have bits := congrArg (fun x : BitVec 64 => x.extractLsb' 40 24) e
  simp only [header,BitVec.extractLsb'_append_eq_left] at bits
  have bit := congrArg (fun x : BitVec 24 => x.getLsbD j.val) bits
  have small : j.val<24 := by omega
  simp only [BitVec.getLsbD_extractLsb',small,decide_true,Bool.true_and,Nat.zero_add,wotsTopMask_getLsbD hl] at bit
  have top : (a j).2.2=(b j).2.2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact (show k=0 by omega) ▸ bit
  exact Prod.ext lo (Prod.ext hi top)

def walk (h : Hash) (kind layer index digit : Nat) (address : BitVec 64)
    (start : Nat) (x : Node129) : Nat → Node129
  | 0 => x
  | n+1 => walk h kind layer index digit address (start+1)
      (loNode129 (h (stepRequest kind layer index digit start address x))) n

theorem walk_add (h : Hash) (kind layer index digit : Nat) (address : BitVec 64)
    (x : Node129) (start n m : Nat) :
    walk h kind layer index digit address (start+n) (walk h kind layer index digit address start x n) m =
      walk h kind layer index digit address start x (n+m) := by
  induction n generalizing x start with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk,Nat.succ_add]
    rw [show start+(n+1)=start+1+n by omega]
    apply ih

def asWide (x : Node) : Node129 := (x.1,x.2,0)
def seed (sk : SecretKey) : Node := (sk.extractLsb' 128 64,sk.extractLsb' 192 64)
def topEnds (h : Hash) (sk : SecretKey) (leaf : Nat) (chain : Fin 20) : Node129 :=
  walk h 0 3 leaf chain.val 0 0 (loNode129 (h (seedRequest (seed sk) 0 3 leaf chain.val 0))) 70
def topLeaf (h : Hash) (sk : SecretKey) (leaf : Nat) : Node :=
  loNode (h (leafRequest 3 leaf 0 (topEnds h sk leaf)))
def topNode (h : Hash) (sk : SecretKey) : Nat → Nat → Node
  | 0, i => topLeaf h sk i
  | level+1,i => loNode (h (pairRequest 2 3 i level 0 (asWide (topNode h sk level (2*i)))
      (asWide (topNode h sk level (2*i+1)))))
def keygenF (h : Hash) (sk : SecretKey) : PublicKey := V3.Spec.packNode16 (topNode h sk 8 0)

theorem keygen_hash_calls : 256*(20*(1+70)+1)+255=364031 := by decide
theorem keygen_compressions : 256*(20*(1+70)+6)+255=365311 := by decide
end ShrincsGolfCandidate.Sparse2928.Frames
#print axioms ShrincsGolfCandidate.Sparse2928.Frames.leafRequest_injective
