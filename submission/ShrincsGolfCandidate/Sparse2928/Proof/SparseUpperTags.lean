import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicVerify
import ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindGame

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

structure Fields where
  tag : Nat
  kind : Nat
  layer : Nat
  index : Nat
  digit : Nat
  step : Nat
  deriving DecidableEq, Repr

def parseHeader (w : BitVec 40) : Fields :=
  let n := w.toNat
  ⟨n%256,n/256%16,n/4096%16,n/65536%4096,n/2^28%32,n/2^33%128⟩

theorem parse_base (tag kind layer index digit step : Nat)
    (t : tag<256) (k : kind<16) (l : layer<16) (i : index<4096)
    (d : digit<32) (s : step<128) :
    parseHeader (Frames.base tag kind layer index digit step) = ⟨tag,kind,layer,index,digit,step⟩ := by
  simp only [parseHeader,Frames.base,BitVec.toNat_ofNat]
  congr 1 <;> norm_num1 at * <;> omega

def extractHeader (q : Query) : Fields := parseHeader ((word0Of q).extractLsb' 0 40)
def extractAddress (q : Query) : BitVec 64 := q.2.extractLsb' 64 64

theorem header_fields (lo : BitVec 40) (hi : BitVec 64) :
    (Frames.header lo hi).extractLsb' 0 40 = lo := by
  exact BitVec.extractLsb'_append_eq_right

theorem address_block (a b c d e f g h : BitVec 64) :
    extractAddress (qBlock1 a b c d e f g h)=b := by
  have p := unpackWord_packWords ![a,b,c,d,e,f,g,h] (1 : Fin 8)
  simpa [extractAddress,qBlock1,unpackWord] using p

theorem fields_step (kind layer index digit step : Nat) (addr : BitVec 64) (x : Node129)
    (k : kind<16) (l : layer<16) (i : index<4096) (d : digit<32) (s : step<128) :
    extractHeader (Frames.stepRequest kind layer index digit step addr x) =
      ⟨0,kind,layer,index,digit,step⟩ := by
  rw [extractHeader,Frames.stepRequest,word0Of_qBlock1,header_fields]
  exact parse_base _ _ _ _ _ _ (by decide) k l i d s

theorem fields_seed (key : Node) (kind layer index digit : Nat) (addr : BitVec 64)
    (k : kind<16) (l : layer<16) (i : index<4096) (d : digit<32) :
    extractHeader (Frames.seedRequest key kind layer index digit addr) =
      ⟨1,kind,layer,index,digit,0⟩ := by
  rw [extractHeader,Frames.seedRequest,word0Of_qBlock1,header_fields]
  exact parse_base _ _ _ _ _ _ (by decide) k l i d (by decide)

theorem fields_pair (kind layer index digit : Nat) (addr : BitVec 64) (a b : Node129)
    (k : kind<16) (l : layer<16) (i : index<4096) (d : digit<32) :
    extractHeader (Frames.pairRequest kind layer index digit addr a b) =
      ⟨0,kind,layer,index,digit,0⟩ := by
  rw [extractHeader,Frames.pairRequest,word0Of_qBlock1,header_fields]
  exact parse_base _ _ _ _ _ _ (by decide) k l i d (by decide)

theorem leaf_words {n : Nat} (layer index : Nat) (addr : BitVec 64) (tips : Fin n → Node129) :
    word0Of (Frames.leafRequest layer index addr tips) =
      Frames.header (Frames.base 0 1 layer index 0 0) (wotsTopMask tips) ∧
    extractAddress (Frames.leafRequest layer index addr tips)=addr := by
  constructor
  · have p := unpackWord_packWords (Frames.leafWords layer index addr tips) (0 : Fin 48)
    simpa [word0Of,Frames.leafRequest,unpackWord,Frames.leafWords] using p
  · have p := unpackWord_packWords (Frames.leafWords layer index addr tips) (1 : Fin 48)
    simpa [extractAddress,Frames.leafRequest,unpackWord,Frames.leafWords] using p

theorem fields_leaf {n : Nat} (layer index : Nat) (addr : BitVec 64) (tips : Fin n → Node129)
    (l : layer<16) (i : index<4096) :
    extractHeader (Frames.leafRequest layer index addr tips) = ⟨0,1,layer,index,0,0⟩ := by
  rw [extractHeader,(leaf_words ..).1,header_fields]
  exact parse_base _ _ _ _ _ _ (by decide) (by decide) l i (by decide) (by decide)

def fieldWide (f : Fields) : Bool :=
  f.kind == 0 || f.kind == 3 || f.kind == 4 ||
    (f.kind == 5 && !(f.layer == 0 && f.digit == 0))

def wide (q : Query) : Bool := fieldWide (extractHeader q)

instance outputWidth : V3.SparseBlindGame.OutputWidth := ⟨wide⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.fields_leaf
