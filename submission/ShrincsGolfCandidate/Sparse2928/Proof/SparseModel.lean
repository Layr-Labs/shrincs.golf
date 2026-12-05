import ShrincsGolfCandidate.Sparse2928.Proof.SparseDigits
import ShrincsGolfCandidate.V3.Requests
import ShrincsGolfCandidate.V3.Spec
import Mathlib.Data.Fintype.Fin

namespace ShrincsGolfCandidate.V3.Requests
/-- The public per-message salt keeps the first 112 bits of the independent PRF response. -/
def saltNode (ans : BitVec 256) : Node :=
  ((loNode ans).1, ((loNode ans).2 <<< (16 : Nat)) >>> (16 : Nat))
end ShrincsGolfCandidate.V3.Requests

namespace Sparse2928
open ShrincsGolf ShrincsGolfCandidate.V3 Requests
set_option maxRecDepth 4096

def population := 2^36 * 64 * (16 * 1190)^10 * 8 * 442
def copies := 9562215499481
def acceptCountF := population * copies

def hmsgAccept (a : BitVec 256) : Bool := decide (a.toNat / population < copies)

theorem digest_card : (Finset.univ.filter (fun a => hmsgAccept a = true)).card = acceptCountF := by
  classical
  have cut (x : BitVec 256) : hmsgAccept x = true ↔ x.toNat < acceptCountF := by
    rw [hmsgAccept, decide_eq_true_eq, Nat.div_lt_iff_lt_mul (by decide : 0 < population)]
    exact (Nat.mul_comm copies population) ▸ Iff.rfl
  let e : {x : BitVec 256 // hmsgAccept x = true} ≃ Fin acceptCountF :=
    { toFun x := ⟨x.val.toNat,(cut _).mp x.property⟩
      invFun x := ⟨BitVec.ofNat 256 x.val,(cut _).mpr (by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (x.isLt.trans_le (by decide : acceptCountF ≤ 2^256))]
        exact x.isLt)⟩
      left_inv x := Subtype.ext (by simp)
      right_inv x := Fin.ext (by
        dsimp only
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (x.isLt.trans_le (by decide : acceptCountF ≤ 2^256))]) }
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_fin]

def trialCount : Option (Fin 4) → Nat
  | none => 2^25
  | some l => 2 ^ Sparse2928.Digits.htCtrBits l

def accepts : Option (Fin 4) → BitVec 256 → Bool
  | none => hmsgAccept
  | some l => fun a => Sparse2928.Digits.wotsAccept l (a.extractLsb' 0 64) (a.extractLsb' 64 64)

def acceptCount : Option (Fin 4) → Nat
  | none => acceptCountF
  | some l => Sparse2928.Digits.layerCount l * 2 ^ 128

theorem card_accepts (k : Option (Fin 4)) :
    (Finset.univ.filter (fun a => accepts k a = true)).card = acceptCount k := by
  cases k with
  | none => exact digest_card
  | some l => exact Sparse2928.Digits.card_wotsAccept_bv256 l

def tag (q : Query) : Nat := (word0Of q).toNat % 256
def other (q : Query) : Prop := tag q ≠ 3 ∧ tag q ≠ 4
def hmsgDomain (q : Query) : Prop := tag q = 3
def wotsDomain (l : Fin 4) (q : Query) : Prop := tag q = 4 ∧ ((word0Of q).toNat / 256) % 16 = l.val

def grindDomain : Option (Fin 4) → Query → Prop
  | none => hmsgDomain
  | some l => wotsDomain l

theorem grind_other {k : Option (Fin 4)} {q : Query} (g : grindDomain k q) : ¬other q := by
  cases k with
  | none => exact fun h => h.1 g
  | some l => exact fun h => h.2 g.1

theorem wots_not_hmsg {l : Fin 4} {q : Query} (h : wotsDomain l q) : ¬hmsgDomain q := by
  unfold hmsgDomain
  rw [h.1]
  decide

theorem wots_disjoint {l m : Fin 4} {q : Query} (ne : l ≠ m)
    (h : wotsDomain l q) : ¬wotsDomain m q := fun hm => ne (Fin.ext (h.2.symm.trans hm.2))

abbrev GuidedHash := {q : Query // other q} → BitVec 256
def residual (h : Hash) : GuidedHash := fun q => h q.val

def mword (m : BitVec 256) (i : Nat) := m.extractLsb' (64*i) 64
def saltQ (prf : BitVec 128) (m : Message) : Query :=
  qBlock1 2 (prf.extractLsb' 0 64) (prf.extractLsb' 64 64)
    (mword m 0) (mword m 1) (mword m 2) (mword m 3) 0

/-- The nonce of a signature: the first 112 bits of the private salt reply. The two bytes above
    them are zero in the internal 16-byte field and are not transmitted. -/
def nonceOf (seed : BitVec 256) : BitVec 128 := Spec.packNode16 (saltNode seed)

def digestQ (i : Nat) (r : BitVec 128) (m : Message) : Query :=
  qBlock1 (BitVec.ofNat 64 (3+2^32*(i%2^25))) (r.extractLsb' 0 64) (r.extractLsb' 64 64)
    (mword m 0) (mword m 1) (mword m 2) (mword m 3) 0

def wHeader (l lf c : Nat) (top : BitVec 1) : BitVec 64 :=
  BitVec.ofNat 64 (4 + 256*(l%16) + 2^12*(lf%4096)+2^24*(c%2^24)+2^48*top.toNat)

def wordQ (l : Fin 4) (lf c : Nat) (ta : BitVec 64) (cur : BitVec 129) : Query :=
  qBlock1 (wHeader l.val lf c (cur.extractLsb' 128 1)) ta (cur.extractLsb' 0 64) (cur.extractLsb' 64 64) 0 0 0 0

def layerShift (l : Fin 4) : Nat := ![0,9,18,28] l
def positionBits (l : Fin 4) : Nat := ![36,27,18,8] l
def layerPositions (l : Fin 4) := 2^positionBits l
abbrev Position := Fin (2^36)

def layerIndex (l : Fin 4) (p : Position) : Fin (layerPositions l) :=
  ⟨p.val/2^layerShift l,by
    apply Nat.div_lt_of_lt_mul
    change p.val < 2^layerShift l * 2^positionBits l
    rw [←pow_add, show layerShift l+positionBits l=36 by fin_cases l <;> decide]
    exact p.isLt⟩

theorem wHeader_toNat (l lf c : Nat) (top : BitVec 1) :
    (wHeader l lf c top).toNat = 4+256*(l%16)+2^12*(lf%4096)+2^24*(c%2^24)+2^48*top.toNat := by
  rw [wHeader, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := top.isLt
  omega

theorem digest_hdr (i : Nat) (r : BitVec 128) (m : Message) :
    (word0Of (digestQ i r m)).toNat = 3 + 2^32*(i%2^25) := by
  rw [digestQ,word0Of_qBlock1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  omega

theorem salt_other (key : BitVec 128) (m : Message) : other (saltQ key m) := by
  simp only [other,tag,saltQ,word0Of_qBlock1]
  decide

theorem digest_domain (i : Nat) (r : BitVec 128) (m : Message) : hmsgDomain (digestQ i r m) := by
  unfold hmsgDomain tag
  rw [digest_hdr]
  omega

theorem word_domain (l : Fin 4) (lf c : Nat) (ta : BitVec 64) (r : BitVec 129) :
    wotsDomain l (wordQ l lf c ta r) := by
  simp only [wotsDomain,tag,wordQ,word0Of_qBlock1,wHeader_toNat]
  have := l.isLt
  omega

theorem digest_inj (r : BitVec 128) (m : Message) :
    Function.Injective (fun i : Fin (trialCount none) => digestQ i.val r m) := by
  intro i j h
  have e := congrArg (fun q => (word0Of q).toNat) h
  simp only [digest_hdr,Nat.mod_eq_of_lt (show i.val<2^25 from i.isLt),Nat.mod_eq_of_lt (show j.val<2^25 from j.isLt)] at e
  exact Fin.ext (by omega)

theorem word_inj (l : Fin 4) (lf : Nat) (ta : BitVec 64) (r : BitVec 129) :
    Function.Injective (fun i : Fin (trialCount (some l)) => wordQ l lf i.val ta r) := by
  intro i j h
  have bound : trialCount (some l) ≤ 2^24 := by fin_cases l <;> decide
  have e := congrArg (fun q => (word0Of q).toNat) h
  simp only [wordQ,word0Of_qBlock1,wHeader_toNat,Nat.mod_eq_of_lt (i.isLt.trans_le bound),
    Nat.mod_eq_of_lt (j.isLt.trans_le bound)] at e
  exact Fin.ext (by omega)

end Sparse2928
