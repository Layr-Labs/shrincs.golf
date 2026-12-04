import ShrincsGolfCandidate.V3.Compact2941.Views
import ShrincsGolfCandidate.V3.ShortVerify

namespace ShrincsGolfCandidate.V3.Compact2941.ShortModel
open ShrincsGolf Wire Spec

def zeroOffsets : Offsets := ⟨0,0,0,0,0⟩
def longBytes (w : Short) : Long := longView.symm (rebuild (compactView w) zeroOffsets)
def signature (w : Short) : Sig := decodeSig (longBytes w)
def accepts (h : Hash) (m : Message) (pk : PublicKey) (w : Short) : Bool :=
  if usable (compactView w) then v3VerifyRecF h m pk (signature w) else false

theorem baseParts (w : Short) : longView (longBytes w) = rebuild (compactView w) zeroOffsets :=
  longView.apply_symm_apply _

theorem nonce (w : Short) : (signature w).rand = Views.randomizer (compactView w).lowNodes := by
  rw [signature,← Views.rand,baseParts]
  rfl

theorem low (w : Short) (i n : Nat) (fit : i+n≤23296) :
    (longBytes w).extractLsb' i n = w.extractLsb' i n := by
  have eq := congrArg Parts.lowNodes (baseParts w)
  change (longBytes w).extractLsb' 0 23296 = w.extractLsb' 0 23296 at eq
  have q := congrArg (fun x : Prefix => x.extractLsb' i n) eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have b := congrArg (fun x : BitVec n => x.getLsbD j) q
  simpa (disch:=omega) only [BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and,Nat.zero_add,show i+j<23296 by omega] using b

theorem fieldF (w : Short) : (signature w).ctrFts = BitVec.ofNat 25 (16*(compactView w).group.toNat) := by
  rw [signature,← Views.fts,baseParts]
  rfl

theorem groupF (w : Short) : (signature w).ctrFts.toNat = 16*(compactView w).group.toNat := by
  have b := (compactView w).group.isLt
  rw [fieldF,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

def groupAt (r : Counters.Raw) (l : Fin 4) : Nat := ![r.c0,r.c1,r.c2,r.c3] l

theorem groupLayer (w : Short) (ok : usable (compactView w)) (l : Fin 4) :
    ((signature w).ht l).ctr.toNat = kHt l * groupAt (Counters.decode (compactView w).counters) l := by
  obtain ⟨a,b,c,d⟩ := ok.2
  fin_cases l
  · have eq := congrArg BitVec.toNat (Views.c0 (longBytes w)).symm
    rw [baseParts] at eq
    change ((decodeSig (longBytes w)).ht 0).ctr.toNat = 16*(Counters.decode (compactView w).counters).c0
    apply eq.trans
    change (BitVec.ofNat 23 (16*(Counters.decode (compactView w).counters).c0+0)).toNat = 16*(Counters.decode (compactView w).counters).c0
    rw [BitVec.toNat_ofNat,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  · have eq := congrArg BitVec.toNat (Views.c1 (longBytes w)).symm
    rw [baseParts] at eq
    change ((decodeSig (longBytes w)).ht 1).ctr.toNat = 16*(Counters.decode (compactView w).counters).c1
    apply eq.trans
    change (BitVec.ofNat 23 (16*(Counters.decode (compactView w).counters).c1+0)).toNat = 16*(Counters.decode (compactView w).counters).c1
    rw [BitVec.toNat_ofNat,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  · have eq := congrArg BitVec.toNat (Views.c2 (longBytes w)).symm
    rw [baseParts] at eq
    change ((decodeSig (longBytes w)).ht 2).ctr.toNat = 16*(Counters.decode (compactView w).counters).c2
    apply eq.trans
    change (BitVec.ofNat 23 (16*(Counters.decode (compactView w).counters).c2+0)).toNat = 16*(Counters.decode (compactView w).counters).c2
    rw [BitVec.toNat_ofNat,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  · have eq := congrArg BitVec.toNat (Views.c3 (longBytes w)).symm
    rw [baseParts] at eq
    change ((decodeSig (longBytes w)).ht 3).ctr.toNat = 8*(Counters.decode (compactView w).counters).c3
    apply eq.trans
    change (BitVec.ofNat 22 (8*(Counters.decode (compactView w).counters).c3+0)).toNat = 8*(Counters.decode (compactView w).counters).c3
    rw [BitVec.toNat_ofNat,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]

theorem headroom (w : Short) (ok : usable (compactView w)) : BaseOk (signature w) := by
  obtain ⟨a,b,c,d⟩ := ok.2
  constructor
  · rw [groupF];have sm := (compactView w).group.isLt;change _ +16 ≤ 2^25;omega
  · intro l
    rw [groupLayer w ok]
    fin_cases l
    · change 16*(Counters.decode (compactView w).counters).c0+16 ≤ 2^23; omega
    · change 16*(Counters.decode (compactView w).counters).c1+16 ≤ 2^23; omega
    · change 16*(Counters.decode (compactView w).counters).c2+16 ≤ 2^23; omega
    · change 8*(Counters.decode (compactView w).counters).c3+8 ≤ 2^22; omega

theorem aligned (w : Short) (ok : usable (compactView w)) :
    (signature w).ctrFts.toNat%kFts=0 ∧ ∀ l, ((signature w).ht l).ctr.toNat%kHt l=0 := by
  constructor
  · rw [groupF]; change (16*_)%16=0;omega
  · intro l;rw [groupLayer w ok,Nat.mul_mod_right]

end ShrincsGolfCandidate.V3.Compact2941.ShortModel
