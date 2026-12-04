import ShrincsGolfCandidate.Bgs4.Machine.WidthTailDirty
import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteFlags
import ShrincsGolfCandidate.Bgs4.WidthFit
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTailWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme WidthBits WidthTail
open private parts from ShrincsGolfCandidate.Bgs4.WidthFit
local instance : NeZero D_LAYERS := ⟨by decide⟩
set_option exponentiation.threshold 30000
set_option maxHeartbeats 800000
abbrev high (raw : WidthWire.Long) := (WidthWire.long raw).2.1
abbrev trail (raw : WidthWire.Long) := (WidthWire.long raw).2.2

theorem rawVec (p : ParsedSig) (hp : Encodable p) :
    WidthCounter.raw (trail (encodeSig p)) =
      (p.ctrFts.toNat,(p.ctrsHt 0).toNat,(p.ctrsHt 1).toNat,(p.ctrsHt 2).toNat,(p.ctrsHt 3).toNat) := by
  simpa only [decodeSig_encodeSig p hp,Option.get_some] using parts (encodeSig p)

theorem flags {fs s} (present : WidthRoute.SignFlags fs s) (i : Nat) (lt : i<fs.length) :
    s.getByte (limb (0x2001d+i))≠0 ↔ fs[i]=true := by
  change s.getByte (WidthSignEmit.addr i)≠0 ↔ _
  rw [present i lt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
  cases fs[i] <;> decide

theorem bitmap {s : MachineState} {raw : WidthWire.Long} (rb : readBuffer s LAYOUT_SIG S_BYTES=raw)
    (i : Nat) (lt : i<184) :
    (s.getByte (limb (3040+i/8))).toNat / 2^(i%8)%2 = (high raw).toNat/2^i%2 := by
  have eq := (congrArg (fun x : WidthWire.Long => x.getLsbD (23680+i)) rb).symm
  change raw.getLsbD (23680+i)=(readBuffer s LAYOUT_SIG S_BYTES).getLsbD (23680+i) at eq
  rw [readBuffer_getLsbD _ _ _ _ (by change 23680+i<23984;omega)] at eq
  have bit : (high raw).getLsbD i=raw.getLsbD (23680+i) := by
    change ((raw.extractLsb' 23680 304).extractLsb' 0 184).getLsbD i=_
    simp (disch:=omega) only [BitVec.getLsbD_extractLsb',lt,show i<304 by omega,decide_true,Bool.true_and,Nat.zero_add]
  have bit' := bit.trans eq
  rw [show LAYOUT_SIG+(23680+i)/8=3040+i/8 by unfold LAYOUT_SIG;omega,
      show (23680+i)%8=i%8 by omega] at bit'
  simp only [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,decide_eq_decide] at bit'
  change (_ / _ % 2 = 1 ↔ _ / _ % 2 = 1) at bit'
  unfold limb;omega

theorem readCompact (s t : MachineState) (raw : WidthWire.Long) (fs : List Bool)
    (rb : readBuffer s LAYOUT_SIG S_BYTES=raw) (mem : ∀ a : Word,a.toNat<3040 → t.getByte a=s.getByte a)
    (emitted : ∀ j<29,t.getByte (limb (3040+j))=
      (WidthCounter.packTail (trail raw) ++ BitVec.ofNat 119 (gather fs (high raw).toNat)).extractLsb' (8*j) 8) :
    readBuffer t LAYOUT_SIG 2989=WidthWire.compress fs raw := by
  let tail := WidthCounter.packTail (trail raw) ++ BitVec.ofNat 119 (gather fs (high raw).toNat)
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  change (readBuffer t LAYOUT_SIG 2989).getLsbD i=(tail ++ (raw.extractLsb' 0 23680)).getLsbD i
  rw [BitVec.getLsbD_append,readBuffer_getLsbD t LAYOUT_SIG 2989 i hi]
  by_cases lo : i<23680
  · rw [if_pos lo,mem _ (by change (BitVec.ofNat 64 (80+i/8)).toNat<3040;rw [BitVec.toNat_ofNat];omega),
      BitVec.getLsbD_extractLsb']
    simp only [lo,decide_true,true_and,Bool.true_and,Nat.zero_add]
    rw [←rb,readBuffer_getLsbD s LAYOUT_SIG S_BYTES i (by change i<23984;omega)]
  · have max : i<23912 := hi
    rw [if_neg lo]
    let j := i/8-2960
    have ji : j<29 := by dsimp [j];omega
    rw [show LAYOUT_SIG+i/8=3040+j by dsimp [j];unfold LAYOUT_SIG;omega]
    change (t.getByte (limb (3040+j))).getLsbD (i%8)=_
    rw [emitted j ji,BitVec.getLsbD_extractLsb']
    simp only [show i%8<8 by omega,decide_true,Bool.true_and]
    have idx : 8*j+i%8=i-23680 := by dsimp [j];omega
    rw [idx]

#print axioms readCompact
end ShrincsGolfCandidate.Bgs4.Machine.WidthTailWire
