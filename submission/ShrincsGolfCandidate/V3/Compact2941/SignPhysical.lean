import ShrincsGolfCandidate.V3.Compact2941.SignClose
import ShrincsGolfCandidate.V3.Compact2941.SignTailBits
import ShrincsGolfCandidate.V3.Compact2941.SignMemory
import ShrincsGolfCandidate.V3.Compact2941.SignFields
namespace ShrincsGolfCandidate.V3.Compact2941.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv ShrincsGolfCandidate.V3.SignCommon
set_option maxRecDepth 12000
set_option maxHeartbeats 950000
set_option exponentiation.threshold 30000

private theorem extractNat {w : Nat} (v : Word) : v.extractLsb' 0 w = BitVec.ofNat w v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_zero]

theorem emitTail (s : MachineState) (p : Wire.Parts) (fields : Fields s p)
    (ok : Counters.packable p.grouped) : readBuffer (accept.res.toState s) 3040 29=tail (Wire.packed p) := by
  rw [read29,word0,word1,word2,word3,fields.w0,fields.w1,fields.w2,fields.w3,fields.fts,fields.f]
  let a := s.getMem 0x23e0 >>> (4 : Nat)
  let b := s.getMem 0x23e8 >>> (4 : Nat)
  let c := s.getMem 0x23f0 >>> (4 : Nat)
  let d := s.getMem 0x23f8 >>> (3 : Nat)
  change (w3 d (rankValue s)).extractLsb' 0 40 ++ (w2 p.bgs p.f a b c d ++ (w1 (p.w13.extractLsb' 22 22) p.bgs ++
    w0 (p.w02.extractLsb' 0 21) (p.w02.extractLsb' 21 20) (p.w13.extractLsb' 0 22) (p.w13.extractLsb' 22 22)))=_
  rw [merge_words,fields.rank ok]
  change _=tail (Wire.packed p)
  have h02 : p.w02.extractLsb' 21 20 ++ p.w02.extractLsb' 0 21=p.w02 := BitVec.extractLsb'_append_extractLsb'
  have h13 : p.w13.extractLsb' 22 22 ++ p.w13.extractLsb' 0 22=p.w13 := BitVec.extractLsb'_append_extractLsb'
  have mx : (BitVec.ofNat 64 (Counters.word p.grouped)).extractLsb' 0 39=BitVec.ofNat 39 (Counters.word p.grouped) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat]
    omega
  rw [h02,h13,mx]
  have group : p.f.extractLsb' 4 21 = BitVec.ofNat 21 (p.f.toNat/16) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  simp only [group,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.reducePow,tail,Wire.packed,Counters.encode,Wire.Parts.grouped,
    a,b,c,d,extractNat,fields.c0,fields.c1,fields.c2,fields.c3]

theorem saveParts (s : MachineState) (p : Wire.Parts) (pc : s.pc=0x21f0)
    (fields : Fields s p) (prefixMem : readBuffer s 128 2912=p.lowNodes) :
    ∃ k cy t, k≤1000 ∧ cy≤2000 ∧ Steps SignImage.image s k cy t ∧
    SignClose.outputAt (fun u => readBuffer u 128 2941) 0x2394 t
      (if Counters.packable p.grouped then some (Wire.compactView.symm (Wire.packed p)) else none) := by
  by_cases ok : Counters.packable p.grouped
  · have no : decide (¬Counters.packable p.grouped) = false := decide_eq_false (fun h => h ok)
    have path := success s pc (fields.guard.trans no)
    rw [if_pos ok]
    refine ⟨_,_,_,by decide,by decide,path,rfl,?_⟩
    change readBuffer (accept.res.toState s) 128 (2912+29) = Wire.compactView.symm (Wire.packed p)
    rw [wireAppend,readBuffer_append (accept.res.toState s) 128 2912 29]
    change readBuffer _ 3040 29 ++ readBuffer _ 128 2912=_
    rw [emitTail s p fields ok,prefix_eq,prefixMem]
    rfl
  · have yes : decide (¬Counters.packable p.grouped) = true := decide_eq_true ok
    have path := failure s pc (fields.guard.trans yes)
    rw [if_neg ok]
    exact ⟨_,_,_,by decide,by decide,path,rfl⟩

theorem saveWire (s : MachineState) (w : Wire.Long) (pc : s.pc=0x21f0)
    (fields : Fields s (Wire.longView w)) (prefixMem : readBuffer s 128 2912=(Wire.longView w).lowNodes) :
    ∃ k cy t, k≤1000 ∧ cy≤2000 ∧ Steps SignImage.image s k cy t ∧
    SignClose.outputAt (fun u => readBuffer u 128 2941) 0x2394 t (Wire.pack w) :=
  by
    simpa only [Wire.pack,Wire.fits_iff_grouped] using saveParts s (Wire.longView w) pc fields prefixMem

theorem savedFields (s : MachineState) (sig : Spec.Sig) (pc : s.pc=0x21f0)
    (fields : Fields s (Wire.longView (Spec.encodeSig sig)))
    (nodes : ∀ i : Fin 182, MemNode s (128+16*i.val) (Spec.sigNode sig i)) :
    ∃ k cy t, k≤1000 ∧ cy≤2000 ∧ Steps SignImage.image s k cy t ∧
    SignClose.outputAt (fun u => readBuffer u 128 2941) 0x2394 t (Wire.pack (Spec.encodeSig sig)) :=
  saveWire s (Spec.encodeSig sig) pc fields (raw_prefix s sig nodes)
end ShrincsGolfCandidate.V3.Compact2941.SignMachine
