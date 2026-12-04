import ShrincsGolfCandidate.V3.Compact2942.SignTailBits
import ShrincsGolfCandidate.V3.Compact2942.SignMemory
import ShrincsGolfCandidate.V3.Compact2942.SignFields
namespace ShrincsGolfCandidate.V3.Compact2942.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv ShrincsGolfCandidate.V3.SignCommon
set_option maxRecDepth 12000
set_option maxHeartbeats 950000
set_option exponentiation.threshold 30000

private theorem extractNat2 (v : Word) : v.extractLsb' 2 11 = BitVec.ofNat 11 (v.toNat / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem extractNat3 (v : Word) : v.extractLsb' 3 11 = BitVec.ofNat 11 (v.toNat / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem emitTail (s : MachineState) (p : Wire.Parts) (fields : Fields s p)
    (ok : Counters.packable p.raw) : readBuffer (accept.res.toState s) 3040 30 = tail (Wire.packed p) := by
  rw [read30, word0, word1, word2, word3, fields.w0, fields.w1, fields.w2, fields.w3, fields.fts, fields.f]
  let a := s.getMem 0x23e0
  let b := s.getMem 0x23e8
  let c := s.getMem 0x23f0
  let d := s.getMem 0x23f8
  change (w3 c d (rankValue s)).extractLsb' 0 48 ++ (w2 p.bgs p.f a b c ++ (w1 (p.w13.extractLsb' 22 22) p.bgs ++
    w0 (p.w02.extractLsb' 0 21) (p.w02.extractLsb' 21 20) (p.w13.extractLsb' 0 22) (p.w13.extractLsb' 22 22))) = _
  rw [merge_words, fields.rank ok]
  change _ = tail (Wire.packed p)
  have h02 : p.w02.extractLsb' 21 20 ++ p.w02.extractLsb' 0 21 = p.w02 := BitVec.extractLsb'_append_extractLsb'
  have h13 : p.w13.extractLsb' 22 22 ++ p.w13.extractLsb' 0 22 = p.w13 := BitVec.extractLsb'_append_extractLsb'
  have mx : (BitVec.ofNat 64 (Counters.word p.raw)).extractLsb' 0 34 = BitVec.ofNat 34 (Counters.word p.raw) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    omega
  rw [h02, h13, mx]
  simp only [tail, Wire.packed, Counters.encode, Wire.Parts.raw,
    a, b, c, d, extractNat2, extractNat3, fields.c0, fields.c1, fields.c2, fields.c3]
  rfl

theorem saveParts (s : MachineState) (p : Wire.Parts) (pc : s.pc = 0x2254)
    (fields : Fields s p) (prefixMem : readBuffer s 128 2912 = p.lowNodes) :
    ∃ k cy t, k ≤ 1000 ∧ cy ≤ 2000 ∧ Steps SignImage.image s k cy t ∧
    match (if Counters.packable p.raw then some (Wire.compactView.symm (Wire.packed p)) else none) with
    | some b => t.pc = 0x22f4 ∧ readBuffer t 128 2942 = b
    | none => t.pc = 0x2300 := by
  by_cases ok : Counters.packable p.raw
  · have no : decide (¬ Counters.packable p.raw) = false := decide_eq_false (fun h => h ok)
    have path := success s pc (fields.guard.trans no)
    rw [if_pos ok]
    refine ⟨_, _, _, by decide, by decide, path, rfl, ?_⟩
    rw [wireAppend, readBuffer_append (accept.res.toState s) 128 2912 30]
    change readBuffer _ 3040 30 ++ readBuffer _ 128 2912 = _
    rw [emitTail s p fields ok, prefix_eq, prefixMem]
    rfl
  · have yes : decide (¬ Counters.packable p.raw) = true := decide_eq_true ok
    have path := failure s pc (fields.guard.trans yes)
    rw [if_neg ok]
    exact ⟨_, _, _, by decide, by decide, path, rfl⟩

theorem saveWire (s : MachineState) (w : Wire.Long) (pc : s.pc = 0x2254)
    (fields : Fields s (Wire.longView w)) (prefixMem : readBuffer s 128 2912 = (Wire.longView w).lowNodes) :
    ∃ k cy t, k ≤ 1000 ∧ cy ≤ 2000 ∧ Steps SignImage.image s k cy t ∧
    match Wire.pack w with
    | some b => t.pc = 0x22f4 ∧ readBuffer t 128 2942 = b
    | none => t.pc = 0x2300 :=
  saveParts s (Wire.longView w) pc fields prefixMem

theorem savedFields (s : MachineState) (sig : Spec.Sig) (pc : s.pc = 0x2254)
    (fields : Fields s (Wire.longView (Spec.encodeSig sig)))
    (nodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (Spec.sigNode sig i)) :
    ∃ k cy t, k ≤ 1000 ∧ cy ≤ 2000 ∧ Steps SignImage.image s k cy t ∧
    match Wire.pack (Spec.encodeSig sig) with
    | some b => t.pc = 0x22f4 ∧ readBuffer t 128 2942 = b
    | none => t.pc = 0x2300 :=
  saveWire s (Spec.encodeSig sig) pc fields (raw_prefix s sig nodes)
end ShrincsGolfCandidate.V3.Compact2942.SignMachine
