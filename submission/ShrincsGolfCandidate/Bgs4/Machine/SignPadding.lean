import ShrincsGolfCandidate.Bgs4.Machine.SigMem
import ShrincsGolfCandidate.Bgs4.Machine.RvTactic

namespace ShrincsGolfCandidate.Bgs4.Machine.SignPadding

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Scheme
open Rv Images Base SigMem

def clearPad (s : MachineState) : MachineState :=
  s.setByte 3046#64 (s.getByte 3046#64 &&& 127#8)

theorem clear_low (s : MachineState) (a : Word) (h : a.toNat < 3040) :
    (clearPad s).getMem a = s.getMem a := by
  apply getMem_setByte_ne
  intro eq; change a = 3040#64 at eq; rw [eq] at h; contradiction

theorem clear_node (s : MachineState) (k : Fin TOTAL_NODES) (n : Node)
    (h : SigNodeAt s k.val n) : SigNodeAt (clearPad s) k.val n := by
  have hk : k.val < 183 := k.isLt
  refine ⟨(clear_low s _ ?_).trans h.1,(clear_low s _ ?_).trans h.2.1,?_⟩
  · simp only [BitVec.toNat_ofNat, LAYOUT_SIG, OFF_NODES]; omega
  · simp only [BitVec.toNat_ofNat, LAYOUT_SIG, OFF_NODES]; omega
  · let a := BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + k.val / 8)
    change ((clearPad s).getByte a).getLsbD _ = _
    by_cases eq : a = 3046#64
    · have ha : a.toNat = 3024 + k.val / 8 := by
        change (3024 + k.val / 8) % 2^64 = _; apply Nat.mod_eq_of_lt; omega
      rw [eq] at ha
      change 3046 = _ at ha
      have hb : k.val % 8 < 7 := by omega
      have hon : (127#8).getLsbD (k.val % 8) = true := by
        generalize he : k.val % 8 = b at *
        interval_cases b <;> decide
      have hh := h.2.2
      change (s.getByte a).getLsbD _ = _ at hh
      rw [eq] at hh ⊢
      rw [clearPad,getByte_setByte_eq,BitVec.getLsbD_and,hon,Bool.and_true,hh]
    · rw [clearPad,getByte_setByte_ne _ _ _ _ eq]; exact h.2.2

theorem pad_cleared (s : MachineState) : ((clearPad s).getByte 3046#64).getLsbD 7 = false := by
  rw [clearPad,getByte_setByte_eq,BitVec.getLsbD_and]; simp

theorem clear_ctr (s : MachineState) (j : Nat) (hj : j < 15) :
    (clearPad s).getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
      s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) := by
  rw [clearPad,getByte_setByte_ne]
  intro he; have ht := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat,LAYOUT_SIG,OFF_CTR] at ht
  omega

theorem encoded (s : MachineState) (p : ParsedSig) (hp : Encodable p)
    (hr0 : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64)
    (hr1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (p.nodes k))
    (hctrs : ∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
      (BitVec.ofNat 120 (p.ctrFts.toNat % 2^26 +
        (p.ctrsHt ⟨0,by decide⟩).toNat % 2^23 * 2^26 +
        (p.ctrsHt ⟨1,by decide⟩).toNat % 2^23 * 2^49 +
        (p.ctrsHt ⟨2,by decide⟩).toNat % 2^24 * 2^72 +
        (p.ctrsHt ⟨3,by decide⟩).toNat % 2^24 * 2^96)).extractLsb' (8*j) 8) :
    readBuffer (clearPad s) LAYOUT_SIG S_BYTES = encodeSig p := by
  apply readBuffer_eq_encodeSig_packed (clearPad s) p hp
  · rw [clearPad,getByte_setByte_eq,BitVec.getLsbD_and]; simp
  · exact (clear_low s _ (by decide)).trans hr0
  · exact (clear_low s _ (by decide)).trans hr1
  · exact fun k => clear_node s k _ (hnodes k)
  · intro j hj
    rw [clearPad,getByte_setByte_ne]
    · exact hctrs j hj
    · intro he; have ht := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat,LAYOUT_SIG,OFF_CTR] at ht
      omega

set_option maxRecDepth 16000
shrincs_block finalWrites := pathRun {noAlias:=true} signImage 0x2180 6 0x13d0 SymState.init

theorem finish (s : MachineState) (pc : s.pc = 0x13d0) (n : Nat) :
    ∃ t, Steps signImage s 5 5 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x10 = s.getReg .x10 ∧
      readBuffer t LAYOUT_SIG n = readBuffer (clearPad s) LAYOUT_SIG n := by
  have valid : ∀ o ∈ finalWrites.res.st.obl, o.holds s := by
    simp [finalWrites.res,Oblig.holds,Addr.eval,E.eval]
  have hs := (pathRun_sound _ _ _ s _ _ _ _ finalWrites valid).1
  rw [←pc,SymState.init_toState] at hs
  let t := finalWrites.res.toState s
  have ht : t.pc = 0x2180#64 := rfl
  have code : CodeAt signImage 0x2180#64 [0x73#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  refine ⟨t,?_,?_,rfl,rfl,?_⟩
  · exact hs
  · rw [CodeAt.fetch_at code 0 _ rfl t (by simpa using ht)]; rfl
  · apply readBuffer_eq_of_getByte; intro j _
    unfold MachineState.getByte
    congr 1
    let a := alignToDword (BitVec.ofNat 64 (LAYOUT_SIG+j))
    change t.getMem a = (clearPad s).getMem a
    by_cases eq : a = 3040#64
    · simp [eq,t,Result.toState,SymState.toState_getMem,finalWrites.res,memEval,Addr.eval,
        E.eval,BinOp.eval,UnOp.eval,StoreKind.merge,LoadKind.fromWord,clearPad,
        MachineState.setByte,MachineState.getByte,alignToDword,byteOffset,extractByte]
    · simp [eq,t,Result.toState,SymState.toState_getMem,finalWrites.res,memEval,Addr.eval,
        E.eval,BinOp.eval,clearPad,MachineState.setByte,alignToDword]

end ShrincsGolfCandidate.Bgs4.Machine.SignPadding
