import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C Single-Chain Shard (`HtLeafChain.lean`)

Proves `htlOneChain_spec`, the unified single-chain helper shared by `c0` (`off = 67`)
and `c1` (`off = 118`) inside `CODE_ht_leaf`, for both `digs = none` and `digs = some v`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Chain Basic Blocks & Symbolic Witnesses -/

def htlSaveA  : List (BitVec 32) := (CODE_ht_leaf.drop 60).take 5
def htlSaveB  : List (BitVec 32) := (CODE_ht_leaf.drop 65).take 7
def htlSaveC  : List (BitVec 32) := (CODE_ht_leaf.drop 73).take 7
def htlSaveD  : List (BitVec 32) := (CODE_ht_leaf.drop 80).take 3
def htlNoSave : List (BitVec 32) := (CODE_ht_leaf.drop 84).take 4
def htlTail   : List (BitVec 32) := (CODE_ht_leaf.drop 86).take 2
def htlStore  : List (BitVec 32) := (CODE_ht_leaf.drop 89).take 8

shrincs_block htlSaveASym  := symRun {} htlSaveA  0x1000#64 10
shrincs_block htlSaveBSym  := symRun {} htlSaveB  0x1000#64 12
shrincs_block htlSaveCSym  := symRun {} htlSaveC  0x1000#64 12
shrincs_block htlSaveDSym  := symRun {} htlSaveD  0x1000#64 10
shrincs_block htlNoSaveSym := symRun {} htlNoSave 0x1000#64 8
shrincs_block htlTailSym   := symRun {} htlTail   0x1000#64 4
shrincs_block htlStoreSym  := symRun {} htlStore  0x1000#64 12

private theorem htlIndepSaveA  : allPcIndep htlSaveA  = true := rfl
private theorem htlIndepSaveB  : allPcIndep htlSaveB  = true := rfl
private theorem htlIndepSaveC  : allPcIndep htlSaveC  = true := rfl
private theorem htlIndepSaveD  : allPcIndep htlSaveD  = true := rfl
private theorem htlIndepNoSave : allPcIndep htlNoSave = true := rfl
private theorem htlIndepTail   : allPcIndep htlTail   = true := rfl
private theorem htlIndepStore  : allPcIndep htlStore  = true := rfl

def htlChainClob : List Reg := .x24 :: callerClob

private theorem htlPresSaveA  : regFilePreserved callerClob   htlSaveASym.res.st.regs  = true := rfl
private theorem htlPresSaveB  : regFilePreserved callerClob   htlSaveBSym.res.st.regs  = true := rfl
private theorem htlPresSaveC  : regFilePreserved callerClob   htlSaveCSym.res.st.regs  = true := rfl
private theorem htlPresSaveD  : regFilePreserved callerClob   htlSaveDSym.res.st.regs  = true := rfl
private theorem htlPresNoSave : regFilePreserved callerClob   htlNoSaveSym.res.st.regs = true := rfl
private theorem htlPresTail   : regFilePreserved callerClob   htlTailSym.res.st.regs   = true := rfl
private theorem htlPresTail2  : regFilePreserved [.x14, .x17] htlTailSym.res.st.regs   = true := rfl
private theorem htlPresStore  : regFilePreserved htlChainClob htlStoreSym.res.st.regs  = true := rfl

private theorem htlMemSaveD  : htlSaveDSym.res.st.mem  = [] := rfl
private theorem htlMemNoSave : htlNoSaveSym.res.st.mem = [] := rfl
private theorem htlMemTail   : htlTailSym.res.st.mem   = [] := rfl

/-! ### Shared Ranges, Invariants & Fast Arithmetic Helpers -/

def htlRange (sp : Word) (saveSig : Bool) : List (Nat × Nat) :=
  if saveSig then
    [(0x1000, 0x1060), (0x1600, 0x1780), (0x5c800, 0x5cac0), (sp.toNat - 128, sp.toNat)]
  else
    [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - 128, sp.toNat)]

def htlChainRange (sp : Word) (saveSig : Bool) (ch : Nat) : List (Nat × Nat) :=
  if saveSig then
    [(0x1000, 0x1060), (0x1610 + 16 * ch, 0x1620 + 16 * ch),
     (0x5c800 + 32 * ch, 0x5c820 + 32 * ch), (sp.toNat - 24, sp.toNat)]
  else
    [(0x1000, 0x1060), (0x1610 + 16 * ch, 0x1620 + 16 * ch)]

def htlLoopRange (sp : Word) (saveSig : Bool) : List (Nat × Nat) :=
  if saveSig then
    [(0x1000, 0x1060), (0x1610, 0x1780), (0x5c800, 0x5cac0), (sp.toNat - 24, sp.toNat)]
  else
    [(0x1000, 0x1060), (0x1610, 0x1780)]

def WbufEndsInv (s : MachineState) (ends : List Node) : Prop :=
  (∀ j < ends.length,
    s.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (ends.getD j 0) ∧
    s.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (ends.getD j 0)) ∧
  (∀ a, 0x1610 + 16 * ends.length ≤ a → a < 0x1780 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64)

def SgChainsInMem (s : MachineState) (mids : List Node) : Prop :=
  ∀ j < mids.length, NodeAt s (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j)) (mids.getD j 0)

theorem memEval_cons_ne {s : MachineState} {k : Addr} {v : E} {ws : SymMem} {a : Word}
    (h : a ≠ k.eval s) : memEval s ((k, v) :: ws) a = memEval s ws a := if_neg h

theorem memEval_cons_eq {s : MachineState} {k : Addr} {v : E} {ws : SymMem} {a : Word}
    (h : a = k.eval s) : memEval s ((k, v) :: ws) a = v.eval s := if_pos h

theorem bv_ofNat_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => by
  have := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact hne this

theorem bv_add_neg_const (sp c : Word) (k : Nat) (hspHi : sp.toNat ≤ 0x1000000)
    (hk : k ≤ sp.toNat) (hc : c.toNat + k = 2 ^ 64) :
    sp + c = BitVec.ofNat 64 (sp.toNat - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - k < 2 ^ 64)]
  have h1 : sp.toNat + c.toNat = (sp.toNat - k) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_sub128_back (sp : Word) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    BitVec.ofNat 64 (sp.toNat - 128) + 128#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - 128 < 2 ^ 64)]
  have h1 : (128#64 : Word).toNat = 128 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]; omega

theorem bv_shl_add (x k c : Nat) (hk : k < 64) (hlt : 2 ^ k * x + c < 2 ^ 64) :
    (BitVec.ofNat 64 x <<< ((BitVec.ofNat 64 k).toNat % 64)) + BitVec.ofNat 64 c =
      BitVec.ofNat 64 (c + 2 ^ k * x) := by
  have hk0 : (BitVec.ofNat 64 k).toNat % 64 = k := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
  rw [hk0]
  apply BitVec.eq_of_toNat_eq
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2 : x ≤ x * 2 ^ k := Nat.le_mul_of_pos_right x h1
  have hcomm : x * 2 ^ k = 2 ^ k * x := Nat.mul_comm x (2 ^ k)
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, hcomm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv_sub_of_le (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_reloc_step (base : Word) (a b : Nat) (_ha : 4 * (a + b) < 2 ^ 64) :
    base + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) = base + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc, bv_ofNat_add]
  exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))

theorem wbufEndsInv_append {s t : MachineState} {ends : List Node} {ep : Node}
    (hw : WbufEndsInv s ends) (_hlen : ends.length < 22)
    (hm0 : t.getMem (BitVec.ofNat 64 (0x1610 + 16 * ends.length)) = nodeLo0 ep)
    (hm8 : t.getMem (BitVec.ofNat 64 (0x1618 + 16 * ends.length)) = nodeLo1 ep)
    (hmem : ∀ a, (0x1610 ≤ a ∧ a < 0x1610 + 16 * ends.length) ∨
        (0x1620 + 16 * ends.length ≤ a ∧ a < 0x1780) →
        t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    WbufEndsInv t (ends ++ [ep]) := by
  refine ⟨fun j hj => ?_, fun a ha1 ha2 ha8 => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < ends.length
    · have hget : (ends ++ [ep]).getD j 0 = ends.getD j 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget, hmem (0x1610 + 16 * j) (Or.inl (by omega)), hmem (0x1618 + 16 * j) (Or.inl (by omega))]
      exact hw.1 j hlt
    · have hjeq : j = ends.length := by omega
      subst hjeq
      have hget : (ends ++ [ep]).getD ends.length 0 = ep := by simp [List.getD_eq_getElem?_getD]
      rw [hget]; exact ⟨hm0, hm8⟩
  · simp only [List.length_append, List.length_singleton] at ha1
    rw [hmem a (Or.inr (by omega))]; exact hw.2 a (by omega) ha2 ha8

theorem sgChains_append {s t : MachineState} {mids : List Node} {mid : Node}
    (_hsg : SgChainsInMem s mids) (_hlen : mids.length < 22)
    (hmid : NodeAt t (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * mids.length)) mid)
    (hmem : ∀ j < mids.length,
      NodeAt t (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j)) (mids.getD j 0)) :
    SgChainsInMem t (mids ++ [mid]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < mids.length
  · have hget : (mids ++ [mid]).getD j 0 = mids.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hget]; exact hmem j hlt
  · have hjeq : j = mids.length := by omega
    subst hjeq
    have hget : (mids ++ [mid]).getD mids.length 0 = mid := by simp [List.getD_eq_getElem?_getD]
    rw [hget]; exact hmid

/-! ### Unified One-Chain Specification -/

theorem htlOneChain_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (off : Nat) (w1 w3 : BitVec 32) (imm1 imm3 : BitVec 21)
    (hSA : (CODE_ht_leaf.drop off).take 5 = htlSaveA)
    (hSB : (CODE_ht_leaf.drop (off + 5)).take 7 = htlSaveB)
    (hSC : (CODE_ht_leaf.drop (off + 13)).take 7 = htlSaveC)
    (hSD : (CODE_ht_leaf.drop (off + 20)).take 3 = htlSaveD)
    (hNS : (CODE_ht_leaf.drop (off + 24)).take 4 = htlNoSave)
    (hTL : (CODE_ht_leaf.drop (off + 26)).take 2 = htlTail)
    (hST : (CODE_ht_leaf.drop (off + 29)).take 8 = htlStore)
    (hJ1 : CODE_ht_leaf[off + 12]? = some w1 ∧ decodeInstruction w1 = some (.base (.JAL .x1 imm1)) ∧
           0x12c#64 + (BitVec.ofNat 64 (4 * (off + 12)) + signExtend21 imm1) = 0x7c#64)
    (hJ3 : CODE_ht_leaf[off + 28]? = some w3 ∧ decodeInstruction w3 = some (.base (.JAL .x1 imm3)) ∧
           0x12c#64 + (BitVec.ofNat 64 (4 * (off + 28)) + signExtend21 imm3) = 0x7c#64)
    (hJJ : CODE_ht_leaf[off + 23]? = some 0x00c0006f#32)
    (hoff_bound : off + 37 ≤ CODE_ht_leaf.length)
    (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) (endsRev : List Node)
    (hly : layer < 4) (_hlf : lf < 4096) (hch : ch < htL layer) (hlen : endsRev.length = ch)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hdigs_ok : ∀ v, digs = some v → WotsDigsInMem s v (htL layer) ∧ wotsNat v ch ≤ htW layer - 1)
    (hpc : s.pc = baseHnm + 0x12c#64 + BitVec.ofNat 64 (4 * (if digs.isSome then off else off + 24)))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (htW layer - 1))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsRev))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 ch)
    (ha0 : s.getReg .x10 = nodeLo0 sd)
    (ha1 : s.getReg .x11 = nodeLo1 sd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit sd))
    (ha3 : s.getReg .x13 = packHdr0 0 KIND_F_HT layer lf ch 0 0) :
    SimRun image s (htLeafOneChainM layer tree lf ch digs sd)
      (100 + 19 * (htW layer - 1))
      (fun t res c =>
        t.pc = baseHnm + 0x12c#64 + BitVec.ofNat 64 (4 * (off + 37)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [res.1])) ∧
        t.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 res.1 ∧
        t.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 res.1 ∧
        (∀ v, digs = some v → ∃ mid, res.2 = some mid ∧
          NodeAt t (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid) ∧
        (digs = none → res.2 = none) ∧
        RegsPreserved htlChainClob s t ∧
        MemEqOutside (htlChainRange sp digs.isSome ch) s t ∧
        c.steps ≤ 100 + 19 * (htW layer - 1) ∧
        c.cycles ≤ 100 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
        c.blocks = htW layer - 1 ∧
        c.calls = htW layer - 1) := by
  set base := baseHnm + 0x12c#64 with hbase
  have hcode : CodeAt image base CODE_ht_leaf := hc.hl
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hW_lt : htW layer - 1 < 64 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hcodeLen : CODE_ht_leaf.length = 134 := rfl
  -- Shared store tail (`off+32 .. off+39`, 8 steps)
  have hStoreTail : ∀ (u : MachineState) (ep : Node),
      u.pc = base + BitVec.ofNat 64 (4 * (off + 29)) →
      u.getReg .x10 = nodeLo0 ep →
      u.getReg .x11 = nodeLo1 ep →
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit ep) →
      u.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsRev) →
      u.getReg .x27 = BitVec.ofNat 64 ch →
      ∃ v : MachineState,
        Steps image u 8 8 v ∧
        v.pc = base + BitVec.ofNat 64 (4 * (off + 37)) ∧
        v.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [ep])) ∧
        v.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 ep ∧
        v.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 ep ∧
        RegsPreserved htlChainClob u v ∧
        MemEqOutside [(0x1610 + 16 * ch, 0x1620 + 16 * ch)] u v := by
    intro u ep hupc hu10 hu11 hu12 hu24 hu27
    have hsubST : CodeAt image (base + BitVec.ofNat 64 (4 * (off + 29))) htlStore := by
      simpa [hST] using CodeAt.sub hcode (off + 29) 8 (by omega)
    have haddr0 : (BitVec.ofNat 64 ch <<< ((4#64 : Word).toNat % 64)) + 5648#64 =
        BitVec.ofNat 64 (0x1610 + 16 * ch) := by
      simpa [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
        show (5648#64 : Word) = BitVec.ofNat 64 5648 from rfl] using bv_shl_add ch 4 5648 (by decide) (by omega)
    have haddr8 : (BitVec.ofNat 64 ch <<< ((4#64 : Word).toNat % 64)) + 5656#64 =
        BitVec.ofNat 64 (0x1618 + 16 * ch) := by
      simpa [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
        show (5656#64 : Word) = BitVec.ofNat 64 5656 from rfl] using bv_shl_add ch 4 5656 (by decide) (by omega)
    have hoblST : htlStoreSym.res.obligs u := by
      dsimp only [Result.obligs, htlStoreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
      rw [hu27, haddr8, haddr0]
      exact ⟨accessValid_of_nat _ 8
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        accessValid_of_nat _ 8
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
    have hstST := symRun_reloc htlStoreSym htlIndepStore hsubST u hupc hoblST
    set v := htlStoreSym.res.st.toState u (htlStoreSym.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * (off + 29))) - 0x1000#64)) with hv
    refine ⟨v, Steps.of_eq hstST rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved htlPresStore u _, ?_⟩
    · rw [hv, SymState.toState_pc]; dsimp only [htlStoreSym.res, E.eval]
      rw [show off + 37 = (off + 29) + 8 by omega, ← bv_reloc_step base (off + 29) 8 (by omega)]
      exact bv_reloc_eq (base + BitVec.ofNat 64 (4 * (off + 29))) _ _ rfl
    · rw [hv, SymState.toState_getReg]
      dsimp only [htlStoreSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hu24, hu12, hu27, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← hlen]
      exact hiMaskOf_or_append endsRev ep (by omega)
    · rw [hv, SymState.toState_getMem]; dsimp only [htlStoreSym.res]
      rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu27, haddr8]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
        memEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu27, haddr0])]
      exact hu10
    · rw [hv, SymState.toState_getMem]; dsimp only [htlStoreSym.res]
      rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu27, haddr8])]
      exact hu11
    · apply SymState.memEqOutside u _
      intro kv hkv a ha
      have h0 := ha (0x1610 + 16 * ch, 0x1620 + 16 * ch) (by simp)
      dsimp only [htlStoreSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl
      · intro heq; have := congrArg BitVec.toNat heq
        dsimp only [Addr.eval, E.eval, BinOp.eval] at this
        rw [hu27, haddr8, bv_ofNat_toNat_of_lt (by omega)] at this; omega
      · intro heq; have := congrArg BitVec.toNat heq
        dsimp only [Addr.eval, E.eval, BinOp.eval] at this
        rw [hu27, haddr0, bv_ofNat_toNat_of_lt (by omega)] at this; omega
  cases digs with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    have hsubNS : CodeAt image (base + BitVec.ofNat 64 (4 * (off + 24))) htlNoSave := by
      simpa [hNS] using CodeAt.sub hcode (off + 24) 4 (by omega)
    have hstNS := symRun_reloc htlNoSaveSym htlIndepNoSave hsubNS s hpc
      (by dsimp only [Result.obligs, htlNoSaveSym.res, Oblig.all])
    set u1 := htlNoSaveSym.res.st.toState s (htlNoSaveSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * (off + 24))) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (off + 28)) := by
      rw [hu1, SymState.toState_pc]; dsimp only [htlNoSaveSym.res, E.eval]
      rw [show off + 28 = (off + 24) + 4 by omega, ← bv_reloc_step base (off + 24) 4 (by omega)]
      exact bv_reloc_eq (base + BitVec.ofNat 64 (4 * (off + 24))) _ _ rfl
    have hregNS : RegsPreserved callerClob s u1 := SymState.regsPreserved htlPresNoSave s _
    have hmemNS : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil htlMemNoSave s _
    have hf3 : fetch image u1 = some (.base (.JAL .x1 imm3)) := by
      rw [CodeAt.fetch_at hcode (off + 28) w3 hJ3.1 u1 hu1pc, hJ3.2.1]
    have hstC3 := Steps.of_jal_ra hf3
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 imm3) with hu2
    have hu2pc : u2.pc = baseHnm + 0x7c#64 := by
      change u1.pc + signExtend21 imm3 = baseHnm + 0x7c#64
      rw [hu1pc, hbase, BitVec.add_assoc, BitVec.add_assoc, hJ3.2.2]
    have hu2_1 : u2.getReg .x1 = base + BitVec.ofNat 64 (4 * (off + 29)) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, bv_reloc_step base (off + 28) 1 (by omega)]
    have hrc := runChain_spec hc.rc u2 hu2pc KIND_F_HT layer lf ch tree 0 (htW layer - 1) true sd
      (by omega)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha0)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha1)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha2)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha3)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact hs1)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; rfl)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact hs5)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; rfl)
    rw [chainIdeal_eq_htChainM] at hrc
    have hrun := SimRun.steps_then (hstNS.trans hstC3) hrc
    have hfin := SimRun.then_exists_steps hrun (k := 8)
      (Q := fun v ep c =>
        v.pc = base + BitVec.ofNat 64 (4 * (off + 37)) ∧
        v.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [ep])) ∧
        v.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 ep ∧
        v.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 ep ∧
        RegsPreserved htlChainClob s v ∧
        MemEqOutside (htlChainRange sp false ch) s v ∧
        c.steps ≤ 100 + 19 * (htW layer - 1) ∧
        c.cycles ≤ 100 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
        c.blocks = htW layer - 1 ∧
        c.calls = htW layer - 1)
      (fun u3 ep c1 hP1 _ => by
        obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, hregRC, hmemRC, hstRC, hcycRC, hblkRC, hcalRC⟩, _, rfl⟩ := hP1
        have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * (off + 29)) := by
          rw [hu3pc, hu2_1]; exact bv_ret_align hcode (off + 29)
        have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
          have hrRC : r ∉ runChainClob := fun hm => hr (by
            simp only [runChainClob, callerClob, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
          rw [hregRC r hrRC, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1, hregNS r hr]
        obtain ⟨v, hstST, hvpc, hv24, hwm0, hwm8, hregST, hmemST⟩ := hStoreTail u3 ep hu3pc'
          hu3_10 hu3_11 hu3_12 (by rw [hreg_s_u3 .x24 (by decide), hs8]) (by rw [hreg_s_u3 .x27 (by decide), hs11])
        refine ⟨v, 8, 8, le_rfl, hstST, hvpc, hv24, hwm0, hwm8, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          have hrc' : r ∉ callerClob := fun h => hr (by simp [htlChainClob, h])
          rw [hregST r hr, hreg_s_u3 r hrc']
        · intro a ha
          have h0 := ha (0x1000, 0x1060) (by simp [htlChainRange])
          have h1 := ha (0x1610 + 16 * ch, 0x1620 + 16 * ch) (by simp [htlChainRange])
          rw [hmemST a (fun r hr => by simp at hr; subst hr; exact h1),
            hmemRC a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact h0),
            hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemNS]
        · dsimp only [ExecCost.add, htlNoSaveSym.res]; omega
        · dsimp only [ExecCost.add, htlNoSaveSym.res]; omega
        · dsimp only [ExecCost.add]; omega
        · dsimp only [ExecCost.add]; omega)
    unfold htLeafOneChainM; dsimp only
    have hbind := hfin.bind (ideal₂ := fun e => pure (e, (none : Option Node))) (m₂ := 0)
      (P₂ := fun u e _ t res c0 => t = u ∧ res = (e, none) ∧ c0 = ExecCost.zero)
      (fun t e _ _ _ => SimRun.of_steps_val (e, none) (Steps.refl t))
    refine hbind.conseq (by dsimp only [htlNoSaveSym.res]; omega) ?_
    rintro t res c ⟨u, e, c1, c2, ⟨hvpc, hv24, hwm0, hwm8, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hvpc, hv24, hwm0, hwm8, (fun _ h => by cases h), (fun _ => rfl), hreg, hmem,
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩
  | some v =>
    simp only [Option.isSome_some, ↓reduceIte] at hpc ⊢
    obtain ⟨hdigs_mem, hd_le⟩ := hdigs_ok v rfl
    set d := wotsNat v ch with hd_def
    set pre := htW layer - 1 - d with hpre_def
    have hsp104 : BitVec.ofNat 64 (sp.toNat - 128) + 104#64 = BitVec.ofNat 64 (sp.toNat - 24) := by
      rw [show (104#64 : Word) = BitVec.ofNat 64 104 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hsp112 : BitVec.ofNat 64 (sp.toNat - 128) + 112#64 = BitVec.ofNat 64 (sp.toNat - 16) := by
      rw [show (112#64 : Word) = BitVec.ofNat 64 112 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hsp120 : BitVec.ofNat 64 (sp.toNat - 128) + 120#64 = BitVec.ofNat 64 (sp.toNat - 8) := by
      rw [show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hdig_addr : (BitVec.ofNat 64 ch <<< ((3#64 : Word).toNat % 64)) + 4704#64 =
        BitVec.ofNat 64 (0x1260 + 8 * ch) := by
      simpa [show (3#64 : Word) = BitVec.ofNat 64 3 from rfl,
        show (4704#64 : Word) = BitVec.ofNat 64 4704 from rfl] using bv_shl_add ch 3 4704 (by decide) (by omega)
    have hdig_addr_eq : ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ch) = BitVec.ofNat 64 (0x1260 + 8 * ch) := by
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
    have hsg0 : (BitVec.ofNat 64 ch <<< ((5#64 : Word).toNat % 64)) + 378880#64 =
        BitVec.ofNat 64 (0x5c800 + 32 * ch) := by
      simpa [show (5#64 : Word) = BitVec.ofNat 64 5 from rfl,
        show (378880#64 : Word) = BitVec.ofNat 64 378880 from rfl] using bv_shl_add ch 5 378880 (by decide) (by omega)
    have hsg8 : (BitVec.ofNat 64 ch <<< ((5#64 : Word).toNat % 64)) + 378888#64 =
        BitVec.ofNat 64 (0x5c808 + 32 * ch) := by
      simpa [show (5#64 : Word) = BitVec.ofNat 64 5 from rfl,
        show (378888#64 : Word) = BitVec.ofNat 64 378888 from rfl] using bv_shl_add ch 5 378888 (by decide) (by omega)
    have hsg16 : (BitVec.ofNat 64 ch <<< ((5#64 : Word).toNat % 64)) + 378896#64 =
        BitVec.ofNat 64 (0x5c810 + 32 * ch) := by
      simpa [show (5#64 : Word) = BitVec.ofNat 64 5 from rfl,
        show (378896#64 : Word) = BitVec.ofNat 64 378896 from rfl] using bv_shl_add ch 5 378896 (by decide) (by omega)
    have hsg_base : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) = BitVec.ofNat 64 (0x5c800 + 32 * ch) := by
      rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
    have hsg_p8 : BitVec.ofNat 64 (0x5c800 + 32 * ch) + 8#64 = BitVec.ofNat 64 (0x5c808 + 32 * ch) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hsg_p16 : BitVec.ofNat 64 (0x5c800 + 32 * ch) + 16#64 = BitVec.ofNat 64 (0x5c810 + 32 * ch) := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    -- SaveA (`off..off+4`, 5 steps)
    have hsubSA : CodeAt image (base + BitVec.ofNat 64 (4 * off)) htlSaveA := by
      simpa [hSA] using CodeAt.sub hcode off 5 (by omega)
    have hoblSA : htlSaveASym.res.obligs s := by
      dsimp only [Result.obligs, htlSaveASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      rw [hsp, hsp104]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hstSA := symRun_reloc htlSaveASym htlIndepSaveA hsubSA s hpc hoblSA
    set u1 := htlSaveASym.res.st.toState s (htlSaveASym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * off)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (off + 5)) := by
      rw [hu1, SymState.toState_pc]; dsimp only [htlSaveASym.res, E.eval]
      rw [← bv_reloc_step base off 5 (by omega)]
      exact bv_reloc_eq (base + BitVec.ofNat 64 (4 * off)) _ _ rfl
    have hregSA : RegsPreserved callerClob s u1 := SymState.regsPreserved htlPresSaveA s _
    have hmemSA : MemEqOutside [(sp.toNat - 24, sp.toNat)] s u1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (sp.toNat - 24, sp.toNat) (by simp)
      dsimp only [htlSaveASym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      dsimp only [Addr.eval, E.eval] at this
      rw [hsp, hsp104, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (0x1260 + 8 * ch) := by
      rw [hu1, SymState.toState_getReg]; dsimp only [htlSaveASym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs11]; exact hdig_addr
    have hu1_dig : u1.getMem (BitVec.ofNat 64 (0x1260 + 8 * ch)) = BitVec.ofNat 64 d := by
      rw [hmemSA _ (fun r hr => by simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        ← hdig_addr_eq]
      exact hdigs_mem ch hch
    have hu1_sp104 : u1.getMem (BitVec.ofNat 64 (sp.toNat - 24)) = packHdr0 0 KIND_F_HT layer lf ch 0 0 := by
      rw [hu1, SymState.toState_getMem]; dsimp only [htlSaveASym.res]
      rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp, hsp104])]
      exact ha3
    -- SaveB (`off+5..off+11`, 7 steps)
    have hsubSB : CodeAt image (base + BitVec.ofNat 64 (4 * (off + 5))) htlSaveB := by
      simpa [hSB] using CodeAt.sub hcode (off + 5) 7 (by omega)
    have hoblSB : htlSaveBSym.res.obligs u1 := by
      dsimp only [Result.obligs, htlSaveBSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      rw [hregSA .x2 (by decide), hsp, hsp112, hsp120, hu1_5, BitVec.add_zero]
      exact ⟨accessValid_of_nat _ 8
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        accessValid_of_nat _ 8
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        accessValid_of_nat _ 8
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
    have hstSB := symRun_reloc htlSaveBSym htlIndepSaveB hsubSB u1 hu1pc hoblSB
    set u2 := htlSaveBSym.res.st.toState u1 (htlSaveBSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * (off + 5))) - 0x1000#64)) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (off + 12)) := by
      rw [hu2, SymState.toState_pc]; dsimp only [htlSaveBSym.res, E.eval]
      rw [show off + 12 = (off + 5) + 7 by omega, ← bv_reloc_step base (off + 5) 7 (by omega)]
      exact bv_reloc_eq (base + BitVec.ofNat 64 (4 * (off + 5))) _ _ rfl
    have hregSB : RegsPreserved callerClob u1 u2 := SymState.regsPreserved htlPresSaveB u1 _
    have hmemSB : MemEqOutside [(sp.toNat - 24, sp.toNat)] u1 u2 := by
      apply SymState.memEqOutside u1 _
      intro kv hkv a ha
      have h0 := ha (sp.toNat - 24, sp.toNat) (by simp)
      dsimp only [htlSaveBSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl
      · intro heq; have := congrArg BitVec.toNat heq
        dsimp only [Addr.eval, E.eval] at this
        rw [hregSA .x2 (by decide), hsp, hsp120, bv_ofNat_toNat_of_lt (by omega)] at this; omega
      · intro heq; have := congrArg BitVec.toNat heq
        dsimp only [Addr.eval, E.eval] at this
        rw [hregSA .x2 (by decide), hsp, hsp112, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hu2_sp104 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 24)) = packHdr0 0 KIND_F_HT layer lf ch 0 0 := by
      rw [hu2, SymState.toState_getMem]; dsimp only [htlSaveBSym.res]
      rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hregSA .x2 (by decide), hsp, hsp120]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
        memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hregSA .x2 (by decide), hsp, hsp112]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]
      exact hu1_sp104
    have hu2_sp112 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = BitVec.ofNat 64 d := by
      rw [hu2, SymState.toState_getMem]; dsimp only [htlSaveBSym.res]
      rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hregSA .x2 (by decide), hsp, hsp120]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
        memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hregSA .x2 (by decide), hsp, hsp112])]
      dsimp only [E.eval]; rw [hu1_5, hu1_dig]
    have hu2_sp120 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 8)) = BitVec.ofNat 64 pre := by
      rw [hu2, SymState.toState_getMem]; dsimp only [htlSaveBSym.res]
      rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hregSA .x2 (by decide), hsp, hsp120])]
      dsimp only [E.eval, BinOp.eval]; rw [hregSA .x21 (by decide), hs5, hu1_5, hu1_dig]
      exact bv_sub_of_le (htW layer - 1) d hd_le (by omega)
    -- Call 1 (`off+12`): `run_chain(0, pre)`
    have hf1 : fetch image u2 = some (.base (.JAL .x1 imm1)) := by
      rw [CodeAt.fetch_at hcode (off + 12) w1 hJ1.1 u2 hu2pc, hJ1.2.1]
    have hstC1 := Steps.of_jal_ra hf1
    set u3 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 imm1) with hu3
    have hu3pc : u3.pc = baseHnm + 0x7c#64 := by
      change u2.pc + signExtend21 imm1 = baseHnm + 0x7c#64
      rw [hu2pc, hbase, BitVec.add_assoc, BitVec.add_assoc, hJ1.2.2]
    have hu3_1 : u3.getReg .x1 = base + BitVec.ofNat 64 (4 * (off + 13)) := by
      rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, bv_reloc_step base (off + 12) 1 (by omega)]
    have hrc1 := runChain_spec hc.rc u3 hu3pc KIND_F_HT layer lf ch tree 0 pre true sd (by omega)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha0)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha1)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha2)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha3)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hregSA .x9 (by decide), hs1])
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; rfl)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hregSA .x21 (by decide), hs5, hu1_5, hu1_dig]; exact bv_sub_of_le (htW layer - 1) d hd_le (by omega))
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; rfl)
    rw [chainIdeal_eq_htChainM] at hrc1
    have hrun1 := SimRun.steps_then (hstSA.trans (hstSB.trans hstC1)) hrc1
    unfold htLeafOneChainM; dsimp only
    have hbind := hrun1.bind
      (ideal₂ := fun mid => do
        let e ← htChainM layer tree lf ch pre d mid
        pure (e, some mid))
      (m₂ := 60 + 19 * d)
      (P₂ := fun _ mid _ t res c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * (off + 37)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [res.1])) ∧
        t.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 res.1 ∧
        t.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 res.1 ∧
        res.2 = some mid ∧
        NodeAt t (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid ∧
        RegsPreserved htlChainClob s t ∧
        MemEqOutside (htlChainRange sp true ch) s t ∧
        c2.steps ≤ 60 + 19 * d ∧
        c2.cycles ≤ 60 + (21 + ORACLE_QUERY_RISCV_CYCLES) * d ∧
        c2.blocks = d ∧
        c2.calls = d)
      (fun u4 mid c1 hP1 _ => by
        obtain ⟨c1', ⟨hu4pc, hu4_10, hu4_11, hu4_12, hregRC1, hmemRC1, hstRC1, hcycRC1, hblkRC1, hcalRC1⟩, _, rfl⟩ := hP1
        have hu4pc' : u4.pc = base + BitVec.ofNat 64 (4 * (off + 13)) := by
          rw [hu4pc, hu3_1]; exact bv_ret_align hcode (off + 13)
        have hreg_s_u4 : RegsPreserved callerClob s u4 := fun r hr => by
          have hrRC : r ∉ runChainClob := fun hm => hr (by
            simp only [runChainClob, callerClob, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
          rw [hregRC1 r hrRC, hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
            hregSB r hr, hregSA r hr]
        have hmem_s_u4 : MemEqOutside [(0x1000, 0x1060), (sp.toNat - 24, sp.toNat)] s u4 := fun a ha => by
          have h0 := ha (0x1000, 0x1060) (by simp)
          have h1 := ha (sp.toNat - 24, sp.toNat) (by simp)
          rw [hmemRC1 a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact h0),
            hu3, MachineState.getMem_setPC, MachineState.getMem_setReg,
            hmemSB a (fun r hr => by simp at hr; subst hr; exact h1),
            hmemSA a (fun r hr => by simp at hr; subst hr; exact h1)]
        have hu4_sp_mem : ∀ k : Nat, k ∈ [24, 16, 8] →
            u4.getMem (BitVec.ofNat 64 (sp.toNat - k)) = u2.getMem (BitVec.ofNat 64 (sp.toNat - k)) := by
          intro k hk
          have hk' : k ≤ 24 := by simp at hk; omega
          rw [hmemRC1 _ (fun r hr => by
            simp [hashBufRange] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hu3, MachineState.getMem_setPC, MachineState.getMem_setReg]
        -- SaveC (`off+13..off+19`, 7 steps)
        have hsubSC : CodeAt image (base + BitVec.ofNat 64 (4 * (off + 13))) htlSaveC := by
          simpa [hSC] using CodeAt.sub hcode (off + 13) 7 (by omega)
        have hoblSC : htlSaveCSym.res.obligs u4 := by
          dsimp only [Result.obligs, htlSaveCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hreg_s_u4 .x27 (by decide), hs11, hsg16, hsg8, hsg0]
          exact ⟨accessValid_of_nat _ 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
        have hstSC := symRun_reloc htlSaveCSym htlIndepSaveC hsubSC u4 hu4pc' hoblSC
        set u5 := htlSaveCSym.res.st.toState u4 (htlSaveCSym.res.pc.eval u4 + ((base + BitVec.ofNat 64 (4 * (off + 13))) - 0x1000#64)) with hu5
        have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * (off + 20)) := by
          rw [hu5, SymState.toState_pc]; dsimp only [htlSaveCSym.res, E.eval]
          rw [show off + 20 = (off + 13) + 7 by omega, ← bv_reloc_step base (off + 13) 7 (by omega)]
          exact bv_reloc_eq (base + BitVec.ofNat 64 (4 * (off + 13))) _ _ rfl
        have hregSC : RegsPreserved callerClob u4 u5 := SymState.regsPreserved htlPresSaveC u4 _
        have hmemSC : MemEqOutside [(0x5c800 + 32 * ch, 0x5c820 + 32 * ch)] u4 u5 := by
          apply SymState.memEqOutside u4 _
          intro kv hkv a ha
          have h0 := ha (0x5c800 + 32 * ch, 0x5c820 + 32 * ch) (by simp)
          dsimp only [htlSaveCSym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl
          · intro heq; have := congrArg BitVec.toNat heq
            dsimp only [Addr.eval, E.eval, BinOp.eval] at this
            rw [hreg_s_u4 .x27 (by decide), hs11, hsg16, bv_ofNat_toNat_of_lt (by omega)] at this; omega
          · intro heq; have := congrArg BitVec.toNat heq
            dsimp only [Addr.eval, E.eval, BinOp.eval] at this
            rw [hreg_s_u4 .x27 (by decide), hs11, hsg8, bv_ofNat_toNat_of_lt (by omega)] at this; omega
          · intro heq; have := congrArg BitVec.toNat heq
            dsimp only [Addr.eval, E.eval, BinOp.eval] at this
            rw [hreg_s_u4 .x27 (by decide), hs11, hsg0, bv_ofNat_toNat_of_lt (by omega)] at this; omega
        have hu5_mid : NodeAt u5 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hsg_base, hu5, SymState.toState_getMem]; dsimp only [htlSaveCSym.res]
            rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hreg_s_u4 .x27 (by decide), hs11, hsg16]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
              memEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hreg_s_u4 .x27 (by decide), hs11, hsg8]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
              memEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hreg_s_u4 .x27 (by decide), hs11, hsg0])]
            exact hu4_10
          · rw [hsg_base, hsg_p8, hu5, SymState.toState_getMem]; dsimp only [htlSaveCSym.res]
            rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hreg_s_u4 .x27 (by decide), hs11, hsg16]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
              memEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hreg_s_u4 .x27 (by decide), hs11, hsg8])]
            exact hu4_11
          · rw [hsg_base, hsg_p16, hu5, SymState.toState_getMem]; dsimp only [htlSaveCSym.res]
            rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hreg_s_u4 .x27 (by decide), hs11, hsg16])]
            exact hu4_12
        -- SaveD (`off+20..off+22`, 3 steps)
        have hsubSD : CodeAt image (base + BitVec.ofNat 64 (4 * (off + 20))) htlSaveD := by
          simpa [hSD] using CodeAt.sub hcode (off + 20) 3 (by omega)
        have hoblSD : htlSaveDSym.res.obligs u5 := by
          dsimp only [Result.obligs, htlSaveDSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
          rw [hregSC .x2 (by decide), hreg_s_u4 .x2 (by decide), hsp, hsp104, hsp120, hsp112]
          exact ⟨accessValid_of_nat _ 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
        have hstSD := symRun_reloc htlSaveDSym htlIndepSaveD hsubSD u5 hu5pc hoblSD
        set u6 := htlSaveDSym.res.st.toState u5 (htlSaveDSym.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * (off + 20))) - 0x1000#64)) with hu6
        have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * (off + 23)) := by
          rw [hu6, SymState.toState_pc]; dsimp only [htlSaveDSym.res, E.eval]
          rw [show off + 23 = (off + 20) + 3 by omega, ← bv_reloc_step base (off + 20) 3 (by omega)]
          exact bv_reloc_eq (base + BitVec.ofNat 64 (4 * (off + 20))) _ _ rfl
        have hregSD : RegsPreserved callerClob u5 u6 := SymState.regsPreserved htlPresSaveD u5 _
        have hmemSD : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil htlMemSaveD u5 _
        have hu5_sp_eq : ∀ k : Nat, k ∈ [24, 16, 8] →
            u5.getMem (BitVec.ofNat 64 (sp.toNat - k)) = u2.getMem (BitVec.ofNat 64 (sp.toNat - k)) := by
          intro k hk
          have hk' : k ≤ 24 := by simp at hk; omega
          rw [hmemSC _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hu4_sp_mem k hk]
        -- `j` (`off+23` -> `off+26`), then the shared tail `mv a4,s1; li a7,1` (`off+26..off+27`)
        have hfJ : fetch image u6 = some (.base (.JAL .x0 0x00000c#21)) := by
          rw [CodeAt.fetch_at hcode (off + 23) 0x00c0006f#32 hJJ u6 hu6pc]; rfl
        have hstJ := Steps.of_j hfJ
        set u6j := u6.setPC (u6.pc + signExtend21 0x00000c#21) with hu6j
        have hu6jpc : u6j.pc = base + BitVec.ofNat 64 (4 * (off + 26)) := by
          change u6.pc + signExtend21 0x00000c#21 = _
          rw [hu6pc, show signExtend21 0x00000c#21 = BitVec.ofNat 64 (4 * 3) from by decide,
            bv_reloc_step base (off + 23) 3 (by omega)]
        have hsubTL : CodeAt image (base + BitVec.ofNat 64 (4 * (off + 26))) htlTail := by
          simpa [hTL] using CodeAt.sub hcode (off + 26) 2 (by omega)
        have hstTL := symRun_reloc htlTailSym htlIndepTail hsubTL u6j hu6jpc
          (by dsimp only [Result.obligs, htlTailSym.res, Oblig.all])
        set u6t := htlTailSym.res.st.toState u6j (htlTailSym.res.pc.eval u6j + ((base + BitVec.ofNat 64 (4 * (off + 26))) - 0x1000#64)) with hu6t
        have hu6tpc : u6t.pc = base + BitVec.ofNat 64 (4 * (off + 28)) := by
          rw [hu6t, SymState.toState_pc]; dsimp only [htlTailSym.res, E.eval]
          rw [show off + 28 = (off + 26) + 2 by omega, ← bv_reloc_step base (off + 26) 2 (by omega)]
          exact bv_reloc_eq (base + BitVec.ofNat 64 (4 * (off + 26))) _ _ rfl
        have hregTL : RegsPreserved callerClob u6j u6t := SymState.regsPreserved htlPresTail u6j _
        have hregTL2 : RegsPreserved [.x14, .x17] u6j u6t := SymState.regsPreserved htlPresTail2 u6j _
        have hmemTL : ∀ a, u6t.getMem a = u6j.getMem a := SymState.memEq_of_nil htlMemTail u6j _
        have hTL_get : ∀ r, r ∉ ([.x14, .x17] : List Reg) → u6t.getReg r = u6.getReg r := fun r hr => by
          rw [hregTL2 r hr, hu6j, MachineState.getReg_setPC]
        have hTL14 : u6t.getReg .x14 = u6.getReg .x9 := by
          rw [hu6t, SymState.toState_getReg]; dsimp only [htlTailSym.res, RegFile.get, E.eval]
          rw [hu6j, MachineState.getReg_setPC]
        have hTL17 : u6t.getReg .x17 = 1#64 := by
          rw [hu6t, SymState.toState_getReg]; rfl
        -- Call 2 (`off+28`): `run_chain(pre, d)`
        have hf2 : fetch image u6t = some (.base (.JAL .x1 imm3)) := by
          rw [CodeAt.fetch_at hcode (off + 28) w3 hJ3.1 u6t hu6tpc, hJ3.2.1]
        have hstC2 := Steps.of_jal_ra hf2
        set u7 := (u6t.setReg .x1 (u6t.pc + 4#64)).setPC (u6t.pc + signExtend21 imm3) with hu7
        have hu7pc : u7.pc = baseHnm + 0x7c#64 := by
          change u6t.pc + signExtend21 imm3 = baseHnm + 0x7c#64
          rw [hu6tpc, hbase, BitVec.add_assoc, BitVec.add_assoc, hJ3.2.2]
        have hu7_1 : u7.getReg .x1 = base + BitVec.ofNat 64 (4 * (off + 29)) := by
          rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu6tpc]
          rw [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, bv_reloc_step base (off + 28) 1 (by omega)]
        have hrc2 := runChain_spec hc.rc u7 hu7pc KIND_F_HT layer lf ch tree pre d true mid (by omega)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL_get .x10 (by decide), hu6, SymState.toState_getReg]; dsimp only [htlSaveDSym.res, RegFile.get, E.eval]; rw [hu5, SymState.toState_getReg]; exact hu4_10)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL_get .x11 (by decide), hu6, SymState.toState_getReg]; dsimp only [htlSaveDSym.res, RegFile.get, E.eval]; rw [hu5, SymState.toState_getReg]; exact hu4_11)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL_get .x12 (by decide), hu6, SymState.toState_getReg]; dsimp only [htlSaveDSym.res, RegFile.get, E.eval]; rw [hu5, SymState.toState_getReg]; exact hu4_12)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL_get .x13 (by decide), hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [hregSC .x2 (by decide), hreg_s_u4 .x2 (by decide), hsp, hsp104, hu5_sp_eq 24 (by simp), hu2_sp104])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL14, hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval]
              rw [hregSC .x9 (by decide), hreg_s_u4 .x9 (by decide), hs1])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL_get .x15 (by decide), hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [hregSC .x2 (by decide), hreg_s_u4 .x2 (by decide), hsp, hsp120, hu5_sp_eq 8 (by simp), hu2_sp120])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL_get .x16 (by decide), hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [hregSC .x2 (by decide), hreg_s_u4 .x2 (by decide), hsp, hsp112, hu5_sp_eq 16 (by simp), hu2_sp112])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hTL17]; rfl)
        rw [chainIdeal_eq_htChainM] at hrc2
        have hrun2 := SimRun.steps_then (hstSC.trans (hstSD.trans (hstJ.trans (hstTL.trans hstC2)))) hrc2
        have hfin2 := SimRun.then_exists_steps hrun2 (k := 8)
          (Q := fun v2 ep c2 =>
            v2.pc = base + BitVec.ofNat 64 (4 * (off + 37)) ∧
            v2.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [ep])) ∧
            v2.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 ep ∧
            v2.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 ep ∧
            NodeAt v2 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid ∧
            RegsPreserved htlChainClob s v2 ∧
            MemEqOutside (htlChainRange sp true ch) s v2 ∧
            c2.steps ≤ 60 + 19 * d ∧
            c2.cycles ≤ 60 + (21 + ORACLE_QUERY_RISCV_CYCLES) * d ∧
            c2.blocks = d ∧
            c2.calls = d)
          (fun u8 ep c2' hP2 _ => by
            obtain ⟨c2'', ⟨hu8pc, hu8_10, hu8_11, hu8_12, hregRC2, hmemRC2, hstRC2, hcycRC2, hblkRC2, hcalRC2⟩, _, rfl⟩ := hP2
            have hu9pc : u8.pc = base + BitVec.ofNat 64 (4 * (off + 29)) := by
              rw [hu8pc, hu7_1]; exact bv_ret_align hcode (off + 29)
            have hreg_s_u9 : RegsPreserved callerClob s u8 := fun r hr => by
              have hrRC : r ∉ runChainClob := fun hm => hr (by
                simp only [runChainClob, callerClob, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
              rw [hregRC2 r hrRC, hu7, MachineState.getReg_setPC,
                MachineState.getReg_setReg_ne _ _ _ _ hr1, hregTL r hr, hu6j, MachineState.getReg_setPC,
                hregSD r hr, hregSC r hr, hreg_s_u4 r hr]
            obtain ⟨v2, hstST, hv2pc, hv2_24, hwm0, hwm8, hregST, hmemST⟩ := hStoreTail u8 ep hu9pc
              hu8_10 hu8_11 hu8_12
              (by rw [hreg_s_u9 .x24 (by decide), hs8])
              (by rw [hreg_s_u9 .x27 (by decide), hs11])
            refine ⟨v2, 8, 8, le_rfl, hstST, hv2pc, hv2_24, hwm0, hwm8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have hmid_u9 : NodeAt u8 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid := by
                refine ⟨?_, ?_, ?_⟩
                · rw [hmemRC2 _ (fun r hr => by
                    simp [hashBufRange] at hr; subst hr; right; rw [hsg_base, bv_ofNat_toNat_of_lt (by omega)]; omega),
                    hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTL, hu6j, MachineState.getMem_setPC, hmemSD]; exact hu5_mid.1
                · rw [hmemRC2 _ (fun r hr => by
                    simp [hashBufRange] at hr; subst hr; right; rw [hsg_base, hsg_p8, bv_ofNat_toNat_of_lt (by omega)]; omega),
                    hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTL, hu6j, MachineState.getMem_setPC, hmemSD]; exact hu5_mid.2.1
                · rw [hmemRC2 _ (fun r hr => by
                    simp [hashBufRange] at hr; subst hr; right; rw [hsg_base, hsg_p16, bv_ofNat_toNat_of_lt (by omega)]; omega),
                    hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTL, hu6j, MachineState.getMem_setPC, hmemSD]; exact hu5_mid.2.2
              exact hmid_u9.of_memEqOutside hmemST
                (fun r hr => by simp at hr; subst hr; right; rw [hsg_base, bv_ofNat_toNat_of_lt (by omega)]; omega)
                (fun r hr => by simp at hr; subst hr; right; rw [hsg_base, hsg_p8, bv_ofNat_toNat_of_lt (by omega)]; omega)
                (fun r hr => by simp at hr; subst hr; right; rw [hsg_base, hsg_p16, bv_ofNat_toNat_of_lt (by omega)]; omega)
            · intro r hr
              have hrc' : r ∉ callerClob := fun h => hr (by simp [htlChainClob, h])
              rw [hregST r hr, hreg_s_u9 r hrc']
            · intro a ha
              have h0 := ha (0x1000, 0x1060) (by simp [htlChainRange])
              have h1 := ha (0x1610 + 16 * ch, 0x1620 + 16 * ch) (by simp [htlChainRange])
              have h2 := ha (0x5c800 + 32 * ch, 0x5c820 + 32 * ch) (by simp [htlChainRange])
              have h3 := ha (sp.toNat - 24, sp.toNat) (by simp [htlChainRange])
              rw [hmemST a (fun r hr => by simp at hr; subst hr; exact h1),
                hmemRC2 a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact h0),
                hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTL, hu6j, MachineState.getMem_setPC, hmemSD,
                hmemSC a (fun r hr => by simp at hr; subst hr; exact h2),
                hmem_s_u4 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> assumption)]
            · dsimp only [ExecCost.add, htlSaveCSym.res, htlSaveDSym.res, htlTailSym.res]; omega
            · dsimp only [ExecCost.add, htlSaveCSym.res, htlSaveDSym.res, htlTailSym.res]; omega
            · dsimp only [ExecCost.add]; omega
            · dsimp only [ExecCost.add]; omega)
        have hbind2 := hfin2.bind (ideal₂ := fun e => pure (e, some mid)) (m₂ := 0)
          (P₂ := fun u e _ t res c0 => t = u ∧ res = (e, some mid) ∧ c0 = ExecCost.zero)
          (fun t e _ _ _ => SimRun.of_steps_val (e, some mid) (Steps.refl t))
        refine hbind2.conseq (by dsimp only [htlSaveCSym.res, htlSaveDSym.res, htlTailSym.res]; omega) ?_
        rintro t res c ⟨u, e, c2a, c2b, ⟨hvpc, hv24, hwm0, hwm8, hmid, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
        exact ⟨hvpc, hv24, hwm0, hwm8, rfl, hmid, hreg, hmem,
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
          (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩)
    refine hbind.conseq (by dsimp only [htlSaveASym.res, htlSaveBSym.res]; omega) ?_
    rintro t res c ⟨u, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
      ⟨hvpc, hv24, hwm0, hwm8, hres2, hmid, hreg, hmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨hvpc, hv24, hwm0, hwm8, (fun _ hv => ⟨mid, hres2, hmid⟩), (fun h => by cases h), hreg, hmem, ?_, ?_, ?_, ?_⟩
    · dsimp only [ExecCost.add, htlSaveASym.res, htlSaveBSym.res]; omega
    · dsimp only [ExecCost.add, htlSaveASym.res, htlSaveBSym.res]
      have hmul : (21 + ORACLE_QUERY_RISCV_CYCLES) * pre + (21 + ORACLE_QUERY_RISCV_CYCLES) * d =
          (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) := by
        rw [← Nat.mul_add, hpre_def]; congr 1; omega
      omega
    · dsimp only [ExecCost.add]; omega
    · dsimp only [ExecCost.add]; omega

end ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
