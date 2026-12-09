import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C Single-Chain Shard (`HtLeafChain.lean`)

Proves `htlOneChain_spec`, the single-chain helper of the PIS-2 chain loop inside the compact
`CODE_ht_leaf` (79 words + padding), for both `digs = none` (`54..55`) and `digs = some v`
(`38..53`); both paths end in the shared store `56..59`. The loop keeps pointer registers
`s6 = 0x1610 + 16 c`, `s7 = 0x5c800 + 32 c`, `s9 = 0x1260 + 8 c`.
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

def htlSaveA  : List (BitVec 32) := (CODE_ht_leaf.drop 38).take 1
def htlSaveB  : List (BitVec 32) := (CODE_ht_leaf.drop 39).take 4
def htlSaveC  : List (BitVec 32) := (CODE_ht_leaf.drop 44).take 3
def htlSaveD  : List (BitVec 32) := (CODE_ht_leaf.drop 47).take 5
def htlNoSave : List (BitVec 32) := (CODE_ht_leaf.drop 54).take 1
def htlStore  : List (BitVec 32) := (CODE_ht_leaf.drop 56).take 4

shrincs_block htlSaveASym  := symRun {} htlSaveA  0x1000#64 4
shrincs_block htlSaveBSym  := symRun {} htlSaveB  0x1000#64 8
shrincs_block htlSaveCSym  := symRun {} htlSaveC  0x1000#64 6
shrincs_block htlSaveDSym  := symRun {} htlSaveD  0x1000#64 9
shrincs_block htlNoSaveSym := symRun {} htlNoSave 0x1000#64 4
shrincs_block htlStoreSym  := symRun {} htlStore  0x1000#64 8

private theorem htlIndepSaveA  : allPcIndep htlSaveA  = true := rfl
private theorem htlIndepSaveB  : allPcIndep htlSaveB  = true := rfl
private theorem htlIndepSaveC  : allPcIndep htlSaveC  = true := rfl
private theorem htlIndepSaveD  : allPcIndep htlSaveD  = true := rfl
private theorem htlIndepNoSave : allPcIndep htlNoSave = true := rfl
private theorem htlIndepStore  : allPcIndep htlStore  = true := rfl

def htlChainClob : List Reg := .x24 :: callerClob

private theorem htlPresSaveA  : regFilePreserved callerClob   htlSaveASym.res.st.regs  = true := rfl
private theorem htlPresSaveB  : regFilePreserved callerClob   htlSaveBSym.res.st.regs  = true := rfl
private theorem htlPresSaveC  : regFilePreserved callerClob   htlSaveCSym.res.st.regs  = true := rfl
private theorem htlPresSaveD  : regFilePreserved callerClob   htlSaveDSym.res.st.regs  = true := rfl
private theorem htlPresNoSave : regFilePreserved callerClob   htlNoSaveSym.res.st.regs = true := rfl
private theorem htlPresStore  : regFilePreserved htlChainClob htlStoreSym.res.st.regs  = true := rfl

private theorem htlMemSaveD  : htlSaveDSym.res.st.mem  = [] := rfl
private theorem htlMemNoSave : htlNoSaveSym.res.st.mem = [] := rfl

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


theorem av8 (n : Nat) (h1 : n + 8 ≤ 0x1000000) (h2 : n % 8 = 0) :
    accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

/-! ### Unified One-Chain Specification (`38..59` / `54..59`) -/

theorem htlOneChain_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) (endsRev : List Node)
    (hly : layer < 4) (_hlf : lf < 4096) (hch : ch < htL layer) (hlen : endsRev.length = ch)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hdigs_ok : ∀ v, digs = some v → WotsDigsInMem s v (htL layer) ∧ wotsNat v ch ≤ htW layer - 1)
    (hpc : s.pc = baseHnm + 0x134#64 + BitVec.ofNat 64 (4 * (if digs.isSome then 38 else 54)))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (htW layer - 1))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (0x1610 + 16 * ch))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (0x5c800 + 32 * ch))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsRev))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (0x1260 + 8 * ch))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 ch)
    (ha0 : s.getReg .x10 = nodeLo0 sd)
    (ha1 : s.getReg .x11 = nodeLo1 sd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit sd))
    (ha3 : s.getReg .x13 = packHdr0 0 KIND_F_HT layer lf ch 0 0)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 0)
    (ha7 : s.getReg .x17 = 1#64) :
    SimRun image s (htLeafOneChainM layer tree lf ch digs sd)
      (72 + 19 * (htW layer - 1))
      (fun t res c =>
        t.pc = baseHnm + 0x134#64 + BitVec.ofNat 64 (4 * 60) ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [res.1])) ∧
        t.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 res.1 ∧
        t.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 res.1 ∧
        (∀ v, digs = some v → ∃ mid, res.2 = some mid ∧
          NodeAt t (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid) ∧
        (digs = none → res.2 = none) ∧
        RegsPreserved htlChainClob s t ∧
        MemEqOutside (htlChainRange sp digs.isSome ch) s t ∧
        c.steps ≤ 72 + 19 * (htW layer - 1) ∧
        c.cycles ≤ 72 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
        c.blocks = htW layer - 1 ∧
        c.calls = htW layer - 1) := by
  set base := baseHnm + 0x134#64 with hbase
  have hcode : CodeAt image base CODE_ht_leaf := hc.hl
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hW_lt : htW layer - 1 < 65 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hcodeLen : CODE_ht_leaf.length = 79 := rfl
  have hp8 : BitVec.ofNat 64 (0x1610 + 16 * ch) + 8#64 = BitVec.ofNat 64 (0x1618 + 16 * ch) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  -- Shared store (`56..59`, 4 steps)
  have hStoreTail : ∀ (u : MachineState) (ep : Node),
      u.pc = base + BitVec.ofNat 64 (4 * 56) →
      u.getReg .x10 = nodeLo0 ep →
      u.getReg .x11 = nodeLo1 ep →
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit ep) →
      u.getReg .x22 = BitVec.ofNat 64 (0x1610 + 16 * ch) →
      u.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsRev) →
      u.getReg .x27 = BitVec.ofNat 64 ch →
      ∃ v : MachineState,
        Steps image u 4 4 v ∧
        v.pc = base + BitVec.ofNat 64 (4 * 60) ∧
        v.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [ep])) ∧
        v.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 ep ∧
        v.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 ep ∧
        RegsPreserved htlChainClob u v ∧
        MemEqOutside [(0x1610 + 16 * ch, 0x1620 + 16 * ch)] u v := by
    intro u ep hupc hu10 hu11 hu12 hu22 hu24 hu27
    have hsubST : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) htlStore := by
      simpa [htlStore] using CodeAt.sub hcode 56 4 (by decide)
    have hoblST : htlStoreSym.res.obligs u := by
      dsimp only [Result.obligs, htlStoreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
      simp only [hu22, hp8, BitVec.add_zero]
      exact ⟨av8 _ (by omega) (by omega), av8 _ (by omega) (by omega)⟩
    have hstST := symRun_reloc htlStoreSym htlIndepStore hsubST u hupc hoblST
    set v := htlStoreSym.res.st.toState u (htlStoreSym.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 56)) - 0x1000#64)) with hv
    refine ⟨v, Steps.of_eq hstST rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved htlPresStore u _, ?_⟩
    · rw [hv, SymState.toState_pc]; dsimp only [htlStoreSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    · rw [hv, SymState.toState_getReg]
      dsimp only [htlStoreSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hu24, hu12, hu27, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← hlen]
      exact hiMaskOf_or_append endsRev ep (by omega)
    · rw [hv, SymState.toState_getMem]; dsimp only [htlStoreSym.res]
      rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hu22, hp8]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
        memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu22, BitVec.add_zero])]
      exact hu10
    · rw [hv, SymState.toState_getMem]; dsimp only [htlStoreSym.res]
      rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu22, hp8])]
      exact hu11
    · apply SymState.memEqOutside u _
      intro kv hkv a ha
      have h0 := ha (0x1610 + 16 * ch, 0x1620 + 16 * ch) (by simp)
      dsimp only [htlStoreSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl
      · intro heq; have := congrArg BitVec.toNat heq
        dsimp only [Addr.eval, E.eval] at this
        rw [hu22, hp8, bv_ofNat_toNat_of_lt (by omega)] at this; omega
      · intro heq; have := congrArg BitVec.toNat heq
        dsimp only [Addr.eval, E.eval] at this
        rw [hu22, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)] at this; omega
  cases digs with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    have hsubNS : CodeAt image (base + BitVec.ofNat 64 (4 * 54)) htlNoSave := by
      simpa [htlNoSave] using CodeAt.sub hcode 54 1 (by decide)
    have hstNS := symRun_reloc htlNoSaveSym htlIndepNoSave hsubNS s hpc
      (by dsimp only [Result.obligs, htlNoSaveSym.res, Oblig.all])
    set u1 := htlNoSaveSym.res.st.toState s (htlNoSaveSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 55) := by
      rw [hu1, SymState.toState_pc]; dsimp only [htlNoSaveSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregNS : RegsPreserved callerClob s u1 := SymState.regsPreserved htlPresNoSave s _
    have hmemNS : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil htlMemNoSave s _
    have hf3 : fetch image u1 = some (.base (.JAL .x1 0x1ffe74#21)) := by
      rw [CodeAt.fetch_at hcode 55 0xe75ff0ef#32 rfl u1 hu1pc]; rfl
    have hstC3 := Steps.of_jal_ra hf3
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffe74#21) with hu2
    have hu2pc : u2.pc = baseHnm + 0x84#64 := by
      change u1.pc + signExtend21 0x1ffe74#21 = baseHnm + 0x84#64
      rw [hu1pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (baseHnm + ·) (by decide)
    have hu2_1 : u2.getReg .x1 = base + BitVec.ofNat 64 (4 * 56) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc, BitVec.add_assoc]
      exact congrArg (base + ·) (by decide)
    have hrc := runChain_spec hc.rc u2 hu2pc KIND_F_HT layer lf ch tree 0 (htW layer - 1) true sd
      (by omega)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha0)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha1)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha2)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha3)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha4)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha5)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact hs5)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, SymState.toState_getReg]; exact ha7)
    rw [chainIdeal_eq_htChainM] at hrc
    have hrun := SimRun.steps_then (hstNS.trans hstC3) hrc
    have hfin := SimRun.then_exists_steps hrun (k := 4)
      (Q := fun v ep c =>
        v.pc = base + BitVec.ofNat 64 (4 * 60) ∧
        v.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [ep])) ∧
        v.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 ep ∧
        v.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 ep ∧
        RegsPreserved htlChainClob s v ∧
        MemEqOutside (htlChainRange sp false ch) s v ∧
        c.steps ≤ 72 + 19 * (htW layer - 1) ∧
        c.cycles ≤ 72 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
        c.blocks = htW layer - 1 ∧
        c.calls = htW layer - 1)
      (fun u3 ep c1 hP1 _ => by
        obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, hregRC, hmemRC, hstRC, hcycRC, hblkRC, hcalRC⟩, _, rfl⟩ := hP1
        have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 56) := by
          rw [hu3pc, hu2_1]; exact bv_ret_align hcode 56
        have hreg_s_u3 : RegsPreserved callerClob s u3 := fun r hr => by
          have hrRC : r ∉ runChainClob := fun hm => hr (by
            simp only [runChainClob, callerClob, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
          rw [hregRC r hrRC, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1, hregNS r hr]
        obtain ⟨v, hstST, hvpc, hv24, hwm0, hwm8, hregST, hmemST⟩ := hStoreTail u3 ep hu3pc'
          hu3_10 hu3_11 hu3_12 (by rw [hreg_s_u3 .x22 (by decide), hs6])
          (by rw [hreg_s_u3 .x24 (by decide), hs8]) (by rw [hreg_s_u3 .x27 (by decide), hs11])
        refine ⟨v, 4, 4, le_rfl, hstST, hvpc, hv24, hwm0, hwm8, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have hdig_addr_eq : ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ch) = BitVec.ofNat 64 (0x1260 + 8 * ch) := by
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
    have hsg_base : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) = BitVec.ofNat 64 (0x5c800 + 32 * ch) := by
      rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
    have hsg_p8 : BitVec.ofNat 64 (0x5c800 + 32 * ch) + 8#64 = BitVec.ofNat 64 (0x5c808 + 32 * ch) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hsg_p16 : BitVec.ofNat 64 (0x5c800 + 32 * ch) + 16#64 = BitVec.ofNat 64 (0x5c810 + 32 * ch) := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    -- SaveA (`38`, 1 step): `sd a3, 104(sp)`
    have hsubSA : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) htlSaveA := by
      simpa [htlSaveA] using CodeAt.sub hcode 38 1 (by decide)
    have hoblSA : htlSaveASym.res.obligs s := by
      dsimp only [Result.obligs, htlSaveASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      rw [hsp, hsp104]
      exact av8 _ (by omega) (by omega)
    have hstSA := symRun_reloc htlSaveASym htlIndepSaveA hsubSA s hpc hoblSA
    set u1 := htlSaveASym.res.st.toState s (htlSaveASym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 38)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 39) := by
      rw [hu1, SymState.toState_pc]; dsimp only [htlSaveASym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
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
    have hu1_dig : u1.getMem (BitVec.ofNat 64 (0x1260 + 8 * ch)) = BitVec.ofNat 64 d := by
      rw [hmemSA _ (fun r hr => by simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        ← hdig_addr_eq]
      exact hdigs_mem ch hch
    have hu1_25 : u1.getReg .x25 = BitVec.ofNat 64 (0x1260 + 8 * ch) := by rw [hregSA .x25 (by decide), hs9]
    have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 (htW layer - 1) := by rw [hregSA .x21 (by decide), hs5]
    have hu1_2 : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by rw [hregSA .x2 (by decide), hsp]
    have hu1_sp104 : u1.getMem (BitVec.ofNat 64 (sp.toNat - 24)) = packHdr0 0 KIND_F_HT layer lf ch 0 0 := by
      rw [hu1, SymState.toState_getMem]; dsimp only [htlSaveASym.res]
      rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp, hsp104])]
      exact ha3
    -- SaveB (`39..42`, 4 steps): `ld t2, 0(s9); sd t2, 112(sp); sub a6, s5, t2; sd a6, 120(sp)`
    have hsubSB : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) htlSaveB := by
      simpa [htlSaveB] using CodeAt.sub hcode 39 4 (by decide)
    have hoblSB : htlSaveBSym.res.obligs u1 := by
      dsimp only [Result.obligs, htlSaveBSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      simp only [hu1_2, hsp112, hsp120, hu1_25, BitVec.add_zero]
      exact ⟨av8 _ (by omega) (by omega), av8 _ (by omega) (by omega), av8 _ (by omega) (by omega)⟩
    have hstSB := symRun_reloc htlSaveBSym htlIndepSaveB hsubSB u1 hu1pc hoblSB
    set u2 := htlSaveBSym.res.st.toState u1 (htlSaveBSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 43) := by
      rw [hu2, SymState.toState_pc]; dsimp only [htlSaveBSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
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
        rw [hu1_2, hsp120, bv_ofNat_toNat_of_lt (by omega)] at this; omega
      · intro heq; have := congrArg BitVec.toNat heq
        dsimp only [Addr.eval, E.eval] at this
        rw [hu1_2, hsp112, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hu2_sp104 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 24)) = packHdr0 0 KIND_F_HT layer lf ch 0 0 := by
      rw [hu2, SymState.toState_getMem]; dsimp only [htlSaveBSym.res]
      rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hu1_2, hsp120]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
        memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hu1_2, hsp112]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]
      exact hu1_sp104
    have hu2_sp112 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = BitVec.ofNat 64 d := by
      rw [hu2, SymState.toState_getMem]; dsimp only [htlSaveBSym.res]
      rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hu1_2, hsp120]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
        memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu1_2, hsp112])]
      dsimp only [E.eval]; rw [hu1_25, hu1_dig]
    have hu2_sp120 : u2.getMem (BitVec.ofNat 64 (sp.toNat - 8)) = BitVec.ofNat 64 pre := by
      rw [hu2, SymState.toState_getMem]; dsimp only [htlSaveBSym.res]
      rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu1_2, hsp120])]
      dsimp only [E.eval, BinOp.eval]; rw [hu1_21, hu1_25, hu1_dig]
      exact bv_sub_of_le (htW layer - 1) d hd_le (by omega)
    -- Call 1 (`43`): `run_chain(0, pre)`
    have hf1 : fetch image u2 = some (.base (.JAL .x1 0x1ffea4#21)) := by
      rw [CodeAt.fetch_at hcode 43 0xea5ff0ef#32 rfl u2 hu2pc]; rfl
    have hstC1 := Steps.of_jal_ra hf1
    set u3 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 0x1ffea4#21) with hu3
    have hu3pc : u3.pc = baseHnm + 0x84#64 := by
      change u2.pc + signExtend21 0x1ffea4#21 = baseHnm + 0x84#64
      rw [hu2pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (baseHnm + ·) (by decide)
    have hu3_1 : u3.getReg .x1 = base + BitVec.ofNat 64 (4 * 44) := by
      rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2pc, BitVec.add_assoc]
      exact congrArg (base + ·) (by decide)
    have hrc1 := runChain_spec hc.rc u3 hu3pc KIND_F_HT layer lf ch tree 0 pre true sd (by omega)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha0)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha1)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha2)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha3)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha4)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha5)
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu1_21, hu1_25, hu1_dig]; exact bv_sub_of_le (htW layer - 1) d hd_le (by omega))
      (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2, SymState.toState_getReg]; dsimp only [htlSaveBSym.res, RegFile.get, E.eval]; rw [hu1, SymState.toState_getReg]; exact ha7)
    rw [chainIdeal_eq_htChainM] at hrc1
    have hrun1 := SimRun.steps_then (hstSA.trans (hstSB.trans hstC1)) hrc1
    unfold htLeafOneChainM; dsimp only
    have hbind := hrun1.bind
      (ideal₂ := fun mid => do
        let e ← htChainM layer tree lf ch pre d mid
        pure (e, some mid))
      (m₂ := 40 + 19 * d)
      (P₂ := fun _ mid _ t res c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 60) ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [res.1])) ∧
        t.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 res.1 ∧
        t.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 res.1 ∧
        res.2 = some mid ∧
        NodeAt t (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid ∧
        RegsPreserved htlChainClob s t ∧
        MemEqOutside (htlChainRange sp true ch) s t ∧
        c2.steps ≤ 40 + 19 * d ∧
        c2.cycles ≤ 40 + (21 + ORACLE_QUERY_RISCV_CYCLES) * d ∧
        c2.blocks = d ∧
        c2.calls = d)
      (fun u4 mid c1 hP1 _ => by
        obtain ⟨c1', ⟨hu4pc, hu4_10, hu4_11, hu4_12, hregRC1, hmemRC1, hstRC1, hcycRC1, hblkRC1, hcalRC1⟩, _, rfl⟩ := hP1
        have hu4pc' : u4.pc = base + BitVec.ofNat 64 (4 * 44) := by
          rw [hu4pc, hu3_1]; exact bv_ret_align hcode 44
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
        have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 (0x5c800 + 32 * ch) := by rw [hreg_s_u4 .x23 (by decide), hs7]
        have hu4_2 : u4.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by rw [hreg_s_u4 .x2 (by decide), hsp]
        -- SaveC (`44..46`, 3 steps): `sd a0, 0(s7); sd a1, 8(s7); sd a2, 16(s7)`
        have hsubSC : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) htlSaveC := by
          simpa [htlSaveC] using CodeAt.sub hcode 44 3 (by decide)
        have hoblSC : htlSaveCSym.res.obligs u4 := by
          dsimp only [Result.obligs, htlSaveCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
          simp only [hu4_23, hsg_p16, hsg_p8, BitVec.add_zero]
          exact ⟨av8 _ (by omega) (by omega), av8 _ (by omega) (by omega), av8 _ (by omega) (by omega)⟩
        have hstSC := symRun_reloc htlSaveCSym htlIndepSaveC hsubSC u4 hu4pc' hoblSC
        set u5 := htlSaveCSym.res.st.toState u4 (htlSaveCSym.res.pc.eval u4 + ((base + BitVec.ofNat 64 (4 * 44)) - 0x1000#64)) with hu5
        have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 47) := by
          rw [hu5, SymState.toState_pc]; dsimp only [htlSaveCSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregSC : RegsPreserved callerClob u4 u5 := SymState.regsPreserved htlPresSaveC u4 _
        have hmemSC : MemEqOutside [(0x5c800 + 32 * ch, 0x5c820 + 32 * ch)] u4 u5 := by
          apply SymState.memEqOutside u4 _
          intro kv hkv a ha
          have h0 := ha (0x5c800 + 32 * ch, 0x5c820 + 32 * ch) (by simp)
          dsimp only [htlSaveCSym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl
          · intro heq; have := congrArg BitVec.toNat heq
            dsimp only [Addr.eval, E.eval] at this
            rw [hu4_23, hsg_p16, bv_ofNat_toNat_of_lt (by omega)] at this; omega
          · intro heq; have := congrArg BitVec.toNat heq
            dsimp only [Addr.eval, E.eval] at this
            rw [hu4_23, hsg_p8, bv_ofNat_toNat_of_lt (by omega)] at this; omega
          · intro heq; have := congrArg BitVec.toNat heq
            dsimp only [Addr.eval, E.eval] at this
            rw [hu4_23, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)] at this; omega
        have hu5_mid : NodeAt u5 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hsg_base, hu5, SymState.toState_getMem]; dsimp only [htlSaveCSym.res]
            rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hu4_23, hsg_p16]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
              memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hu4_23, hsg_p8]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
              memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu4_23, BitVec.add_zero])]
            exact hu4_10
          · rw [hsg_base, hsg_p8, hu5, SymState.toState_getMem]; dsimp only [htlSaveCSym.res]
            rw [memEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hu4_23, hsg_p16]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)),
              memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu4_23, hsg_p8])]
            exact hu4_11
          · rw [hsg_base, hsg_p16, hu5, SymState.toState_getMem]; dsimp only [htlSaveCSym.res]
            rw [memEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu4_23, hsg_p16])]
            exact hu4_12
        -- SaveD (`47..51`, 5 steps): `ld a3, 104(sp); mv a4, s1; ld a5, 120(sp); ld a6, 112(sp); li a7, 1`
        have hu5_2 : u5.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by rw [hregSC .x2 (by decide), hu4_2]
        have hsubSD : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) htlSaveD := by
          simpa [htlSaveD] using CodeAt.sub hcode 47 5 (by decide)
        have hoblSD : htlSaveDSym.res.obligs u5 := by
          dsimp only [Result.obligs, htlSaveDSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
          simp only [hu5_2, hsp104, hsp120, hsp112]
          exact ⟨av8 _ (by omega) (by omega), av8 _ (by omega) (by omega), av8 _ (by omega) (by omega)⟩
        have hstSD := symRun_reloc htlSaveDSym htlIndepSaveD hsubSD u5 hu5pc hoblSD
        set u6 := htlSaveDSym.res.st.toState u5 (htlSaveDSym.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hu6
        have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 52) := by
          rw [hu6, SymState.toState_pc]; dsimp only [htlSaveDSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregSD : RegsPreserved callerClob u5 u6 := SymState.regsPreserved htlPresSaveD u5 _
        have hmemSD : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil htlMemSaveD u5 _
        have hu5_sp_eq : ∀ k : Nat, k ∈ [24, 16, 8] →
            u5.getMem (BitVec.ofNat 64 (sp.toNat - k)) = u2.getMem (BitVec.ofNat 64 (sp.toNat - k)) := by
          intro k hk
          have hk' : k ≤ 24 := by simp at hk; omega
          rw [hmemSC _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hu4_sp_mem k hk]
        -- Call 2 (`52`): `run_chain(pre, d)`
        have hf2 : fetch image u6 = some (.base (.JAL .x1 0x1ffe80#21)) := by
          rw [CodeAt.fetch_at hcode 52 0xe81ff0ef#32 rfl u6 hu6pc]; rfl
        have hstC2 := Steps.of_jal_ra hf2
        set u7 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 0x1ffe80#21) with hu7
        have hu7pc : u7.pc = baseHnm + 0x84#64 := by
          change u6.pc + signExtend21 0x1ffe80#21 = baseHnm + 0x84#64
          rw [hu6pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (baseHnm + ·) (by decide)
        have hu7_1 : u7.getReg .x1 = base + BitVec.ofNat 64 (4 * 53) := by
          rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu6pc, BitVec.add_assoc]
          exact congrArg (base + ·) (by decide)
        have hrc2 := runChain_spec hc.rc u7 hu7pc KIND_F_HT layer lf ch tree pre d true mid (by omega)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]; dsimp only [htlSaveDSym.res, RegFile.get, E.eval]; rw [hu5, SymState.toState_getReg]; exact hu4_10)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]; dsimp only [htlSaveDSym.res, RegFile.get, E.eval]; rw [hu5, SymState.toState_getReg]; exact hu4_11)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]; dsimp only [htlSaveDSym.res, RegFile.get, E.eval]; rw [hu5, SymState.toState_getReg]; exact hu4_12)
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [hu5_2, hsp104, hu5_sp_eq 24 (by simp), hu2_sp104])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval]
              rw [hregSC .x9 (by decide), hreg_s_u4 .x9 (by decide), hs1])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [hu5_2, hsp120, hu5_sp_eq 8 (by simp), hu2_sp120])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]
              dsimp only [htlSaveDSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [hu5_2, hsp112, hu5_sp_eq 16 (by simp), hu2_sp112])
          (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6, SymState.toState_getReg]; rfl)
        rw [chainIdeal_eq_htChainM] at hrc2
        have hrun2 := SimRun.steps_then (hstSC.trans (hstSD.trans hstC2)) hrc2
        have hfin2 := SimRun.then_exists_steps hrun2 (k := 5)
          (Q := fun v2 ep c2 =>
            v2.pc = base + BitVec.ofNat 64 (4 * 60) ∧
            v2.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (endsRev ++ [ep])) ∧
            v2.getMem (BitVec.ofNat 64 (0x1610 + 16 * ch)) = nodeLo0 ep ∧
            v2.getMem (BitVec.ofNat 64 (0x1618 + 16 * ch)) = nodeLo1 ep ∧
            NodeAt v2 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid ∧
            RegsPreserved htlChainClob s v2 ∧
            MemEqOutside (htlChainRange sp true ch) s v2 ∧
            c2.steps ≤ 40 + 19 * d ∧
            c2.cycles ≤ 40 + (21 + ORACLE_QUERY_RISCV_CYCLES) * d ∧
            c2.blocks = d ∧
            c2.calls = d)
          (fun u8 ep c2' hP2 _ => by
            obtain ⟨c2'', ⟨hu8pc, hu8_10, hu8_11, hu8_12, hregRC2, hmemRC2, hstRC2, hcycRC2, hblkRC2, hcalRC2⟩, _, rfl⟩ := hP2
            have hu8pc' : u8.pc = base + BitVec.ofNat 64 (4 * 53) := by
              rw [hu8pc, hu7_1]; exact bv_ret_align hcode 53
            have hfJ : fetch image u8 = some (.base (.JAL .x0 0xc#21)) := by
              rw [CodeAt.fetch_at hcode 53 0x00c0006f#32 rfl u8 hu8pc']; rfl
            have hstJ := Steps.of_j hfJ
            set u9 := u8.setPC (u8.pc + signExtend21 0xc#21) with hu9
            have hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 56) := by
              change u8.pc + signExtend21 0xc#21 = _
              rw [hu8pc', show signExtend21 0xc#21 = BitVec.ofNat 64 (4 * 3) from by decide,
                bv_reloc_step base 53 3 (by omega)]
            have hreg_s_u9 : RegsPreserved callerClob s u9 := fun r hr => by
              have hrRC : r ∉ runChainClob := fun hm => hr (by
                simp only [runChainClob, callerClob, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
              rw [hu9, MachineState.getReg_setPC, hregRC2 r hrRC, hu7, MachineState.getReg_setPC,
                MachineState.getReg_setReg_ne _ _ _ _ hr1, hregSD r hr, hregSC r hr, hreg_s_u4 r hr]
            obtain ⟨v2, hstST, hv2pc, hv2_24, hwm0, hwm8, hregST, hmemST⟩ := hStoreTail u9 ep hu9pc
              (by rw [hu9, MachineState.getReg_setPC]; exact hu8_10)
              (by rw [hu9, MachineState.getReg_setPC]; exact hu8_11)
              (by rw [hu9, MachineState.getReg_setPC]; exact hu8_12)
              (by rw [hreg_s_u9 .x22 (by decide), hs6])
              (by rw [hreg_s_u9 .x24 (by decide), hs8])
              (by rw [hreg_s_u9 .x27 (by decide), hs11])
            refine ⟨v2, 5, 5, le_rfl, hstJ.trans hstST, hv2pc, hv2_24, hwm0, hwm8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have hmid_u9 : NodeAt u9 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch)) mid := by
                refine ⟨?_, ?_, ?_⟩
                · rw [hu9, MachineState.getMem_setPC, hmemRC2 _ (fun r hr => by
                    simp [hashBufRange] at hr; subst hr; right; rw [hsg_base, bv_ofNat_toNat_of_lt (by omega)]; omega),
                    hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSD]; exact hu5_mid.1
                · rw [hu9, MachineState.getMem_setPC, hmemRC2 _ (fun r hr => by
                    simp [hashBufRange] at hr; subst hr; right; rw [hsg_base, hsg_p8, bv_ofNat_toNat_of_lt (by omega)]; omega),
                    hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSD]; exact hu5_mid.2.1
                · rw [hu9, MachineState.getMem_setPC, hmemRC2 _ (fun r hr => by
                    simp [hashBufRange] at hr; subst hr; right; rw [hsg_base, hsg_p16, bv_ofNat_toNat_of_lt (by omega)]; omega),
                    hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSD]; exact hu5_mid.2.2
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
                hu9, MachineState.getMem_setPC,
                hmemRC2 a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact h0),
                hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSD,
                hmemSC a (fun r hr => by simp at hr; subst hr; exact h2),
                hmem_s_u4 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> assumption)]
            · dsimp only [ExecCost.add, htlSaveCSym.res, htlSaveDSym.res]; omega
            · dsimp only [ExecCost.add, htlSaveCSym.res, htlSaveDSym.res]; omega
            · dsimp only [ExecCost.add]; omega
            · dsimp only [ExecCost.add]; omega)
        have hbind2 := hfin2.bind (ideal₂ := fun e => pure (e, some mid)) (m₂ := 0)
          (P₂ := fun u e _ t res c0 => t = u ∧ res = (e, some mid) ∧ c0 = ExecCost.zero)
          (fun t e _ _ _ => SimRun.of_steps_val (e, some mid) (Steps.refl t))
        refine hbind2.conseq (by dsimp only [htlSaveCSym.res, htlSaveDSym.res]; omega) ?_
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
