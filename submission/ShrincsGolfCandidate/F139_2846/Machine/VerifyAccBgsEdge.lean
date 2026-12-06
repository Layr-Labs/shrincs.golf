import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLeaf

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsEdge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLeaf
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option maxErrors 12

abbrev guardOffset (r : Fin 12) := (guarded r).toNat
abbrev cap (r : Fin 12) (k : Nat) := rowCap r.val k
abbrev edgeBase (d : HMsgDecoded) (r : Fin 12) := roundHeader d r + 12#64
abbrev edgeHeader (d : HMsgDecoded) (r : Fin 12) (k idx : Nat) :=
  w0BgsEdge r.val (owner d r) k idx 0
abbrev mergeHeader (d : HMsgDecoded) (r : Fin 12) (k idx : Nat) :=
  w0BgsMerge r.val (owner d r) k (idx / 2)
abbrev flip (idx : Nat) : Bool := decide (idx % 2 ≠ 0)

def indexBits (idx : Nat) : Word := lo idx <<< 23
def levelBits (lvl : Nat) : Word := lo lvl <<< 20
def edgeSigAddr (r : Fin 12) (k : Fin 4) : Word :=
  WireSlots.chainAddr (nodeIndex r ⟨guardOffset r + k.val % 4, by
    have := k.isLt
    have h : guardOffset r ≤ 1 := by
      change (guarded r).toNat ≤ 1
      cases guarded r <;> decide
    omega⟩)

private theorem round_header_lt (d : HMsgDecoded) (r : Fin 12) :
    256 * r.val + 4096 * owner d r + 16 < 2 ^ 20 := by
  have hr := r.isLt
  have ho : owner d r < 256 := OccOwner.Owner.addr_lt (bgsOwner d r)
  omega

private theorem or_swap (a b c : Word) : (a ||| b) ||| c = (a ||| c) ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem or_reverse (a b c d : Word) :
    ((a ||| b) ||| c) ||| d = ((a ||| d) ||| c) ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem edge_word (d : HMsgDecoded) (r : Fin 12) (k : Fin 4) (idx : Nat) (hi : idx < 32) :
    (edgeBase d r ||| indexBits idx) ||| levelBits k.val = edgeHeader d r k.val idx := by
  have hr := r.isLt
  have hk := k.isLt
  have ho : owner d r < 256 := OccOwner.Owner.addr_lt (bgsOwner d r)
  have hh := round_header_lt d r
  change ((roundHeader d r + lo 12) ||| indexBits idx) ||| levelBits k.val = _
  rw [roundHeader, bv_ofNat_add, indexBits, levelBits]
  rw [or_swap]
  rw [bv_or_shift_eq_add (by omega) (by decide : 20 ≤ 64) (by omega),
    bv_or_shift_eq_add (by omega) (by decide : 23 ≤ 64) (by omega)]
  simp only [edgeHeader, w0BgsEdge,
    Nat.mod_eq_of_lt (by omega : r.val < 16), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (by omega : k.val < 8), Nat.mod_eq_of_lt hi]
  apply congrArg lo
  omega

private theorem merge_word (d : HMsgDecoded) (r : Fin 12) (k : Fin 4) (idx : Nat) (hi : idx < 16) :
    ((roundHeader d r ||| indexBits (idx / 2)) ||| levelBits k.val) ||| 16#64 =
      mergeHeader d r k.val idx := by
  have hr := r.isLt
  have hk := k.isLt
  have ho : owner d r < 256 := OccOwner.Owner.addr_lt (bgsOwner d r)
  have hh := round_header_lt d r
  have h16 : roundHeader d r ||| 16#64 = lo (256 * r.val + 4096 * owner d r + 16) := by
    have he : roundHeader d r = lo (r.val + 16 * owner d r) <<< 8 := by
      rw [shift_lo _ _ (by decide) (by omega), roundHeader]
      apply congrArg lo
      omega
    rw [he, BitVec.or_comm, bv_or_shift_eq_add (by decide : 16 < 2 ^ 8) (by decide) (by omega)]
    congr 1
    omega
  rw [or_reverse]
  rw [h16, indexBits, levelBits, bv_or_shift_eq_add (by omega) (by decide : 20 ≤ 64) (by omega),
    bv_or_shift_eq_add (by omega) (by decide : 23 ≤ 64) (by omega)]
  simp only [mergeHeader, w0BgsMerge,
    Nat.mod_eq_of_lt (by omega : r.val < 16), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (by omega : k.val < 8), Nat.mod_eq_of_lt (by omega : idx / 2 < 16)]
  apply congrArg lo
  omega

private theorem word32_index (idx : Nat) (hi : idx < 16) :
    BinOp.eval (.w .sll) (lo idx) 23#64 = indexBits idx := by
  interval_cases idx <;> decide

private theorem index_sibling (idx : Nat) (hi : idx < 16) :
    indexBits idx ^^^ 0x800000#64 = indexBits (idx ^^^ 1) ∧ idx ^^^ 1 < 16 := by
  interval_cases idx <;> decide

private theorem index_parent (idx : Nat) (hi : idx < 16) :
    lo idx >>> 1 = lo (idx / 2) ∧ BinOp.eval (.w .srl) (lo idx) 1#64 = lo (idx / 2) ∧
      (lo idx &&& 1#64) = (if flip idx then 1#64 else 0#64) := by
  interval_cases idx <;> decide

private theorem edge_hdr (d : HMsgDecoded) (r : Fin 12) (k : Fin 4) (idx j : Nat) (hj : j < 32) :
    header (edgeHeader d r k.val idx) 0x10000000#64 j =
      w0BgsEdge r.val (owner d r) k.val idx j := by
  change lo (2 ^ 28) * lo j + w0BgsEdge r.val (owner d r) k.val idx 0 = _
  rw [w0BgsEdge, ← BitVec.ofNat_mul, bv_ofNat_add, w0BgsEdge, Nat.mod_eq_of_lt hj]
  apply congrArg lo
  omega

theorem edge_ideal (d : HMsgDecoded) (r : Fin 12) (k : Fin 4) (idx st n : Nat)
    (hn : st + n ≤ 12) (node : NodeC) :
    VerifyBgsRound.chain (fun j => VerifyChainQuery.request
      (header (edgeHeader d r k.val idx) 0x10000000#64 j) (tree d)) st node n =
    VerifyBgsRound.chain (fun j x => reqBgsEdge r.val (owner d r) k.val idx j (tree d) x)
      st node n := by
  induction n generalizing st node with
  | zero => simp only [VerifyBgsRound.chain]
  | succ n ih =>
    simp only [VerifyBgsRound.chain, edge_hdr d r k idx st (by omega)]
    have he := funext (fun a : BitVec 256 => ih (st + 1) (by omega) (loNodeC a))
    rw [he]
    rfl

theorem edge_budget (d : HMsgDecoded) (r : Fin 12) (k : Fin 4) (idx n : Nat) (hn : n ≤ 12) :
    (edgeHeader d r k.val idx).toNat + (0x10000000#64 : Word).toNat * n < 2 ^ 60 := by
  have h₀ := Nat.mod_lt r.val (by decide : 0 < 16)
  have h₁ := Nat.mod_lt (owner d r) (by decide : 0 < 256)
  have h₂ := Nat.mod_lt k.val (by decide : 0 < 8)
  have h₃ := Nat.mod_lt idx (by decide : 0 < 32)
  simp only [edgeHeader, w0BgsEdge, BitVec.toNat_ofNat]
  change (_ % 2 ^ 64) + 268435456 * n < 2 ^ 60
  omega

private def spState : SymState := seed [(.x2, stack)]
shrincs_block readCapAddr := pathRun {} verifyImage 0x2038#64 5 0x2028#64 spState
shrincs_block firstArgs := pathRun {} verifyImage 0x290c#64 19 0x203c#64 spState
shrincs_block readDigitAddr := pathRun {} verifyImage 0x20b4#64 13 0x2084#64 spState
shrincs_block secondArgs := pathRun {} verifyImage 0x290c#64 17 0x20b8#64 spState
shrincs_block mergeArgs := symRunAux {} verify_block_20f8 0x20f8#64 17 spState

private def loadByte (s : MachineState) (dst src : Reg) : MachineState :=
  (s.setReg dst ((s.getByte (s.getReg src)).zeroExtend 64)).setPC (s.pc + 4#64)

private theorem load_byte_steps {s : MachineState} {dst src : Reg}
    (hf : fetch verifyImage s = some (.base (.LBU dst src 0#12)))
    (ha : accessValid (s.getReg src) 1 = true) : Steps verifyImage s 1 1 (loadByte s dst src) := by
  simpa only [loadByte, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using
    (Steps.of_lbu hf (by simpa only [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using ha))

private def capLoaded (s : MachineState) : MachineState := loadByte (readCapAddr.res.toState s) .x9 .x11
private def digitLoaded (s : MachineState) : MachineState := loadByte (readDigitAddr.res.toState s) .x14 .x22

private theorem sp_eq (s : MachineState) (pc : Word) (hp : s.pc = pc) (hsp : s.getReg .x2 = stack) :
    spState.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext j
  cases j <;> first | rfl | exact hsp.symm

private theorem widen_low (k : Fin 4) : (lo k.val <<< 32) >>> 32 = lo k.val := by
  fin_cases k <;> decide

private theorem level_word (k : Fin 4) : (lo k.val <<< 32) >>> 12 = levelBits k.val := by
  fin_cases k <;> decide

private theorem level_sub (k : Fin 4) : lo (k.val + 1) - 1#64 = lo k.val := by
  fin_cases k <;> decide

private theorem cap_value (s : MachineState) (r : Fin 12) (k : Fin 4) (hr : RodataAt verifyImage s) :
    (s.getByte (capAddr r + lo k.val)).zeroExtend 64 = lo (cap r k.val) := by
  have h0 := tables_at s hr (0xfdf3f8#64, 0x0808070009090807#64) (by simp [tables])
  have h1 := tables_at s hr (0xfdf400#64, 0x80a070808070004#64) (by simp [tables])
  have h2 := tables_at s hr (0xfdf408#64, 0x0c080400000c0a09#64) (by simp [tables])
  change s.getMem _ = _ at h0 h1 h2
  fin_cases r <;> fin_cases k <;>
    first
    | (change (extractByte (s.getMem 0xfdf3f8#64) _).zeroExtend 64 = _; rw [h0]; rfl)
    | (change (extractByte (s.getMem 0xfdf400#64) _).zeroExtend 64 = _; rw [h1]; rfl)
    | (change (extractByte (s.getMem 0xfdf408#64) _).zeroExtend 64 = _; rw [h2]; rfl)

structure Stage (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (k : Fin 4) (idx : Nat) : Prop where
  saved : Saved s
  capReg : s.getReg .x9 = lo (cap r k.val)
  indexShift : s.getReg .x21 = indexBits idx
  levelShift : s.getReg .x20 = levelBits k.val
  positionPtr : s.getReg .x19 = digest
  edgeReg : s.getReg .x26 = edgeBase d r
  sigIndex : s.getReg .x8 = lo ((k.val + 1) + guardOffset r) - 1#64
  index : s.getReg .x18 = lo idx
  count : s.getReg .x25 = lo (k.val + 1)
  roundSlot : s.getMem (stack + 32#64) = lo r.val
  sigSlot : s.getMem (stack + 48#64) = sigPtr r
  digitSlot : s.getMem (stack + 56#64) = digitPtr r
  edgeSlot : s.getMem (stack + 64#64) = edgeBase d r
  capSlot : s.getMem (stack + 72#64) = capAddr r
  mergeSlot : s.getMem (stack + 80#64) = roundHeader d r
  savedLevel : s.getMem (stack + 104#64) = lo k.val

private theorem first_prep (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (k : Fin 4)
    (idx : Nat) (cur : NodeC) (hi : idx < 16) (hs : Saved s)
    (hf : LevelRegs s d r (k.val + 1) idx cur) (hd : At s d) (hr : RodataAt verifyImage s) :
    let t := firstArgs.res.toState (capLoaded s)
    Steps verifyImage s 23 23 t ∧
      ChainArgs t 1 0x2084#64 (edgeHeader d r k.val idx) 0x10000000#64
        (tree d) 0 (cap r k.val) cur ∧ Stage t d r k idx ∧ t.getReg .x22 = lo k.val ∧ MemEqOutside bodyRanges s t := by
  have hp : s.pc = 0x2028#64 := by simpa [levelPC] using hf.pc
  have hk : s.getReg .x14 = lo k.val := hf.level.trans (level_sub k)
  have hcap : (s.getByte (s.getMem (stack + 72#64) +
      (s.getReg .x14 <<< 32 >>> 32))).zeroExtend 64 = lo (cap r k.val) := by
    rw [hf.capSlot, hk, widen_low, cap_value s r k hr]
  let u := capLoaded s
  have ha : accessValid ((readCapAddr.res.toState s).getReg .x11) 1 = true := by
    change accessValid (s.getMem (stack + 72#64) + (s.getReg .x14 <<< 32 >>> 32)) 1 = true
    rw [hf.capSlot, hk, widen_low]
    fin_cases r <;> fin_cases k <;> decide
  have hpre := (pathRun_sound {} verifyImage 0x2038#64 s 5 0x2028#64 spState
    readCapAddr.res readCapAddr (by simp [readCapAddr.res])).1
  rw [sp_eq s _ hp hs.sp] at hpre
  have hbyte : Steps verifyImage (readCapAddr.res.toState s) 1 1 u := load_byte_steps
    ((CodeAt.fetch_at codeAt_verify_block_2028 4 0x0005c483#32 (by decide) _ rfl).trans rfl) ha
  have he : u.getMem (stack + 88#64) = digest := hs.decoded
  have hobl : firstArgs.res.obligs u := by
    simp (config := {decide := true}) [Result.obligs, firstArgs.res, Oblig.all, Oblig.holds, E.eval,
      BinOp.eval, Addr.eval, show u.getMem 16641464#64 = digest from he]
  have hpost := (pathRun_sound {} verifyImage 0x290c#64 u 19 0x203c#64 spState
    firstArgs.res firstArgs ((Oblig.all_iff _ _).mp hobl)).1
  rw [sp_eq u 0x203c#64 rfl rfl] at hpost
  have hstep := (hpre.trans hbyte).trans hpost
  let t := firstArgs.res.toState u
  have hm : MemEqOutside bodyRanges s t := by
    intro a ha'
    exact result_frame bodyRanges [] firstArgs.res u rfl (by simp) a ha'
  have hidx : t.getReg .x21 = indexBits idx := by
    change BinOp.eval (.w .sll) (s.getReg .x18) 23#64 = _
    rw [hf.index, word32_index idx hi]
  have hlev : t.getReg .x20 = levelBits k.val := by
    change (s.getReg .x14 <<< 32 >>> 12) = _
    rw [hk, level_word]
  have hc : t.getReg .x9 = lo (cap r k.val) := hcap
  have hstop : t.getReg .x16 = lo (0 + cap r k.val) := by
    rw [Nat.zero_add]
    exact hcap
  have ht : t.getReg .x19 = digest := hs.decoded
  have hh : t.getReg .x26 = edgeBase d r := hf.edgeSlot
  refine ⟨hstep, ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, hstop, ⟨hf.cur0, hf.cur1, hf.cur2⟩⟩,
    ⟨hs.of_frame hm rfl, hc, hidx, hlev, ht, hh, hf.sigIndex, hf.index, hf.count,
      hf.roundSlot, hf.sigSlot, hf.digitSlot, hf.edgeSlot, hf.capSlot, hf.mergeSlot, hk⟩, ?_, hm⟩
  · change ((t.getReg .x26 ||| t.getReg .x21) ||| t.getReg .x20) = _
    rw [hh, hidx, hlev, edge_word d r k idx (by omega)]
  · change s.getMem (s.getMem (stack + 88#64)) = _
    rw [hs.decoded]
    exact hd.pos
  · change (s.getReg .x14 <<< 32 >>> 32) = _
    rw [hk, widen_low]

theorem Stage.of_chain {s t : MachineState} {d : HMsgDecoded} {r : Fin 12} {k : Fin 4} {idx : Nat}
    (h : Stage s d r k idx) (hm : MemEqOutside VerifyAccBgsChain.ranges s t)
    (hr : RegsPreserved VerifyAccBgsChain.clobbers s t) : Stage t d r k idx :=
  ⟨h.saved.of_frame (chain_frame hm) ((hr _ (by decide)).trans h.saved.sp),
    (hr _ (by decide)).trans h.capReg, (hr _ (by decide)).trans h.indexShift,
    (hr _ (by decide)).trans h.levelShift,
    (hr _ (by decide)).trans h.positionPtr, (hr _ (by decide)).trans h.edgeReg,
    (hr _ (by decide)).trans h.sigIndex, (hr _ (by decide)).trans h.index,
    (hr _ (by decide)).trans h.count,
    (hm _ (by decide)).trans h.roundSlot, (hm _ (by decide)).trans h.sigSlot,
    (hm _ (by decide)).trans h.digitSlot, (hm _ (by decide)).trans h.edgeSlot,
    (hm _ (by decide)).trans h.capSlot, (hm _ (by decide)).trans h.mergeSlot,
    (hm _ (by decide)).trans h.savedLevel⟩

private theorem slot_offset (r : Fin 12) (k : Fin 4) :
    sigPtr r + rv64_mulhu ((lo (k.val + 1 + guardOffset r) - 1#64) <<< 32) 0x1800000000#64 =
      edgeSigAddr r k := by fin_cases r <;> fin_cases k <;> decide

private theorem digit_offset (r : Fin 12) (k : Fin 4) :
    digitPtr r + lo k.val = VerifyAccBgsDecodeDigit.digitAddr r.val k.val := by
  fin_cases r <;> fin_cases k <;> decide

private theorem second_prep (s : MachineState) (d : HMsgDecoded) (sig : Sig) (r : Fin 12)
    (k : Fin 4) (idx : Nat) (cur : NodeC) (hi : idx < 16) (hk : k.val < depth r)
    (hp : s.pc = 0x2084#64) (h : Stage s d r k idx) (h22 : s.getReg .x22 = lo k.val)
    (hc : SlotAt s left cur) (hd : At s d) (hw : WireSlots.At s (Wire.sigParts sig)) :
    let t := secondArgs.res.toState (digitLoaded s)
    let n := digit d r k.val
    Steps verifyImage s 29 32 t ∧
      ChainArgs t 2 0x20f8#64 (edgeHeader d r k.val (idx ^^^ 1)) 0x10000000#64
        (tree d) (cap r k.val - n) n (edgeNode sig r k.val) ∧
      Stage t d r k idx ∧ t.getReg .x23 = (chainSlot cur).1 ∧
      t.getReg .x24 = (chainSlot cur).2.1 ∧ t.getReg .x27 = (chainSlot cur).2.2 ∧
      MemEqOutside bodyRanges s t := by
  dsimp only
  have hj : k.val < VerifyAccBgsDecodeModel.width (VerifyAccBgsDecodeModel.shape r.val) := by
    rw [width_eq]
    omega
  have hdigit := digit_byte s d r k.val hj (hd.round r)
  have hle := digit_le d r k.val hj
  have hb : cap r k.val ≤ 12 := cap_le r k.castSucc
  have hp0 : s.getMem (stack + 48#64) +
      rv64_mulhu (s.getReg .x8 <<< 32) (s.getMem (stack + 40#64)) = edgeSigAddr r k := by
    rw [h.sigSlot, h.sigIndex, h.saved.stride, slot_offset]
  have hp1 : s.getMem (stack + 56#64) + s.getReg .x22 =
      VerifyAccBgsDecodeDigit.digitAddr r.val k.val := by rw [h.digitSlot, h22, digit_offset]
  have hslot : SlotAt s (edgeSigAddr r k) (edgeNode sig r k.val) := hw.chains _
  let u := digitLoaded s
  have ha : accessValid ((readDigitAddr.res.toState s).getReg .x22) 1 = true := by
    change accessValid (s.getMem (stack + 56#64) + s.getReg .x22) 1 = true
    rw [hp1]
    fin_cases r <;> fin_cases k <;> decide
  have hpre := (pathRun_sound {} verifyImage 0x20b4#64 s 13 0x2084#64 spState
    readDigitAddr.res readDigitAddr (by simp [readDigitAddr.res])).1
  rw [sp_eq s _ hp h.saved.sp] at hpre
  have hbyte : Steps verifyImage (readDigitAddr.res.toState s) 1 1 u := load_byte_steps
    ((CodeAt.fetch_at codeAt_verify_block_2084 12 0x000b4703#32 (by decide) _ rfl).trans rfl) ha
  have he : u.getReg .x10 = edgeSigAddr r k := hp0
  have he' : u.getReg .x19 = digest := h.positionPtr
  have hobl : secondArgs.res.obligs u := by
    simp (config := {decide := true}) [Result.obligs, secondArgs.res, Oblig.all, Oblig.holds, E.eval,
      BinOp.eval, Addr.eval, he, he']
    all_goals fin_cases r <;> fin_cases k <;> decide
  have hpost := (pathRun_sound {} verifyImage 0x290c#64 u 17 0x20b8#64 spState
    secondArgs.res secondArgs ((Oblig.all_iff _ _).mp hobl)).1
  rw [sp_eq u 0x20b8#64 rfl rfl] at hpost
  have hstep := (hpre.trans hbyte).trans hpost
  let t := secondArgs.res.toState u
  have hm : MemEqOutside bodyRanges s t := by
    intro a ha'
    exact result_frame bodyRanges [] secondArgs.res u rfl (by simp) a ha'
  have hn : t.getReg .x15 = lo (cap r k.val - digit d r k.val) := by
    change s.getReg .x9 - (s.getByte
      (s.getMem (stack + 56#64) + s.getReg .x22)).zeroExtend 64 = _
    rw [h.capReg, hp1, hdigit, bv_ofNat_sub hle (hb.trans_lt (by decide))]
  have hHdr : t.getReg .x12 = edgeHeader d r k.val (idx ^^^ 1) := by
    change ((s.getReg .x26 ||| (s.getReg .x21 ^^^ 0x800000#64)) ||| s.getReg .x20) = _
    have hsib := index_sibling idx hi
    rw [h.edgeReg, h.indexShift, hsib.1, h.levelShift, edge_word d r k _ (by omega)]
  have hd' : t.getReg .x13 = tree d := by
    change s.getMem (s.getReg .x19) = _
    rw [h.positionPtr]
    exact hd.pos
  have hslot' : SlotAt t left (edgeNode sig r k.val) := by
    refine ⟨?_, ?_, ?_⟩
    · change s.getMem (s.getMem (stack + 48#64) +
        rv64_mulhu (s.getReg .x8 <<< 32) (s.getMem (stack + 40#64))) = _
      rw [hp0]
      exact hslot.1
    · change s.getMem ((s.getMem (stack + 48#64) +
        rv64_mulhu (s.getReg .x8 <<< 32) (s.getMem (stack + 40#64))) + 8#64) = _
      rw [hp0]
      exact hslot.2.1
    · change s.getMem ((s.getMem (stack + 48#64) +
        rv64_mulhu (s.getReg .x8 <<< 32) (s.getMem (stack + 40#64))) + 16#64) = _
      rw [hp0]
      exact hslot.2.2
  refine ⟨hstep, ⟨rfl, rfl, rfl, rfl, rfl, hHdr, hd', rfl, hn, ?_, hslot'⟩, ?_,
    hc.1, hc.2.1, hc.2.2, hm⟩
  · rw [Nat.sub_add_cancel hle]
    exact h.capReg
  · exact ⟨h.saved.of_frame hm rfl, h.capReg, h.indexShift, h.levelShift, h.positionPtr,
      h.edgeReg, h.sigIndex, h.index, h.count, h.roundSlot, h.sigSlot, h.digitSlot,
      h.edgeSlot, h.capSlot, h.mergeSlot, h.savedLevel⟩

structure AdvanceInput (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (k : Fin 4) (idx : Nat) : Prop where
  saved : Saved s
  parent : s.getReg .x9 = lo (idx / 2)
  count : s.getReg .x25 = lo (k.val + 1)
  sigIndex : s.getReg .x8 = lo (k.val + 1 + guardOffset r) - 1#64
  roundSlot : s.getMem (stack + 32#64) = lo r.val
  sigSlot : s.getMem (stack + 48#64) = sigPtr r
  digitSlot : s.getMem (stack + 56#64) = digitPtr r
  edgeSlot : s.getMem (stack + 64#64) = edgeBase d r
  capSlot : s.getMem (stack + 72#64) = capAddr r
  mergeSlot : s.getMem (stack + 80#64) = roundHeader d r
  savedLevel : s.getMem (stack + 104#64) = lo k.val

theorem AdvanceInput.of_merge {s t : MachineState} {d : HMsgDecoded} {r : Fin 12} {k : Fin 4} {idx : Nat}
    (h : AdvanceInput s d r k idx) (hm : MemEqOutside mergeRanges s t)
    (hr : RegsPreserved VerifyMergeChain.clobbers s t) : AdvanceInput t d r k idx :=
  ⟨h.saved.of_frame (merge_frame hm) ((hr _ (by decide)).trans h.saved.sp),
    (hr _ (by decide)).trans h.parent, (hr _ (by decide)).trans h.count,
    (hr _ (by decide)).trans h.sigIndex, (hm _ (by decide)).trans h.roundSlot,
    (hm _ (by decide)).trans h.sigSlot, (hm _ (by decide)).trans h.digitSlot,
    (hm _ (by decide)).trans h.edgeSlot, (hm _ (by decide)).trans h.capSlot,
    (hm _ (by decide)).trans h.mergeSlot, (hm _ (by decide)).trans h.savedLevel⟩

private theorem merge_prep (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (k : Fin 4)
    (idx : Nat) (a b : NodeC) (hi : idx < 16) (hp : s.pc = 0x20f8#64)
    (h : Stage s d r k idx)
    (h0 : s.getReg .x23 = (chainSlot a).1) (h1 : s.getReg .x24 = (chainSlot a).2.1)
    (h2 : s.getReg .x27 = (chainSlot a).2.2) (hb : SlotAt s right b) (hd : At s d) :
    let t := mergeArgs.res.toState s
    Steps verifyImage s 16 16 t ∧
      MergeArgs t 0x2138#64 (mergeHeader d r k.val idx) (tree d) a b (flip idx) ∧
      AdvanceInput t d r k idx ∧ MemEqOutside bodyRanges s t := by
  have he : mergeArgs.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, mergeArgs.res, Oblig.all, Oblig.holds,
      E.eval, Addr.eval, h.positionPtr]
  have hstep := (symRunAux_sound {} verifyImage s verify_block_20f8 0x20f8#64 17 spState
    mergeArgs.res mergeArgs codeAt_verify_block_20f8 ((Oblig.all_iff _ _).mp he)).1
  rw [sp_eq s _ hp h.saved.sp] at hstep
  have hp' := index_parent idx hi
  have hm := result_frame bodyRanges [] mergeArgs.res s rfl (by simp)
  refine ⟨hstep, ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ⟨h0, h1, h2⟩, hb⟩,
    ⟨h.saved.of_frame hm rfl, ?_, h.count, h.sigIndex, h.roundSlot, h.sigSlot, h.digitSlot,
      h.edgeSlot, h.capSlot, h.mergeSlot, h.savedLevel⟩, hm⟩
  · change ((s.getMem (stack + 80#64) |||
      BinOp.eval (.w .sll) (s.getReg .x18 >>> 1) 23#64) ||| s.getReg .x20) ||| 16#64 = _
    rw [h.mergeSlot, h.index, hp'.1, word32_index _ (by omega), h.levelShift, merge_word d r k idx hi]
  · change s.getMem (s.getReg .x19) = _
    rw [h.positionPtr]
    exact hd.pos
  · change s.getReg .x18 &&& 1#64 = _
    rw [h.index, hp'.2.2]
  · change BinOp.eval (.w .srl) (s.getReg .x18) 1#64 = _
    rw [h.index, hp'.2.1]

private def nextState (k : Fin 4) : SymState := seed [(.x2, stack), (.x25, lo (k.val + 1))]
shrincs_block next0 := pathRun {} verifyImage 0x2198#64 29 0x2138#64 (nextState 0)
shrincs_block next1 := pathRun {} verifyImage 0x2028#64 29 0x2138#64 (nextState 1)
shrincs_block next2 := pathRun {} verifyImage 0x2028#64 29 0x2138#64 (nextState 2)
shrincs_block next3 := pathRun {} verifyImage 0x2028#64 29 0x2138#64 (nextState 3)

private def nextResult (k : Fin 4) : Result := ![next0.res, next1.res, next2.res, next3.res] k

private theorem next_eq (k : Fin 4) :
    pathRun {} verifyImage (levelPC k.val) 29 0x2138#64 (nextState k) = some (nextResult k) := by
  fin_cases k
  · exact next0
  · exact next1
  · exact next2
  · exact next3

private theorem next_level (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (k : Fin 4)
    (idx : Nat) (a : BitVec 256) (hp : s.pc = 0x2138#64)
    (h : AdvanceInput s d r k idx) (ha : AnswerAt s a) :
    ∃ t n c, n ≤ 28 ∧ c ≤ 37 ∧ Steps verifyImage s n c t ∧ Saved t ∧
      LevelRegs t d r k.val (idx / 2) (loNodeC a) ∧ MemEqOutside bodyRanges s t := by
  let t := (nextResult k).toState s
  have he : (nextState k).toState s 0x2138#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext j
    cases j <;> first | rfl | exact h.saved.sp.symm | exact h.count.symm
  have hob : (nextResult k).st.obl = [] := by fin_cases k <;> rfl
  have hstep := (pathRun_sound {} verifyImage (levelPC k.val) s 29 0x2138#64 (nextState k)
    (nextResult k) (next_eq k) (by rw [hob]; simp)).1
  rw [he] at hstep
  have hm := result_frame bodyRanges [] (nextResult k) s (by fin_cases k <;> rfl) (by simp)
  have hlo : t.getReg .x27 = s.getMem 0x1180#64 := by fin_cases k <;> rfl
  have hhi : t.getReg .x23 =
      (digitWord (s.getMem 0x1190#64) (s.getMem 0x1198#64) <<< 56) |||
        (s.getMem 0x1188#64 &&& s.getMem (stack + 96#64)) := by fin_cases k <;> rfl
  have hbit : t.getReg .x24 = (s.getMem 0x1188#64 <<< 7 >>> 63) := by fin_cases k <;> rfl
  have hb : t.getReg .x8 = s.getReg .x8 + (-1#64) := by fin_cases k <;> rfl
  have hlev : t.getReg .x14 = s.getMem (stack + 104#64) + (-1#64) := by fin_cases k <;> rfl
  have hidx : t.getReg .x18 = s.getReg .x9 := by fin_cases k <;> rfl
  refine ⟨t, _, _, by fin_cases k <;> decide, by fin_cases k <;> decide, hstep,
    h.saved.of_frame hm (by fin_cases k <;> rfl),
    ⟨by fin_cases k <;> rfl, by fin_cases k <;> rfl, ?_, ?_, hidx.trans h.parent,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm⟩
  · rw [hlev, h.savedLevel, BitVec.sub_eq_add_neg]
  · rw [hb, h.sigIndex]
    have he (b : Bool) (k : Fin 4) :
        (lo (k.val + 1 + b.toNat) - 1#64) + (-1#64) = lo (k.val + b.toNat) - 1#64 := by
      cases b <;> fin_cases k <;> decide
    exact he (guarded r) k
  · fin_cases k <;> exact h.roundSlot
  · fin_cases k <;> exact h.sigSlot
  · fin_cases k <;> exact h.digitSlot
  · fin_cases k <;> exact h.edgeSlot
  · fin_cases k <;> exact h.capSlot
  · fin_cases k <;> exact h.mergeSlot
  · rw [hlo, ha.1, chainSlot_answer]
  · rw [hhi, h.saved.lowMask, ha.2.1, ha.2.2.1, ha.2.2.2, mask_word, chainSlot_answer, BitVec.or_comm]
  · rw [hbit, ha.2.1, chainSlot_answer]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsEdge
