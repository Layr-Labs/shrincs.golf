import ShrincsGolfCandidate.Match.Machine.TailLZ
import ShrincsGolfCandidate.Match.Machine.Rod

namespace ShrincsGolfCandidate.S2769.Machine.MtExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Verify-only copy of `MtExpand` with a table countdown (`t6` from 33 in steps of 11). 26-instruction PC-independent bitstream expander for all 4 weighted FTS tables (`r0`, `r1`, `r14`, `mt`). -/
def words : List (BitVec 32) := [
  0x00ffe337#32, 0x4f030313#32, 0x02100f93#32, 0x00100293#32, 0x008ffe93#32, 0xfff00e13#32, 0x0ff30f13#32, 0x0012f393#32, 0x0012d293#32, 0x00038863#32,
  0x02028a63#32, 0x001e0e13#32, 0xfe0e96e3#32, 0x01c30023#32, 0x00130313#32, 0xffe310e3#32, 0x00030023#32, 0x00130313#32, 0xff5f8f93#32, 0x000fce63#32,
  0xfc0f90e3#32, 0xb3010313#32, 0xfb9ff06f#32, 0x00013283#32, 0x00810113#32, 0xfb9ff06f#32]

private theorem wordOfBytes (s : MachineState) (a : Nat) (hal : a % 8 = 0)
    (hra : a + 8 < 2 ^ 64) (w : Word)
    (h : ∀ b < 8, s.getByte (BitVec.ofNat 64 (a + b)) = extractByte w b) :
    s.getMem (BitVec.ofNat 64 a) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let addr := BitVec.ofNat 64 a
  have ha : addr.toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have he := getByte_aligned_eq s addr (by rw [ha]; exact hal) 0 (k / 8) (by omega) (by rw [ha]; omega)
  rw [ha, Nat.mul_zero, Nat.zero_add, show (BitVec.ofNat 64 (8 * 0)) = 0#64 from rfl, BitVec.add_zero] at he
  have hh : extractByte (s.getMem addr) (k / 8) = extractByte w (k / 8) := he.symm.trans (h _ (by omega))
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) hh
  change (extractByte (s.getMem addr) (k / 8)).getLsbD (k % 8) =
    (extractByte w (k / 8)).getLsbD (k % 8) at eq
  rw [extractByte_getLsbD, extractByte_getLsbD, show (k / 8) * 8 + k % 8 = k by omega,
      decide_eq_true (show k % 8 < 8 by omega)] at eq
  simpa using eq

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private abbrev clob : List Reg := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31]
private abbrev Kept := RegsPreserved clob

private def initWords : List (BitVec 32) := (words.drop 0).take 4
shrincs_block initRun := symRun {} initWords 0x1000#64 5
private theorem initIndep : allPcIndep initWords = true := rfl
private theorem initPres : regFilePreserved clob initRun.res.st.regs = true := rfl
private theorem initMem : initRun.res.st.mem = [] := rfl

private def nextTabWords : List (BitVec 32) := (words.drop 4).take 3
shrincs_block nextTabRun := symRun {} nextTabWords 0x1000#64 4
private theorem nextTabIndep : allPcIndep nextTabWords = true := rfl
private theorem nextTabPres : regFilePreserved clob nextTabRun.res.st.regs = true := rfl
private theorem nextTabMem : nextTabRun.res.st.mem = [] := rfl

private def loop0Words : List (BitVec 32) := (words.drop 7).take 3
private def loop1Words : List (BitVec 32) := (words.drop 10).take 1
private def loopIncWords : List (BitVec 32) := (words.drop 11).take 2
shrincs_block loop0Run := symRun {} loop0Words 0x1000#64 4
shrincs_block loop1Run := symRun {} loop1Words 0x1000#64 2
shrincs_block loopIncRun := symRun {} loopIncWords 0x1000#64 3
private theorem loop0Indep : allPcIndep loop0Words = true := rfl
private theorem loop1Indep : allPcIndep loop1Words = true := rfl
private theorem loopIncIndep : allPcIndep loopIncWords = true := rfl
private theorem loop0Pres : regFilePreserved clob loop0Run.res.st.regs = true := rfl
private theorem loop1Pres : regFilePreserved clob loop1Run.res.st.regs = true := rfl
private theorem loopIncPres : regFilePreserved clob loopIncRun.res.st.regs = true := rfl
private theorem loop0Mem : loop0Run.res.st.mem = [] := rfl
private theorem loop1Mem : loop1Run.res.st.mem = [] := rfl
private theorem loopIncMem : loopIncRun.res.st.mem = [] := rfl

private def relTailWords : List (BitVec 32) := (words.drop 24).take 2
shrincs_block relTailRun := symRun {} relTailWords 0x1000#64 3
private theorem relTailIndep : allPcIndep relTailWords = true := rfl
private theorem relTailPres : regFilePreserved clob relTailRun.res.st.regs = true := rfl
private theorem relTailMem : relTailRun.res.st.mem = [] := rfl

private def emitTailWords : List (BitVec 32) := (words.drop 14).take 2
shrincs_block emitTailRun := symRun {} emitTailWords 0x1000#64 3
private theorem emitTailIndep : allPcIndep emitTailWords = true := rfl
private theorem emitTailPres : regFilePreserved clob emitTailRun.res.st.regs = true := rfl
private theorem emitTailMem : emitTailRun.res.st.mem = [] := rfl

private def endDoneWords : List (BitVec 32) := (words.drop 17).take 3
private def endNextWords : List (BitVec 32) := (words.drop 20).take 1
private def endMtWords : List (BitVec 32) := (words.drop 21).take 2
shrincs_block endDoneRun := symRun {} endDoneWords 0x1000#64 4
shrincs_block endNextRun := symRun {} endNextWords 0x1000#64 2
shrincs_block endMtRun := symRun {} endMtWords 0x1000#64 3
private theorem endDoneIndep : allPcIndep endDoneWords = true := rfl
private theorem endNextIndep : allPcIndep endNextWords = true := rfl
private theorem endMtIndep : allPcIndep endMtWords = true := rfl
private theorem endDonePres : regFilePreserved clob endDoneRun.res.st.regs = true := rfl
private theorem endNextPres : regFilePreserved clob endNextRun.res.st.regs = true := rfl
private theorem endMtPres : regFilePreserved clob endMtRun.res.st.regs = true := rfl
private theorem endDoneMem : endDoneRun.res.st.mem = [] := rfl
private theorem endNextMem : endNextRun.res.st.mem = [] := rfl
private theorem endMtMem : endMtRun.res.st.mem = [] := rfl

private def src (k : Nat) : Word := BitVec.ofNat 64 (0xfffdc8 + 8 * k)
private def entry (k : Nat) : Word := bytesToWordLE ((mtPacked.drop (8 * k)).take 8)

private def tabBase : Nat → Nat
  | 0 => 0xffe4f0
  | 1 => 0xffe5f0
  | 2 => 0xffe6f0
  | _ => 0xfff970

private def tabBytes : Nat → List Byte
  | 0 => r0Bytes
  | 1 => r1Bytes
  | 2 => r14Bytes
  | _ => mtBytes

private def pos (tab i : Nat) : Word := BitVec.ofNat 64 (tabBase tab + i)
private def label (tab i : Nat) : Byte := (tabBytes tab).getD i 0#8

private inductive Phase | nextTab | loopBit | reload | emit | endTab | done
  deriving DecidableEq
open Phase

private structure Row where
  phase : Phase
  tab : Nat
  i : Nat
  k : Nat
  a : Word
  v : Word
  deriving DecidableEq

private def pcOf (R : Word) : Phase → Word
  | nextTab => R + 16#64
  | loopBit => R + 28#64
  | reload => R + 92#64
  | emit => R + 52#64
  | endTab => R + 64#64
  | done => R + 104#64

private def Row.cost (r : Row) : Nat := match r.phase with
  | nextTab => 3
  | loopBit => if (r.a &&& 1#64) == 0#64 then 3 else if (r.a >>> 1) == 0#64 then 4 else 6
  | reload => 3
  | emit => 3
  | endTab => if r.tab == 3 then 4 else if r.tab == 2 then 7 else 5
  | done => 0

private def Row.next (r : Row) : Row := match r.phase with
  | nextTab => ⟨loopBit, r.tab, 0, r.k, r.a, -1#64⟩
  | loopBit =>
      let a' := r.a >>> 1
      if (r.a &&& 1#64) == 0#64 then ⟨emit, r.tab, r.i, r.k, a', r.v⟩
      else if a' == 0#64 then ⟨reload, r.tab, r.i, r.k, a', r.v⟩
      else ⟨if r.tab ≠ 2 then emit else loopBit, r.tab, r.i, r.k, a', r.v + 1#64⟩
  | reload => ⟨loopBit, r.tab, r.i, r.k + 1, entry r.k, r.v⟩
  | emit => ⟨if r.i + 1 < 255 then loopBit else endTab, r.tab, r.i + 1, r.k, r.a, r.v⟩
  | endTab => ⟨if r.tab == 3 then done else nextTab, r.tab + 1, 0, r.k, r.a, r.v⟩
  | done => r

private def good (r : Row) : Bool := match r.phase with
  | nextTab => decide (r.tab < 4 ∧ r.i = 0)
  | loopBit => decide (r.tab < 4 ∧ r.i < 255)
  | reload => decide (r.tab < 4 ∧ r.i < 255 ∧ r.k < 19)
  | emit => decide (r.tab < 4 ∧ r.i < 255) && (r.v.truncate 8 == label r.tab r.i)
  | endTab => decide (r.tab < 4 ∧ r.i = 255 ∧ (r.tab = 2 → r.k = 15)) && (0#8 == label r.tab 255)
  | done => false

private def check (goal : Row) : Nat → Row → Nat → Bool
  | 0, r, c => decide (r = goal ∧ c = 0)
  | n + 1, r, c => good r && decide (r.cost ≤ c) && check goal n r.next (c - r.cost)

private def rStart : Row := ⟨nextTab, 0, 0, 0, 1#64, 0#64⟩
private def rTab1 : Row := ⟨nextTab, 1, 0, 5, 1921540259266374293#64, 172#64⟩
private def rTab2 : Row := ⟨nextTab, 2, 0, 9, 182545776594161937#64, 166#64⟩
private def rTab3 : Row := ⟨nextTab, 3, 0, 15, 154687013921#64, 142#64⟩
private def rDone : Row := ⟨done, 4, 0, 19, 1#64, 46#64⟩

set_option maxHeartbeats 1200000 in
private theorem rec0 : check rTab1 522 rStart 2092 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem rec1 : check rTab2 520 rTab1 2067 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem rec2 : check rTab3 667 rTab2 2440 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem rec3 : check rDone 520 rTab3 1706 = true := by decide +kernel

private def Outside (s t : MachineState) : Prop :=
  ∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
    t.getMem a = s.getMem a

private def MemInv (s : MachineState) (tab i : Nat) : Prop :=
  (∀ k < 19, s.getMem (src k) = entry k) ∧
  (∀ t < tab, ∀ j < 256, s.getByte (pos t j) = label t j) ∧
  (∀ j < i, s.getByte (pos tab j) = label tab j)

private structure Inv (R : Word) (r : Row) (s : MachineState) : Prop where
  pc : s.pc = pcOf R r.phase
  sp : s.getReg .x2 = src r.k
  ptr : r.phase ≠ done → s.getReg .x6 = pos r.tab r.i
  val : r.phase ≠ nextTab → s.getReg .x28 = r.v
  limit : (r.phase = loopBit ∨ r.phase = reload ∨ r.phase = emit) → s.getReg .x30 = pos r.tab 255
  tleft : r.phase ≠ done → s.getReg .x31 = BitVec.ofNat 64 (11 * (3 - r.tab))
  bits : s.getReg .x5 = r.a
  mem : MemInv s r.tab r.i
  mode : (r.phase = loopBit ∨ r.phase = reload ∨ r.phase = emit) → s.getReg .x29 = (if r.tab = 2 then 8#64 else 0#64)

private theorem same {s t : MachineState} {tab i : Nat} (h : MemInv s tab i)
    (e : ∀ a, t.getMem a = s.getMem a) : MemInv t tab i :=
  ⟨fun k hk => (e _).trans (h.1 k hk),
   fun t' ht' j hj => by unfold MachineState.getByte; rw [e]; exact h.2.1 t' ht' j hj,
   fun j hj => by unfold MachineState.getByte; rw [e]; exact h.2.2 j hj⟩

private theorem pos_toNat {tab i : Nat} (ht : tab < 4) (hi : i < 256) :
    (pos tab i).toNat = tabBase tab + i := by
  have hb : tabBase tab < 0x1000000 := by
    rcases (show tab = 0 ∨ tab = 1 ∨ tab = 2 ∨ tab = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  exact bv_ofNat_toNat_of_lt (by omega)

private theorem pos_range {tab i : Nat} (ht : tab < 4) (hi : i < 256) :
    (0xffe4f0 ≤ tabBase tab + i ∧ tabBase tab + i < 0xffe7f0) ∨
    (0xfff970 ≤ tabBase tab + i ∧ tabBase tab + i < 0xfffa70) := by
  rcases (show tab = 0 ∨ tab = 1 ∨ tab = 2 ∨ tab = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [tabBase] <;> omega

private theorem pos_ne_of_tab {t1 t2 i1 i2 : Nat} (h1 : t1 < 4) (h2 : t2 < 4) (hi1 : i1 < 256) (hi2 : i2 < 256)
    (hne : t1 ≠ t2) : pos t1 i1 ≠ pos t2 i2 := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [pos_toNat h1 hi1, pos_toNat h2 hi2] at h
  rcases (show t1 = 0 ∨ t1 = 1 ∨ t1 = 2 ∨ t1 = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show t2 = 0 ∨ t2 = 1 ∨ t2 = 2 ∨ t2 = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [tabBase] at h <;> omega

private theorem write_byte {s : MachineState} {tab i : Nat} (h : MemInv s tab i) (ht : tab < 4) (hi : i < 256) :
    let t := s.setByte (pos tab i) (label tab i)
    Outside s t ∧ MemInv t tab (i + 1) := by
  intro t
  have hnat := pos_toNat ht hi
  have hrng := pos_range ht hi
  have diff : Outside s t := by
    intro a ha
    rw [getMem_setByte_ne]
    intro eq; rw [eq, alignToDword_toNat, hnat] at ha
    rcases hrng with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega
  refine ⟨diff, fun k hk => (diff _ (.inr (.inr (by unfold src; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))).trans (h.1 k hk),
    fun t' ht' j hj => ?_, fun j hj => ?_⟩
  · rw [getByte_setByte_ne _ _ _ _ (pos_ne_of_tab (by omega) ht hj hi (by omega))]
    exact h.2.1 t' ht' j hj
  · by_cases he : j = i
    · subst j; exact getByte_setByte_eq _ _ _
    · have ne : pos tab j ≠ pos tab i := by
        intro q; have r := congrArg BitVec.toNat q
        rw [pos_toNat ht (by omega), hnat] at r; omega
      rw [getByte_setByte_ne _ _ _ _ ne]; exact h.2.2 j (by omega)

private theorem memInv_nextTab {s : MachineState} {tab : Nat} (h : MemInv s tab 256) :
    MemInv s (tab + 1) 0 :=
  ⟨h.1, fun t' ht' j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
    · exact h.2.1 t' hlt j hj
    · exact h.2.2 j hj,
   fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

private theorem short_label_mode (tab : Nat) (ht : tab < 4) :
    (BitVec.ofNat 64 (11 * (3 - tab))) &&& 8#64 = (if tab = 2 then 8#64 else 0#64) := by
  rcases (show tab = 0 ∨ tab = 1 ∨ tab = 2 ∨ tab = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem one {image : Image} {R : Word} (hc : CodeAt image R words)
    (r : Row) (s : MachineState) (h : Inv R r s) (g : good r = true) :
    ∃ t, Steps image s r.cost r.cost t ∧ Inv R r.next t ∧ Outside s t ∧ Kept s t := by
  rcases r with ⟨p, tab, i, k, a, v⟩
  cases p with
  | nextTab =>
    simp only [good, decide_eq_true_eq] at g
    obtain ⟨ht, hi⟩ := g
    subst hi
    have st := symRun_reloc nextTabRun nextTabIndep (CodeAt.sub hc 4 3 (by decide)) s h.pc trivial
    let t := nextTabRun.res.st.toState s (nextTabRun.res.pc.eval s + ((R + 16#64) - 0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := SymState.memEq_of_nil nextTabMem s t.pc
    have reg : Kept s t := SymState.regsPreserved nextTabPres s t.pc
    have kp : RegsPreserved [.x28, .x29, .x30] s t := SymState.regsPreserved (by decide) s t.pc
    refine ⟨t, st, ⟨?_, (kp .x2 (by decide)).trans h.sp, fun _ => (kp .x6 (by decide)).trans (h.ptr (by simp)),
      ?_, ?_, fun _ => (kp .x31 (by decide)).trans (h.tleft (by simp)),
      (kp .x5 (by decide)).trans h.bits, same h.mem mem, ?_⟩, fun x _ => mem x, reg⟩
    · change nextTabRun.res.pc.eval s + ((R + 16#64) - 0x1000#64) = R + 28#64
      simp only [nextTabRun.res, E.eval]; bv_omega
    · intro _
      rfl
    · intro _
      change s.getReg .x6 + 255#64 = pos tab 255
      rw [h.ptr (by simp)]
      unfold pos
      rw [show (255#64 : Word) = BitVec.ofNat 64 255 from rfl, bv_ofNat_add]
      simp
    · intro _
      change s.getReg .x31 &&& 8#64 = _
      rw [h.tleft (by simp)]
      exact short_label_mode tab ht
  | loopBit =>
    simp only [good, decide_eq_true_eq] at g
    obtain ⟨ht, hi⟩ := g
    have st0 := symRun_reloc loop0Run loop0Indep (CodeAt.sub hc 7 3 (by decide)) s h.pc trivial
    let u0 := loop0Run.res.st.toState s (loop0Run.res.pc.eval s + ((R + 28#64) - 0x1000#64))
    have mem0 : ∀ x, u0.getMem x = s.getMem x := SymState.memEq_of_nil loop0Mem s u0.pc
    have reg0 : Kept s u0 := SymState.regsPreserved loop0Pres s u0.pc
    have kp0 : RegsPreserved [.x5, .x7] s u0 := SymState.regsPreserved (by decide) s u0.pc
    have u0_5 : u0.getReg .x5 = a >>> 1 := by change s.getReg .x5 >>> 1 = a >>> 1; rw [h.bits]
    have hm := h.mode (.inl rfl)
    by_cases h0 : (a &&& 1#64) == 0#64
    · simp only [Row.cost, Row.next, h0, ↓reduceIte]
      refine ⟨u0, st0, ⟨?_, (kp0 .x2 (by decide)).trans h.sp, fun _ => (kp0 .x6 (by decide)).trans (h.ptr (by simp)),
        fun _ => (kp0 .x28 (by decide)).trans (h.val (by simp)),
        fun _ => (kp0 .x30 (by decide)).trans (h.limit (.inl rfl)),
        fun _ => (kp0 .x31 (by decide)).trans (h.tleft (by simp)),
        u0_5, same h.mem mem0, fun _ => (kp0 .x29 (by decide)).trans hm⟩, fun x _ => mem0 x, reg0⟩
      change (if ((s.getReg .x5 &&& 1#64) == 0#64) = true then 0x1018#64 else 0x100c#64) + ((R + 28#64) - 0x1000#64) = R + 52#64
      rw [h.bits, h0, if_pos rfl]; bv_omega
    · have u0_pc : u0.pc = R + 40#64 := by
        change (if ((s.getReg .x5 &&& 1#64) == 0#64) = true then 0x1018#64 else 0x100c#64) + ((R + 28#64) - 0x1000#64) = R + 40#64
        rw [h.bits, if_neg h0]; bv_omega
      have st1 := symRun_reloc loop1Run loop1Indep (CodeAt.sub hc 10 1 (by decide)) u0 u0_pc trivial
      let u1 := loop1Run.res.st.toState u0 (loop1Run.res.pc.eval u0 + ((R + 40#64) - 0x1000#64))
      have mem1 : ∀ x, u1.getMem x = s.getMem x := fun x => (SymState.memEq_of_nil loop1Mem u0 u1.pc x).trans (mem0 x)
      have reg1 : Kept s u1 := reg0.trans (SymState.regsPreserved loop1Pres u0 u1.pc) (fun _ hx => hx) (fun _ hx => hx)
      have kp1 : RegsPreserved [] u0 u1 := SymState.regsPreserved (by decide) u0 u1.pc
      by_cases h1 : (a >>> 1) == 0#64
      · simp only [Row.cost, Row.next, h0, h1, ↓reduceIte, Bool.false_eq_true]
        refine ⟨u1, st0.trans st1, ⟨?_, (kp1 .x2 (by decide)).trans ((kp0 .x2 (by decide)).trans h.sp),
          fun _ => (kp1 .x6 (by decide)).trans ((kp0 .x6 (by decide)).trans (h.ptr (by simp))),
          fun _ => (kp1 .x28 (by decide)).trans ((kp0 .x28 (by decide)).trans (h.val (by simp))),
          fun _ => (kp1 .x30 (by decide)).trans ((kp0 .x30 (by decide)).trans (h.limit (.inl rfl))),
          fun _ => (kp1 .x31 (by decide)).trans ((kp0 .x31 (by decide)).trans (h.tleft (by simp))),
          (kp1 .x5 (by decide)).trans u0_5, same h.mem mem1,
          fun _ => (kp1 .x29 (by decide)).trans ((kp0 .x29 (by decide)).trans hm)⟩, fun x _ => mem1 x, reg1⟩
        change (if (u0.getReg .x5 == 0#64) = true then 0x1034#64 else 0x1004#64) + ((R + 40#64) - 0x1000#64) = R + 92#64
        rw [u0_5, h1, if_pos rfl]; bv_omega
      · have u1_pc : u1.pc = R + 44#64 := by
          change (if (u0.getReg .x5 == 0#64) = true then 0x1034#64 else 0x1004#64) + ((R + 40#64) - 0x1000#64) = R + 44#64
          rw [u0_5, if_neg h1]; bv_omega
        have st2 := symRun_reloc loopIncRun loopIncIndep (CodeAt.sub hc 11 2 (by decide)) u1 u1_pc trivial
        let t := loopIncRun.res.st.toState u1 (loopIncRun.res.pc.eval u1 + ((R + 44#64) - 0x1000#64))
        have mem2 : ∀ x, t.getMem x = s.getMem x := fun x => (SymState.memEq_of_nil loopIncMem u1 t.pc x).trans (mem1 x)
        have reg2 : Kept s t := reg1.trans (SymState.regsPreserved loopIncPres u1 t.pc) (fun _ hx => hx) (fun _ hx => hx)
        have kp2 : RegsPreserved [.x28] u1 t := SymState.regsPreserved (by decide) u1 t.pc
        have h0' : ((a &&& 1#64) == 0#64) = false := Bool.eq_false_iff.mpr h0
        have h1' : ((a >>> 1) == 0#64) = false := Bool.eq_false_iff.mpr h1
        have u1_31 : u1.getReg .x31 = BitVec.ofNat 64 (11 * (3 - tab)) :=
          (kp1 .x31 (by decide)).trans ((kp0 .x31 (by decide)).trans (h.tleft (by simp)))
        have u1Mode := (kp1 .x29 (by decide)).trans ((kp0 .x29 (by decide)).trans hm)
        simp only [Row.cost, Row.next, h0', h1', Bool.false_eq_true, ↓reduceIte]
        have hv : t.getReg .x28 = v + 1#64 := by
          change u1.getReg .x28 + 1#64 = v + 1#64
          rw [kp1 .x28 (by decide), kp0 .x28 (by decide), h.val (by simp)]
        refine ⟨t, (st0.trans st1).trans st2, ⟨?_,
          (kp2 .x2 (by decide)).trans ((kp1 .x2 (by decide)).trans ((kp0 .x2 (by decide)).trans h.sp)),
          fun _ => (kp2 .x6 (by decide)).trans ((kp1 .x6 (by decide)).trans ((kp0 .x6 (by decide)).trans (h.ptr (by simp)))),
          fun _ => hv,
          fun _ => (kp2 .x30 (by decide)).trans ((kp1 .x30 (by decide)).trans ((kp0 .x30 (by decide)).trans (h.limit (.inl rfl)))),
          fun _ => (kp2 .x31 (by decide)).trans u1_31,
          (kp2 .x5 (by decide)).trans ((kp1 .x5 (by decide)).trans u0_5), same h.mem mem2, fun _ => (kp2 .x29 (by decide)).trans u1Mode⟩, fun x _ => mem2 x, reg2⟩
        · change loopIncRun.res.pc.eval u1 + ((R + 44#64) - 0x1000#64) =
            pcOf R (if tab ≠ 2 then emit else loopBit)
          by_cases ht2 : tab = 2 <;> simp [loopIncRun.res, E.eval, CmpOp.eval, BinOp.eval, u1Mode, ht2, pcOf] <;> bv_omega
  | reload =>
    simp only [good, decide_eq_true_eq] at g
    obtain ⟨ht, hi, hk⟩ := g
    obtain ⟨u, hu, up, u5, ur, um⟩ := ld_step (A := 0xfffdc8 + 8 * k) (by decide)
      (show fetch image s = some (.base (.LD .x5 .x2 0#12)) by
        rw [CodeAt.fetch_at hc 23 0x00013283#32 rfl s h.pc]; rfl) h.sp (by omega) (by omega)
    have ue : u.getReg .x5 = entry k := u5.trans (h.mem.1 k hk)
    have u2 : u.getReg .x2 = src k := (ur .x2 (by decide)).trans h.sp
    have urK : Kept s u := fun z hz => ur z (fun eq => hz (by rw [eq]; decide))
    have st := symRun_reloc relTailRun relTailIndep (CodeAt.sub hc 24 2 (by decide)) u
      (by rw [up, h.pc]; change R + 92#64 + 4#64 = R + 96#64; bv_omega) trivial
    let t := relTailRun.res.st.toState u (relTailRun.res.pc.eval u + ((R + 96#64) - 0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := fun x => (SymState.memEq_of_nil relTailMem u t.pc x).trans (um x)
    have kp : RegsPreserved [.x2] u t := SymState.regsPreserved (by decide) u t.pc
    have reg : Kept s t := urK.trans (SymState.regsPreserved relTailPres u t.pc) (fun _ hx => hx) (fun _ hx => hx)
    refine ⟨t, hu.trans st, ⟨?_, ?_, fun _ => (kp .x6 (by decide)).trans ((ur .x6 (by decide)).trans (h.ptr (by simp))),
      fun _ => (kp .x28 (by decide)).trans ((ur .x28 (by decide)).trans (h.val (by simp))),
      fun _ => (kp .x30 (by decide)).trans ((ur .x30 (by decide)).trans (h.limit (.inr (.inl rfl)))),
      fun _ => (kp .x31 (by decide)).trans ((ur .x31 (by decide)).trans (h.tleft (by simp))),
      (kp .x5 (by decide)).trans ue, same h.mem mem,
      fun _ => (kp .x29 (by decide)).trans ((ur .x29 (by decide)).trans (h.mode (.inr (.inl rfl))))⟩, fun x _ => mem x, reg⟩
    · change relTailRun.res.pc.eval u + ((R + 96#64) - 0x1000#64) = R + 28#64
      simp only [relTailRun.res, E.eval]; bv_omega
    · change u.getReg .x2 + 8#64 = src (k + 1)
      rw [u2]; unfold src; rw [show 8#64 = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  | emit =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g
    obtain ⟨⟨ht, hi⟩, hlab⟩ := g
    have hf : fetch image s = some (.base (.SB .x6 .x28 0#12)) := by
      rw [CodeAt.fetch_at hc 13 0x01c30023#32 rfl s h.pc]; rfl
    have h6 := h.ptr (by simp)
    have h28 := h.val (by simp)
    have hi256 : i < 256 := by omega
    have haddr : s.getReg .x6 + signExtend12 0#12 = pos tab i := by
      rw [h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hv : accessValid (s.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [haddr]; apply accessValid_of_nat
      · rw [pos_toNat ht hi256]; have := pos_range ht hi256; unfold MEMORY_BYTES; rcases this with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · exact Nat.mod_one _
    have hs := Steps.of_sb hf hv
    rw [haddr, h28, hlab] at hs
    let u := (s.setByte (pos tab i) (label tab i)).setPC (s.pc + 4#64)
    obtain ⟨outU, memU⟩ := write_byte h.mem ht hi256
    have st := symRun_reloc emitTailRun emitTailIndep (CodeAt.sub hc 14 2 (by decide)) u
      (by change s.pc + 4#64 = R + 56#64; rw [h.pc]; change R + 52#64 + 4#64 = R + 56#64; bv_omega) trivial
    let t := emitTailRun.res.st.toState u (emitTailRun.res.pc.eval u + ((R + 56#64) - 0x1000#64))
    have memT : ∀ x, t.getMem x = u.getMem x := SymState.memEq_of_nil emitTailMem u t.pc
    have kp : RegsPreserved [.x6] u t := SymState.regsPreserved (by decide) u t.pc
    have reg : Kept s t := SymState.regsPreserved emitTailPres u t.pc
    have u6 : u.getReg .x6 = pos tab i := h6
    have u30 : u.getReg .x30 = pos tab 255 := h.limit (.inr (.inr rfl))
    have h6' : u.getReg .x6 + 1#64 = pos tab (i + 1) := by
      rw [u6]; unfold pos; rw [show 1#64 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
    have hcond : ((u.getReg .x6 + 1#64 != u.getReg .x30) = true) ↔ i + 1 < 255 := by
      rw [h6', u30]
      simp only [bne_iff_ne, ne_eq]
      constructor
      · intro hne
        by_contra hge
        apply hne
        rw [show i + 1 = 255 by omega]
      · intro hlt heq
        have hn := congrArg BitVec.toNat heq
        rw [pos_toNat ht (by omega), pos_toNat ht (by decide)] at hn
        omega
    refine ⟨t, hs.trans st, ⟨?_, (kp .x2 (by decide)).trans h.sp, fun _ => h6', fun _ => (kp .x28 (by decide)).trans h28,
      fun _ => (kp .x30 (by decide)).trans u30, fun _ => (kp .x31 (by decide)).trans (h.tleft (by simp)), (kp .x5 (by decide)).trans h.bits,
      same memU memT, fun _ => (kp .x29 (by decide)).trans (h.mode (.inr (.inr rfl)))⟩, fun x hx => (memT x).trans (outU x hx), reg⟩
    change (if (u.getReg .x6 + 1#64 != u.getReg .x30) = true then 0x0fe4#64 else 0x1008#64) + ((R + 56#64) - 0x1000#64) =
      pcOf R (if i + 1 < 255 then loopBit else endTab)
    by_cases hlt : i + 1 < 255
    · rw [if_pos (hcond.mpr hlt), if_pos hlt]; change 0x0fe4#64 + ((R + 56#64) - 0x1000#64) = R + 28#64; bv_omega
    · rw [if_neg (mt hcond.mp hlt), if_neg hlt]; change 0x1008#64 + ((R + 56#64) - 0x1000#64) = R + 64#64; bv_omega
  | endTab =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g
    obtain ⟨⟨ht, hi, hk⟩, hlab⟩ := g
    subst hi
    have hf : fetch image s = some (.base (.SB .x6 .x0 0#12)) := by
      rw [CodeAt.fetch_at hc 16 0x00030023#32 rfl s h.pc]; rfl
    have h6 := h.ptr (by simp)
    have haddr : s.getReg .x6 + signExtend12 0#12 = pos tab 255 := by
      rw [h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hv : accessValid (s.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [haddr]; apply accessValid_of_nat
      · rw [pos_toNat (i := 255) ht (by decide)]; have := pos_range (i := 255) ht (by decide); unfold MEMORY_BYTES; rcases this with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · exact Nat.mod_one _
    have hs := Steps.of_sb hf hv
    have hz : (s.getReg .x0).truncate 8 = label tab 255 := hlab
    rw [haddr, hz] at hs
    let u := (s.setByte (pos tab 255) (label tab 255)).setPC (s.pc + 4#64)
    obtain ⟨outU, memU⟩ := write_byte (i := 255) h.mem ht (by decide)
    have memU' : MemInv u (tab + 1) 0 := memInv_nextTab memU
    have u6 : u.getReg .x6 = pos tab 255 := h6
    have u31 : u.getReg .x31 = BitVec.ofNat 64 (11 * (3 - tab)) := h.tleft (by simp)
    have upc : u.pc = R + 68#64 := by change s.pc + 4#64 = R + 68#64; rw [h.pc]; change R + 64#64 + 4#64 = R + 68#64; bv_omega
    have stD := symRun_reloc endDoneRun endDoneIndep (CodeAt.sub hc 17 3 (by decide)) u upc trivial
    let u1 := endDoneRun.res.st.toState u (endDoneRun.res.pc.eval u + ((R + 68#64) - 0x1000#64))
    have mem1 : ∀ x, u1.getMem x = u.getMem x := SymState.memEq_of_nil endDoneMem u u1.pc
    have reg1 : Kept s u1 := SymState.regsPreserved endDonePres u u1.pc
    have kp1 : RegsPreserved [.x6, .x31] u u1 := SymState.regsPreserved (by decide) u u1.pc
    have hnrN : ¬(nextTab = loopBit ∨ nextTab = reload ∨ nextTab = emit) := by decide
    have hnrD : ¬(done = loopBit ∨ done = reload ∨ done = emit) := by decide
    rcases (show tab = 0 ∨ tab = 1 ∨ tab = 2 ∨ tab = 3 by omega) with rfl | rfl | rfl | rfl
    · have u1_pc : u1.pc = R + 80#64 := by
        change (if (BitVec.slt (u.getReg .x31 + 0xfffffffffffffff5#64) 0#64) = true then 0x1024#64 else 0x100c#64) + ((R + 68#64) - 0x1000#64) = R + 80#64
        rw [u31, if_neg (by decide)]; bv_omega
      have u1_31 : u1.getReg .x31 = 22#64 := by change u.getReg .x31 + 0xfffffffffffffff5#64 = 22#64; rw [u31]; decide
      have u1_6 : u1.getReg .x6 = pos 1 0 := by change u.getReg .x6 + 1#64 = pos 1 0; rw [u6]; decide
      have stN := symRun_reloc endNextRun endNextIndep (CodeAt.sub hc 20 1 (by decide)) u1 u1_pc trivial
      let t := endNextRun.res.st.toState u1 (endNextRun.res.pc.eval u1 + ((R + 80#64) - 0x1000#64))
      have memT : ∀ x, t.getMem x = u.getMem x := fun x => (SymState.memEq_of_nil endNextMem u1 t.pc x).trans (mem1 x)
      have regT : Kept s t := reg1.trans (SymState.regsPreserved endNextPres u1 t.pc) (fun _ hx => hx) (fun _ hx => hx)
      have kp2 : RegsPreserved [.x7] u1 t := SymState.regsPreserved (by decide) u1 t.pc
      refine ⟨t, (hs.trans stD).trans stN, ⟨?_, (kp2 .x2 (by decide)).trans ((kp1 .x2 (by decide)).trans h.sp),
        fun _ => (kp2 .x6 (by decide)).trans u1_6, fun bad => False.elim (bad rfl),
        fun bad => False.elim (hnrN bad),
        fun _ => (kp2 .x31 (by decide)).trans u1_31,
        (kp2 .x5 (by decide)).trans ((kp1 .x5 (by decide)).trans h.bits), same memU' memT, fun bad => False.elim (hnrN bad)⟩,
        fun x hx => (memT x).trans (outU x hx), regT⟩
      change (if (u1.getReg .x31 != 0#64) = true then 0x0fc0#64 else 0x1004#64) + ((R + 80#64) - 0x1000#64) = R + 16#64
      rw [u1_31, if_pos (by decide)]; bv_omega
    · have u1_pc : u1.pc = R + 80#64 := by
        change (if (BitVec.slt (u.getReg .x31 + 0xfffffffffffffff5#64) 0#64) = true then 0x1024#64 else 0x100c#64) + ((R + 68#64) - 0x1000#64) = R + 80#64
        rw [u31, if_neg (by decide)]; bv_omega
      have u1_31 : u1.getReg .x31 = 11#64 := by change u.getReg .x31 + 0xfffffffffffffff5#64 = 11#64; rw [u31]; decide
      have u1_6 : u1.getReg .x6 = pos 2 0 := by change u.getReg .x6 + 1#64 = pos 2 0; rw [u6]; decide
      have stN := symRun_reloc endNextRun endNextIndep (CodeAt.sub hc 20 1 (by decide)) u1 u1_pc trivial
      let t := endNextRun.res.st.toState u1 (endNextRun.res.pc.eval u1 + ((R + 80#64) - 0x1000#64))
      have memT : ∀ x, t.getMem x = u.getMem x := fun x => (SymState.memEq_of_nil endNextMem u1 t.pc x).trans (mem1 x)
      have regT : Kept s t := reg1.trans (SymState.regsPreserved endNextPres u1 t.pc) (fun _ hx => hx) (fun _ hx => hx)
      have kp2 : RegsPreserved [.x7] u1 t := SymState.regsPreserved (by decide) u1 t.pc
      refine ⟨t, (hs.trans stD).trans stN, ⟨?_, (kp2 .x2 (by decide)).trans ((kp1 .x2 (by decide)).trans h.sp),
        fun _ => (kp2 .x6 (by decide)).trans u1_6, fun bad => False.elim (bad rfl),
        fun bad => False.elim (hnrN bad),
        fun _ => (kp2 .x31 (by decide)).trans u1_31,
        (kp2 .x5 (by decide)).trans ((kp1 .x5 (by decide)).trans h.bits), same memU' memT, fun bad => False.elim (hnrN bad)⟩,
        fun x hx => (memT x).trans (outU x hx), regT⟩
      change (if (u1.getReg .x31 != 0#64) = true then 0x0fc0#64 else 0x1004#64) + ((R + 80#64) - 0x1000#64) = R + 16#64
      rw [u1_31, if_pos (by decide)]; bv_omega
    · have u1_pc : u1.pc = R + 80#64 := by
        change (if (BitVec.slt (u.getReg .x31 + 0xfffffffffffffff5#64) 0#64) = true then 0x1024#64 else 0x100c#64) + ((R + 68#64) - 0x1000#64) = R + 80#64
        rw [u31, if_neg (by decide)]; bv_omega
      have u1_31 : u1.getReg .x31 = 0#64 := by change u.getReg .x31 + 0xfffffffffffffff5#64 = 0#64; rw [u31]; decide
      have stN := symRun_reloc endNextRun endNextIndep (CodeAt.sub hc 20 1 (by decide)) u1 u1_pc trivial
      let u2 := endNextRun.res.st.toState u1 (endNextRun.res.pc.eval u1 + ((R + 80#64) - 0x1000#64))
      have mem2 : ∀ x, u2.getMem x = u.getMem x := fun x => (SymState.memEq_of_nil endNextMem u1 u2.pc x).trans (mem1 x)
      have reg2 : Kept s u2 := reg1.trans (SymState.regsPreserved endNextPres u1 u2.pc) (fun _ hx => hx) (fun _ hx => hx)
      have kp2 : RegsPreserved [.x7] u1 u2 := SymState.regsPreserved (by decide) u1 u2.pc
      have u2_pc : u2.pc = R + 84#64 := by
        change (if (u1.getReg .x31 != 0#64) = true then 0x0fc0#64 else 0x1004#64) + ((R + 80#64) - 0x1000#64) = R + 84#64
        rw [u1_31, if_neg (by decide)]; bv_omega
      have stM := symRun_reloc endMtRun endMtIndep (CodeAt.sub hc 21 2 (by decide)) u2 u2_pc trivial
      let t := endMtRun.res.st.toState u2 (endMtRun.res.pc.eval u2 + ((R + 84#64) - 0x1000#64))
      have memT : ∀ x, t.getMem x = u.getMem x := fun x => (SymState.memEq_of_nil endMtMem u2 t.pc x).trans (mem2 x)
      have regT : Kept s t := reg2.trans (SymState.regsPreserved endMtPres u2 t.pc) (fun _ hx => hx) (fun _ hx => hx)
      have kp3 : RegsPreserved [.x6] u2 t := SymState.regsPreserved (by decide) u2 t.pc
      refine ⟨t, ((hs.trans stD).trans stN).trans stM, ⟨?_,
        (kp3 .x2 (by decide)).trans ((kp2 .x2 (by decide)).trans ((kp1 .x2 (by decide)).trans h.sp)),
        fun _ => by
          change u2.getReg .x2 + 0xfffffffffffffb30#64 = pos 3 0
          rw [(kp2 .x2 (by decide)).trans ((kp1 .x2 (by decide)).trans h.sp), hk rfl]; exact (by unfold src pos tabBase; decide : src 15 + 0xfffffffffffffb30#64 = pos 3 0),
        fun bad => False.elim (bad rfl),
        fun bad => False.elim (hnrN bad),
        fun _ => (kp3 .x31 (by decide)).trans ((kp2 .x31 (by decide)).trans u1_31),
        (kp3 .x5 (by decide)).trans ((kp2 .x5 (by decide)).trans ((kp1 .x5 (by decide)).trans h.bits)), same memU' memT, fun bad => False.elim (hnrN bad)⟩,
        fun x hx => (memT x).trans (outU x hx), regT⟩
      change endMtRun.res.pc.eval u2 + ((R + 84#64) - 0x1000#64) = R + 16#64
      simp only [endMtRun.res, E.eval]; bv_omega
    · refine ⟨u1, hs.trans stD, ⟨?_, (kp1 .x2 (by decide)).trans h.sp, fun bad => False.elim (bad rfl),
        fun _ => (kp1 .x28 (by decide)).trans (h.val (by simp)),
        fun bad => False.elim (hnrD bad), fun bad => False.elim (bad rfl),
        (kp1 .x5 (by decide)).trans h.bits, same memU' mem1, fun bad => False.elim (hnrD bad)⟩,
        fun x hx => (mem1 x).trans (outU x hx), reg1⟩
      change (if (BitVec.slt (u.getReg .x31 + 0xfffffffffffffff5#64) 0#64) = true then 0x1024#64 else 0x100c#64) + ((R + 68#64) - 0x1000#64) = R + 104#64
      rw [u31, if_pos (by decide)]; bv_omega
  | done => contradiction

private theorem complete {image : Image} {R : Word} (hc : CodeAt image R words) (goal : Row) (n : Nat) :
    ∀ (r : Row) (c : Nat) (s : MachineState), Inv R r s → check goal n r c = true →
    ∃ t, Steps image s c c t ∧ Inv R goal t ∧ Outside s t ∧ Kept s t := by
  induction n with
  | zero =>
    intro r c s h hg
    simp only [check, decide_eq_true_eq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨s, Steps.refl _, h, fun _ _ => rfl, RegsPreserved.refl _ _⟩
  | succ n ih =>
    intro r c s h hg
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨g, le⟩, next⟩ := hg
    obtain ⟨u, hu, ui, um, ur⟩ := one hc r s h g
    obtain ⟨t, ht, ti, tm, tr⟩ := ih r.next _ u ui next
    exact ⟨t, Steps.of_eq (hu.trans ht) (by omega) (by omega), ti,
      fun x hx => (tm x hx).trans (um x hx), ur.trans tr (fun _ h => h) (fun _ h => h)⟩

private theorem readInput {s : MachineState} (h : MtBootAt s) :
    ∀ k < 19, s.getMem (src k) = entry k := by
  have chk : ∀ k < 19, ∀ b < 8, (mtPacked ++ vfDataQ).getD (8 * k + b) 0#8 = extractByte (entry k) b := by decide +kernel
  intro k hk
  unfold src
  apply wordOfBytes _ _ (by omega) (by omega)
  intro b hb
  rw [Nat.add_assoc]
  exact (h _ (by omega)).trans (chk k hk b hb)

theorem run {image : Image} {R : Word} (hc : CodeAt image R words)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffdc8#64) (hin : MtBootAt s) :
    ∃ t, Steps image s 8309 8309 t ∧ t.pc = R + 104#64 ∧ t.getReg .x2 = 0xfffe60#64 ∧ LebAtQ t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      Outside s t ∧ Kept s t := by
  have st := symRun_reloc initRun initIndep (CodeAt.sub hc 0 4 (by decide)) s (by simpa using hpc) trivial
  let u0 := initRun.res.st.toState s (initRun.res.pc.eval s + ((R + 0#64) - 0x1000#64))
  have u0m : ∀ x, u0.getMem x = s.getMem x := SymState.memEq_of_nil initMem s u0.pc
  have u0r : Kept s u0 := SymState.regsPreserved initPres s u0.pc
  have kp0 : RegsPreserved [.x5, .x6, .x31] s u0 := SymState.regsPreserved (by decide) s u0.pc
  have hnrN : ¬(nextTab = loopBit ∨ nextTab = reload ∨ nextTab = emit) := by decide
  have i0 : Inv R rStart u0 := by
    refine ⟨?_, (kp0 .x2 (by decide)).trans hsp, fun _ => rfl, fun bad => False.elim (bad rfl),
      fun bad => False.elim (hnrN bad), fun _ => rfl, rfl,
      ⟨fun k hk => (u0m _).trans (readInput hin k hk),
       fun _ ht => absurd ht (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩,
      fun bad => False.elim (hnrN bad)⟩
    change initRun.res.pc.eval s + ((R + 0#64) - 0x1000#64) = R + 16#64
    simp only [initRun.res, E.eval]; bv_omega
  obtain ⟨u1, h1, i1, m1, r1⟩ := complete hc rTab1 522 rStart 2092 u0 i0 rec0
  obtain ⟨u2, h2, i2, m2, r2⟩ := complete hc rTab2 520 rTab1 2067 u1 i1 rec1
  obtain ⟨u3, h3, i3, m3, r3⟩ := complete hc rTab3 667 rTab2 2440 u2 i2 rec2
  obtain ⟨t, h4, i4, m4, r4⟩ := complete hc rDone 520 rTab3 1706 u3 i3 rec3
  have keep : Outside s t := fun x hx => (m4 x hx).trans ((m3 x hx).trans ((m2 x hx).trans ((m1 x hx).trans (u0m x))))
  have reg : Kept s t :=
    u0r.trans (r1.trans (r2.trans (r3.trans r4 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have mkTab : ∀ (tab : Nat) (ht : tab < 4),
      (∀ k < 32, ∀ b < 8, label tab (8 * k + b) = extractByte (bytesToWordLE (((tabBytes tab).drop (8 * k)).take 8)) b) →
      ∀ k < 32, t.getMem (BitVec.ofNat 64 (tabBase tab + 8 * k)) = bytesToWordLE (((tabBytes tab).drop (8 * k)).take 8) := by
    intro tab ht chk k hk
    have hb : tabBase tab % 8 = 0 ∧ tabBase tab + 8 * k + 8 < 2 ^ 64 := by
      rcases (show tab = 0 ∨ tab = 1 ∨ tab = 2 ∨ tab = 3 by omega) with rfl | rfl | rfl | rfl <;> (simp [tabBase]; omega)
    apply wordOfBytes _ _ (by omega) hb.2
    intro b hb'
    rw [Nat.add_assoc]
    exact (i4.mem.2.1 tab ht (8 * k + b) (by omega)).trans (chk k hk b hb')
  have chk0 : ∀ k < 32, ∀ b < 8, label 0 (8 * k + b) = extractByte (bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) b := by decide +kernel
  have chk1 : ∀ k < 32, ∀ b < 8, label 1 (8 * k + b) = extractByte (bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) b := by decide +kernel
  have chk2 : ∀ k < 32, ∀ b < 8, label 2 (8 * k + b) = extractByte (bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) b := by decide +kernel
  have chk3 : ∀ k < 32, ∀ b < 8, label 3 (8 * k + b) = extractByte (bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) b := by decide +kernel
  refine ⟨t, Steps.of_eq ((((st.trans h1).trans h2).trans h3).trans h4) rfl rfl, i4.pc, i4.sp, ?_,
    mkTab 0 (by decide) chk0, mkTab 1 (by decide) chk1, mkTab 2 (by decide) chk2, mkTab 3 (by decide) chk3, keep, reg⟩
  · have bh := hin.of_getMem_eq (t := t) (fun x hx => keep x (.inr (.inr (by omega))))
    intro i hi
    have d := bh (152 + i) (by omega)
    rw [show 0xfffdc8 + (152 + i) = 0xfffe60 + i by omega] at d
    have chk : ∀ j < 413, (mtPacked ++ vfDataQ).getD (152 + j) 0#8 = vfDataQ.getD j 0#8 := by decide +kernel
    exact d.trans (chk i hi)

end ShrincsGolfCandidate.S2769.Machine.MtExpand
