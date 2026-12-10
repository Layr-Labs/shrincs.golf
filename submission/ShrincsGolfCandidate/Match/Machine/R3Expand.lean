import ShrincsGolfCandidate.Match.Machine.NibbleTail
import ShrincsGolfCandidate.Match.Machine.Rod

namespace ShrincsGolfCandidate.S2769.Machine.R3Expand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

def words : List (BitVec 32) := [
  0x00ffe337#32, 0x50130313#32, 0x00000e13#32, 0x00100293#32,
  0x0012d393#32, 0x00039663#32, 0x00013283#32, 0x00810113#32,
  0x0012f393#32, 0x0012d293#32, 0x007e0e33#32, 0xfe0392e3#32,
  0xffc307a3#32, 0x00130313#32, 0x0ff37393#32, 0xfc039ae3#32,
  0xfe0307a3#32, 0x00000e13#32, 0x00130313#32, 0x30037393#32,
  0xfc0390e3#32]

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
  have hh : extractByte (s.getMem addr) (k/8) = extractByte w (k/8) := he.symm.trans (h _ (by omega))
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (k%8)) hh
  change (extractByte (s.getMem addr) (k/8)).getLsbD (k%8) =
    (extractByte w (k/8)).getLsbD (k%8) at eq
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

private def initWords : List (BitVec 32) := (words.drop 0).take 4
shrincs_block initRun := symRun {} initWords 0x1000#64 5
private theorem initIndep : allPcIndep initWords = true := rfl
private theorem initPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] initRun.res.st.regs = true := rfl
private theorem initMem : initRun.res.st.mem = [] := rfl

private def checkWords : List (BitVec 32) := (words.drop 4).take 2
shrincs_block checkRun := symRun {} checkWords 0x1000#64 3
private theorem checkIndep : allPcIndep checkWords = true := rfl
private theorem checkPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] checkRun.res.st.regs = true := rfl
private theorem checkMem : checkRun.res.st.mem = [] := rfl

private def bumpSpWords : List (BitVec 32) := (words.drop 7).take 1
shrincs_block bumpSpRun := symRun {} bumpSpWords 0x1000#64 2
private theorem bumpSpIndep : allPcIndep bumpSpWords = true := rfl
private theorem bumpSpPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] bumpSpRun.res.st.regs = true := rfl
private theorem bumpSpMem : bumpSpRun.res.st.mem = [] := rfl

private def bitWords : List (BitVec 32) := (words.drop 8).take 4
shrincs_block bitRun := symRun {} bitWords 0x1000#64 5
private theorem bitIndep : allPcIndep bitWords = true := rfl
private theorem bitPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] bitRun.res.st.regs = true := rfl
private theorem bitMem : bitRun.res.st.mem = [] := rfl

private def emitTailWords : List (BitVec 32) := (words.drop 13).take 3
shrincs_block emitTailRun := symRun {} emitTailWords 0x1000#64 4
private theorem emitTailIndep : allPcIndep emitTailWords = true := rfl
private theorem emitTailPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] emitTailRun.res.st.regs = true := rfl
private theorem emitTailMem : emitTailRun.res.st.mem = [] := rfl

private def endTailWords : List (BitVec 32) := (words.drop 17).take 4
shrincs_block endTailRun := symRun {} endTailWords 0x1000#64 5
private theorem endTailIndep : allPcIndep endTailWords = true := rfl
private theorem endTailPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] endTailRun.res.st.regs = true := rfl
private theorem endTailMem : endTailRun.res.st.mem = [] := rfl

private def allBytes : List Byte := r0Bytes ++ r1Bytes ++ r14Bytes
private theorem allBytes_len : allBytes.length = 768 := by
  unfold allBytes; simp only [List.length_append, r0_len, r1_len, r14_len]

private def allEntries : List Word :=
  (List.range 20).map fun k => bytesToWordLE ((r3Packed.drop (8 * k)).take 8)

private def src (k : Nat) := BitVec.ofNat 64 (0xfffdb8 + 8 * k)
private def dst (i : Nat) := BitVec.ofNat 64 (0xffe501 + i)
private def pos (i : Nat) := BitVec.ofNat 64 (0xffe4f0 + i)
private def entry (k : Nat) := bytesToWordLE ((r3Packed.drop (8 * k)).take 8)
private def label (i : Nat) := allBytes.getD i 0#8

private theorem allEntries_drop (k : Nat) (hk : k < 20) :
    allEntries.drop k = entry k :: allEntries.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by unfold allEntries; simp; omega)]
  congr 1; unfold allEntries entry; simp

private theorem allBytes_drop (i : Nat) (hi : i < 768) :
    allBytes.drop i = label i :: allBytes.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [allBytes_len]; omega)]
  congr 1; unfold label; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [allBytes_len]; omega)]; rfl

private inductive Phase | check | refill | bit | emit | endTab | done
  deriving DecidableEq, BEq
open Phase

private structure Row where
  phase : Phase
  i : Nat
  k : Nat
  a : Word
  v : Word
  rem : List Byte
  ws : List Word

private def pcOf (R : Word) (p : Phase) : Word :=
  R + (match p with
  | check => 16#64 | refill => 24#64 | bit => 32#64
  | emit => 48#64 | endTab => 64#64 | done => 84#64)

private def Row.cost (r : Row) : Nat := match r.phase with
  | check | refill => 2
  | bit | emit => 4
  | endTab => 5
  | done => 0

private def Row.next (r : Row) : Row := match r.phase with
  | check => ⟨if (r.a >>> 1 != 0#64) then bit else refill, r.i, r.k, r.a, r.v, r.rem, r.ws⟩
  | refill =>
    match r.ws with
    | w :: ws' => ⟨bit, r.i, r.k + 1, w, r.v, r.rem, ws'⟩
    | [] => r
  | bit =>
    let b := r.a &&& 1#64
    ⟨if (b != 0#64) then check else emit, r.i, r.k, r.a >>> 1, r.v + b, r.rem, r.ws⟩
  | emit =>
    match r.rem with
    | _ :: bs' =>
      ⟨if ((dst (r.i + 1) &&& 255#64) != 0#64) then check else endTab, r.i + 1, r.k, r.a, r.v, bs', r.ws⟩
    | [] => r
  | endTab =>
    match r.rem with
    | _ :: bs' =>
      ⟨if ((dst (r.i + 1) &&& 0x300#64) != 0#64) then check else done, r.i + 1, r.k, r.a, 0#64, bs', r.ws⟩
    | [] => r
  | done => r

private def good (r : Row) : Bool := match r.phase with
  | check => true
  | refill => decide (r.k < 20) && !r.ws.isEmpty
  | bit => true
  | emit =>
    match r.rem with
    | b :: _ => decide (r.i < 768) && (r.v.truncate 8 == b)
    | [] => false
  | endTab =>
    match r.rem with
    | b :: _ => decide (r.i < 768) && (b == 0#8)
    | [] => false
  | done => false

private def runCheck : Nat → Row → Nat → Bool
  | 0, r, c => decide (r.phase = done) && (r.i == 768) && (r.k == 20) && (c == 0)
  | m + 1, r, c => good r && decide (r.cost ≤ c) && runCheck m r.next (c - r.cost)

private def start : Row := ⟨check, 0, 0, 1#64, 0#64, allBytes, allEntries⟩

set_option maxHeartbeats 2400000 in
private theorem receipt : runCheck 3278 start 10585 = true := by decide +kernel

private abbrev Kept := RegsPreserved [.x2,.x5,.x6,.x7,.x28]
private def Outside (s t : MachineState) :=
  ∀ a : Word, a.toNat < 0xffe4f0 ∨ 0xffe7f0 ≤ a.toNat → t.getMem a = s.getMem a

private structure Inv (R : Word) (r : Row) (s : MachineState) : Prop where
  pc : s.pc = pcOf R r.phase
  sp : s.getReg .x2 = src r.k
  ptr : s.getReg .x6 = dst r.i
  val : s.getReg .x28 = r.v
  bits : s.getReg .x5 = r.a
  hrem : r.rem = allBytes.drop r.i
  hws : r.ws = allEntries.drop r.k
  input : ∀ k < 20, s.getMem (src k) = entry k
  out : ∀ j < r.i, s.getByte (pos j) = label j

private def MemInv (s : MachineState) (i : Nat) :=
  (∀ k < 20, s.getMem (src k) = entry k) ∧ (∀ j < i, s.getByte (pos j) = label j)

private theorem same {s t : MachineState} {i : Nat} (h : MemInv s i)
    (e : ∀ a, t.getMem a = s.getMem a) : MemInv t i :=
  ⟨fun k hk => (e _).trans (h.1 k hk), fun j hj => by unfold MachineState.getByte; rw [e]; exact h.2 j hj⟩

private theorem write {s t : MachineState} {i : Nat} (h : MemInv s i) (hi : i < 768)
    (e : ∀ a, t.getMem a = (s.setByte (pos i) (label i)).getMem a) :
    Outside s t ∧ MemInv t (i + 1) := by
  have nat : (pos i).toNat = 0xffe4f0 + i := bv_ofNat_toNat_of_lt (by omega)
  have diff : Outside s t := by
    intro a ha
    rw [e, getMem_setByte_ne]
    intro eq; rw [eq, alignToDword_toNat, nat] at ha; omega
  refine ⟨diff, fun k hk => (diff _ (.inr ?_)).trans (h.1 k hk), ?_⟩
  · unfold src; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  intro j hj
  have eq : t.getByte (pos j) = (s.setByte (pos i) (label i)).getByte (pos j) := by
    unfold MachineState.getByte; rw [e]
  rw [eq]
  by_cases he : j = i
  · subst j; exact getByte_setByte_eq _ _ _
  have ne : pos j ≠ pos i := by
    intro q; have r := congrArg BitVec.toNat q
    rw [nat, show (pos j).toNat = 0xffe4f0 + j from bv_ofNat_toNat_of_lt (by omega)] at r; omega
  rw [getByte_setByte_ne _ _ _ _ ne]; exact h.2 j (by omega)

private theorem addr (i : Nat) : dst i + signExtend12 0xfef#12 = pos i := by
  change BitVec.ofNat 64 (0xffe501 + i) + 0xffffffffffffffef#64 = BitVec.ofNat 64 (0xffe4f0 + i)
  bv_omega

private theorem one {image : Image} {R : Word} (hc : CodeAt image R words)
    (r : Row) (s : MachineState) (h : Inv R r s) (g : good r = true) :
    ∃ t, Steps image s r.cost r.cost t ∧ Inv R r.next t ∧ Outside s t ∧ Kept s t := by
  rcases r with ⟨p, i, k, a, v, rem, ws⟩
  have m : MemInv s i := ⟨h.input, h.out⟩
  have hp := h.pc
  have h2 : s.getReg .x2 = src k := h.sp
  have h6 : s.getReg .x6 = dst i := h.ptr
  have h28 : s.getReg .x28 = v := h.val
  have h5 : s.getReg .x5 = a := h.bits
  have hrem := h.hrem
  have hws := h.hws
  cases p with
  | check =>
    have st := symRun_reloc checkRun checkIndep (CodeAt.sub hc 4 2 (by decide)) s hp trivial
    let t := checkRun.res.st.toState s (checkRun.res.pc.eval s + ((R + 16#64) - 0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := SymState.memEq_of_nil checkMem s t.pc
    have mm := same m mem
    refine ⟨t, st, ⟨?_, h2, h6, h28, h5, hrem, hws, mm.1, mm.2⟩, fun x _ => mem x,
      SymState.regsPreserved checkPres s t.pc⟩
    change checkRun.res.pc.eval s + ((R + 16#64) - 0x1000#64) =
      pcOf R (if (a >>> 1 != 0#64) then bit else refill)
    simp only [checkRun.res, E.eval, CmpOp.eval, BinOp.eval, h5, show (1#64 : Word).toNat % 64 = 1 from rfl]
    by_cases e : (a >>> 1 != 0#64) = true <;>
      simp only [e, ↓reduceIte, Bool.false_eq_true, pcOf] <;> bv_omega
  | refill =>
    cases ws with
    | nil => simp [good] at g
    | cons w ws' =>
      have hk : k < 20 := by simpa [good] using g
      have hdrop := hws.trans (allEntries_drop k hk)
      have hw : w = entry k := (List.cons.inj hdrop).1
      have hws' : ws' = allEntries.drop (k + 1) := (List.cons.inj hdrop).2
      obtain ⟨u, hu, up, u5, ur, um⟩ := ld_step (A := 0xfffdb8 + 8 * k) (by decide)
        (show fetch image s = some (.base (.LD .x5 .x2 0#12)) by
          rw [CodeAt.fetch_at hc 6 0x00013283#32 rfl s hp]; rfl) h2 (by omega) (by omega)
      have ue : u.getReg .x5 = w := (u5.trans (m.1 k hk)).trans hw.symm
      have u2 := (ur .x2 (by decide)).trans h2
      change s.pc = R + 24#64 at hp
      have st := symRun_reloc bumpSpRun bumpSpIndep (CodeAt.sub hc 7 1 (by decide)) u
        (by rw [up, hp]; bv_omega) trivial
      let t := bumpSpRun.res.st.toState u (bumpSpRun.res.pc.eval u + ((R + 28#64) - 0x1000#64))
      have mem : ∀ x, t.getMem x = s.getMem x := fun x =>
        (SymState.memEq_of_nil bumpSpMem u t.pc x).trans (um x)
      have mm := same m mem
      have reg : Kept s t := fun z hz =>
        (SymState.regsPreserved bumpSpPres u t.pc z hz).trans
          (ur z (fun eq => hz (by rw [eq]; decide)))
      refine ⟨t, hu.trans st, ⟨?_, ?_, ?_, ?_, ?_, hrem, hws', mm.1, mm.2⟩, fun x _ => mem x, reg⟩
      · change bumpSpRun.res.pc.eval u + ((R + 28#64) - 0x1000#64) = R + 32#64
        simp only [bumpSpRun.res, E.eval]; bv_omega
      · change u.getReg .x2 + 8#64 = src (k + 1)
        rw [u2]; unfold src; rw [show 8#64 = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1 <;> omega
      · exact (ur .x6 (by decide)).trans h6
      · exact (ur .x28 (by decide)).trans h28
      · exact ue
  | bit =>
    have st := symRun_reloc bitRun bitIndep (CodeAt.sub hc 8 4 (by decide)) s hp trivial
    let t := bitRun.res.st.toState s (bitRun.res.pc.eval s + ((R + 32#64) - 0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := SymState.memEq_of_nil bitMem s t.pc
    have mm := same m mem
    refine ⟨t, st, ⟨?_, h2, h6, ?_, ?_, hrem, hws, mm.1, mm.2⟩, fun x _ => mem x,
      SymState.regsPreserved bitPres s t.pc⟩
    · change bitRun.res.pc.eval s + ((R + 32#64) - 0x1000#64) =
        pcOf R (if (a &&& 1#64 != 0#64) then check else emit)
      simp only [bitRun.res, E.eval, CmpOp.eval, BinOp.eval, h5]
      by_cases e : (a &&& 1#64 != 0#64) = true <;>
        simp only [e, ↓reduceIte, Bool.false_eq_true, pcOf] <;> bv_omega
    · change s.getReg .x28 + (s.getReg .x5 &&& 1#64) = v + (a &&& 1#64); rw [h28, h5]
    · change s.getReg .x5 >>> 1 = a >>> 1; rw [h5]
  | emit =>
    cases rem with
    | nil => simp [good] at g
    | cons b bs' =>
      have hg : i < 768 ∧ v.truncate 8 = b := by simpa [good] using g
      have hi := hg.1
      have hdrop := hrem.trans (allBytes_drop i hi)
      have hb : b = label i := (List.cons.inj hdrop).1
      have hbs : bs' = allBytes.drop (i + 1) := (List.cons.inj hdrop).2
      have hf : fetch image s = some (.base (.SB .x6 .x28 0xfef#12)) := by
        rw [CodeAt.fetch_at hc 12 0xffc307a3#32 rfl s hp]; rfl
      have hs := Steps.of_sb hf (by
        rw [h6, addr]; apply accessValid_of_nat
        · unfold pos MEMORY_BYTES; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        · omega)
      rw [h6, addr, h28, hg.2, hb] at hs
      let u := (s.setByte (pos i) (label i)).setPC (s.pc + 4#64)
      have u6 : u.getReg .x6 = dst i := h6
      change s.pc = R + 48#64 at hp
      have up : u.pc = R + 52#64 := by change s.pc + 4#64 = _; rw [hp]; bv_omega
      have st := symRun_reloc emitTailRun emitTailIndep (CodeAt.sub hc 13 3 (by decide)) u up trivial
      let t := emitTailRun.res.st.toState u (emitTailRun.res.pc.eval u + ((R + 52#64) - 0x1000#64))
      have mem : ∀ x, t.getMem x = (s.setByte (pos i) (label i)).getMem x :=
        SymState.memEq_of_nil emitTailMem u t.pc
      obtain ⟨outside, mm⟩ := write m hi mem
      have hd1 : u.getReg .x6 + 1#64 = dst (i + 1) := by
        rw [u6]; unfold dst; rw [show 1#64 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1 <;> omega
      refine ⟨t, hs.trans st, ⟨?_, h2, hd1, h28, h5, hbs, hws, mm.1, mm.2⟩, outside,
        fun z hz => SymState.regsPreserved emitTailPres u t.pc z hz⟩
      rw [show t.pc = emitTailRun.res.pc.eval u + ((R + 52#64) - 0x1000#64) from rfl]
      simp only [Row.next, emitTailRun.res, E.eval, CmpOp.eval, BinOp.eval, hd1]
      by_cases e : ((dst (i + 1) &&& 255#64) != 0#64) = true <;>
        simp only [e, ↓reduceIte, Bool.false_eq_true, pcOf] <;> bv_omega
  | endTab =>
    cases rem with
    | nil => simp [good] at g
    | cons b bs' =>
      have hg : i < 768 ∧ b = 0#8 := by simpa [good] using g
      have hi := hg.1
      have hdrop := hrem.trans (allBytes_drop i hi)
      have hb : label i = 0#8 := (List.cons.inj hdrop).1.symm.trans hg.2
      have hbs : bs' = allBytes.drop (i + 1) := (List.cons.inj hdrop).2
      have hf : fetch image s = some (.base (.SB .x6 .x0 0xfef#12)) := by
        rw [CodeAt.fetch_at hc 16 0xfe0307a3#32 rfl s hp]; rfl
      have hs := Steps.of_sb hf (by
        rw [h6, addr]; apply accessValid_of_nat
        · unfold pos MEMORY_BYTES; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        · omega)
      have hz : (s.getReg .x0).truncate 8 = label i := hb.symm
      rw [h6, addr, hz] at hs
      let u := (s.setByte (pos i) (label i)).setPC (s.pc + 4#64)
      have u6 : u.getReg .x6 = dst i := h6
      change s.pc = R + 64#64 at hp
      have up : u.pc = R + 68#64 := by change s.pc + 4#64 = _; rw [hp]; bv_omega
      have st := symRun_reloc endTailRun endTailIndep (CodeAt.sub hc 17 4 (by decide)) u up trivial
      let t := endTailRun.res.st.toState u (endTailRun.res.pc.eval u + ((R + 68#64) - 0x1000#64))
      have mem : ∀ x, t.getMem x = (s.setByte (pos i) (label i)).getMem x :=
        SymState.memEq_of_nil endTailMem u t.pc
      obtain ⟨outside, mm⟩ := write m hi mem
      have hd1 : u.getReg .x6 + 1#64 = dst (i + 1) := by
        rw [u6]; unfold dst; rw [show 1#64 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1 <;> omega
      refine ⟨t, hs.trans st, ⟨?_, h2, hd1, rfl, h5, hbs, hws, mm.1, mm.2⟩, outside,
        fun z hz => SymState.regsPreserved endTailPres u t.pc z hz⟩
      rw [show t.pc = endTailRun.res.pc.eval u + ((R + 68#64) - 0x1000#64) from rfl]
      simp only [Row.next, endTailRun.res, E.eval, CmpOp.eval, BinOp.eval, hd1]
      by_cases e : ((dst (i + 1) &&& 0x300#64) != 0#64) = true <;>
        simp only [e, ↓reduceIte, Bool.false_eq_true, pcOf] <;> bv_omega
  | done => contradiction

private theorem complete {image : Image} {R : Word} (hc : CodeAt image R words) (n : Nat) :
    ∀ (r : Row) (c : Nat) (s : MachineState), Inv R r s → runCheck n r c = true →
    ∃ t, Steps image s c c t ∧ t.pc = R + 84#64 ∧ t.getReg .x2 = 0xfffe58#64 ∧
      (∀ i < 768, t.getByte (pos i) = label i) ∧ Outside s t ∧ Kept s t := by
  induction n with
  | zero =>
    intro r c s h hg
    simp only [runCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    obtain ⟨⟨⟨hp, hi⟩, hk⟩, hz⟩ := hg
    subst c
    refine ⟨s, Steps.refl _, ?_, ?_, ?_, fun _ _ => rfl, RegsPreserved.refl _ _⟩
    · rw [h.pc, hp]; rfl
    · rw [h.sp, hk]; rfl
    · rw [← hi]; exact h.out
  | succ n ih =>
    intro r c s h hg
    simp only [runCheck, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨g, le⟩, next⟩ := hg
    obtain ⟨u, hu, ui, um, ur⟩ := one hc r s h g
    obtain ⟨t, ht, tp, t2, to', tm, tr⟩ := ih r.next _ u ui next
    exact ⟨t, Steps.of_eq (hu.trans ht) (by omega) (by omega), tp, t2, to',
      fun x hx => (tm x hx).trans (um x hx), ur.trans tr (fun _ h => h) (fun _ h => h)⟩

private theorem readInput {s : MachineState} (h : R3BootAt s) :
    ∀ k < 20, s.getMem (src k) = entry k := by
  have chk : ∀ k < 20, ∀ b < 8, (r3Packed ++ mtPacked ++ vfData).getD (8 * k + b) 0#8 = extractByte (entry k) b := by decide +kernel
  intro k hk
  unfold src
  apply wordOfBytes _ _ (by omega) (by omega)
  intro b hb
  rw [Nat.add_assoc]
  exact (h _ (by omega)).trans (chk k hk b hb)

theorem run {image : Image} {R : Word} (hc : CodeAt image R words)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffdb8#64) (hin : R3BootAt s) :
    ∃ t, Steps image s 10589 10589 t ∧ t.pc = R + 84#64 ∧ t.getReg .x2 = 0xfffe58#64 ∧ MtBootAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ a : Word, a.toNat < 0xffe4f0 ∨ 0xffe7f0 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2,.x5,.x6,.x7,.x28] s t := by
  have st := symRun_reloc initRun initIndep (CodeAt.sub hc 0 4 (by decide)) s
    (by simpa using hpc) trivial
  let u := initRun.res.st.toState s (initRun.res.pc.eval s + ((R + 0#64) - 0x1000#64))
  have um : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil initMem s u.pc
  have ur : Kept s u := SymState.regsPreserved initPres s u.pc
  have ui : Inv R start u := by
    refine ⟨?_, hsp, ?_, rfl, rfl, rfl, rfl,
      fun k hk => (um _).trans (readInput hin k hk), fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    · change initRun.res.pc.eval s + ((R + 0#64) - 0x1000#64) = R + 16#64
      simp only [initRun.res, E.eval]; bv_omega
    · change (0xffe000#64 : Word) + 0x501#64 = 0xffe501#64; decide
  obtain ⟨t, ht, tp, t2, out, tm, tr⟩ := complete hc 3278 start 10585 u ui receipt
  have keep := fun (x : Word) (hx : x.toNat < 0xffe4f0 ∨ 0xffe7f0 ≤ x.toNat) => (tm x hx).trans (um x)
  refine ⟨t, st.trans ht, tp, t2, ?_, ?_, ?_, ?_, keep, ur.trans tr (fun _ h => h) (fun _ h => h)⟩
  · exact (hin.of_getMem_eq (t := t) (fun x hx => keep x (.inr (by omega)))).toMtBootAt
  · have chk : ∀ k < 32, ∀ b < 8,
        label (8 * k + b) = extractByte (bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) b := by decide +kernel
    intro k hk
    apply wordOfBytes _ _ (by omega) (by omega)
    intro b hb
    rw [Nat.add_assoc]
    exact (out (8 * k + b) (by omega)).trans (chk k hk b hb)
  · have chk : ∀ k < 32, ∀ b < 8,
        label (256 + (8 * k + b)) = extractByte (bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) b := by decide +kernel
    intro k hk
    apply wordOfBytes _ _ (by omega) (by omega)
    intro b hb
    have hpos : BitVec.ofNat 64 (0xffe5f0 + 8 * k + b) = pos (256 + (8 * k + b)) := by
      unfold pos; congr 1; omega
    rw [hpos]
    exact (out (256 + (8 * k + b)) (by omega)).trans (chk k hk b hb)
  · have chk : ∀ k < 32, ∀ b < 8,
        label (512 + (8 * k + b)) = extractByte (bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) b := by decide +kernel
    intro k hk
    apply wordOfBytes _ _ (by omega) (by omega)
    intro b hb
    have hpos : BitVec.ofNat 64 (0xffe6f0 + 8 * k + b) = pos (512 + (8 * k + b)) := by
      unfold pos; congr 1; omega
    rw [hpos]
    exact (out (512 + (8 * k + b)) (by omega)).trans (chk k hk b hb)

end ShrincsGolfCandidate.S2769.Machine.R3Expand
