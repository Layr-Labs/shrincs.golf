import ShrincsGolfCandidate.Match.Machine.NibbleTail
import ShrincsGolfCandidate.Match.Machine.Rod

namespace ShrincsGolfCandidate.S2769.Machine.MtExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

def words : List (BitVec 32) := [
  0xaf110313#32, 0x00000e13#32, 0x00013283#32, 0x00810113#32, 0x00f2f393#32, 0x0042d293#32, 0x07c307a3#32, 0x00130313#32, 0xfff38393#32, 0xfe039ae3#32, 0x001e0e13#32, 0xfe0292e3#32,
  0x0ff37393#32, 0xfc039ae3#32, 0x060307a3#32]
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

private def initWords : List (BitVec 32) := (words.drop 0).take 2
shrincs_block initRun := symRun {} initWords 0x1000#64 3
private theorem initIndep : allPcIndep initWords = true := rfl
private theorem initPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] initRun.res.st.regs = true := rfl
private theorem initMem : initRun.res.st.mem = [] := rfl

private def fillWords : List (BitVec 32) := (words.drop 3).take 3
shrincs_block fillRun := symRun {} fillWords 0x1000#64 4
private theorem fillIndep : allPcIndep fillWords = true := rfl
private theorem fillPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] fillRun.res.st.regs = true := rfl
private theorem fillMem : fillRun.res.st.mem = [] := rfl

private def popWords : List (BitVec 32) := (words.drop 4).take 2
shrincs_block popRun := symRun {} popWords 0x1000#64 3
private theorem popIndep : allPcIndep popWords = true := rfl
private theorem popPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] popRun.res.st.regs = true := rfl
private theorem popMem : popRun.res.st.mem = [] := rfl

private def incWords : List (BitVec 32) := (words.drop 7).take 3
shrincs_block incRun := symRun {} incWords 0x1000#64 4
private theorem incIndep : allPcIndep incWords = true := rfl
private theorem incPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] incRun.res.st.regs = true := rfl
private theorem incMem : incRun.res.st.mem = [] := rfl

private def labWords : List (BitVec 32) := (words.drop 10).take 2
shrincs_block labRun := symRun {} labWords 0x1000#64 3
private theorem labIndep : allPcIndep labWords = true := rfl
private theorem labPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] labRun.res.st.regs = true := rfl
private theorem labMem : labRun.res.st.mem = [] := rfl

private def testWords : List (BitVec 32) := (words.drop 12).take 2
shrincs_block testRun := symRun {} testWords 0x1000#64 3
private theorem testIndep : allPcIndep testWords = true := rfl
private theorem testPres : regFilePreserved [.x2,.x5,.x6,.x7,.x28] testRun.res.st.regs = true := rfl
private theorem testMem : testRun.res.st.mem = [] := rfl

private def src (k : Nat) := BitVec.ofNat 64 (0xfffe10 + 8*k)
private def dst (i : Nat) := BitVec.ofNat 64 (0xfff901 + i)
private def pos (i : Nat) := BitVec.ofNat 64 (0xfff970 + i)
private def entry (k : Nat) := bytesToWordLE ((mtPacked.drop (8*k)).take 8)
private def label (i : Nat) := mtBytes.getD i 0#8

private inductive Phase | load | pop | emit | bump | test | last | done
  deriving DecidableEq, BEq
open Phase

private structure Row where
  phase : Phase
  i : Nat
  k : Nat
  a : Word
  n : Word
  v : Word

private def pcOf (R : Word) (p : Phase) : Word :=
  R + (match p with
  | load => 8#64 | pop => 16#64 | emit => 24#64 | bump => 40#64
  | test => 48#64 | last => 56#64 | done => 60#64)

private def Row.cost (r : Row) : Nat := match r.phase with
  | load | emit => 4
  | pop | bump | test => 2
  | last => 1
  | done => 0

private def Row.next (r : Row) : Row := match r.phase with
  | load => ⟨emit, r.i, r.k+1, entry r.k >>> 4, entry r.k &&& 15#64, r.v⟩
  | pop => ⟨emit, r.i, r.k, r.a >>> 4, r.a &&& 15#64, r.v⟩
  | emit => ⟨if (r.n + 0xffffffffffffffff#64 != 0#64) then emit else bump,
    r.i+1, r.k, r.a, r.n + 0xffffffffffffffff#64, r.v⟩
  | bump => ⟨if (r.a != 0#64) then pop else test, r.i, r.k, r.a, r.n, r.v+1#64⟩
  | test => ⟨if ((dst r.i &&& 255#64) != 0#64) then load else last, r.i, r.k, r.a, dst r.i &&& 255#64, r.v⟩
  | last => ⟨done, r.i+1, r.k, r.a, r.n, r.v⟩
  | done => r

private def good (r : Row) : Bool := match r.phase with
  | load => decide (r.k < 3)
  | emit => decide (r.i < 255) && (r.v.truncate 8 == label r.i)
  | last => (r.i == 255) && (label r.i == 0#8)
  | done => false
  | _ => true

private def check : Nat → Row → Nat → Bool
  | 0, r, c => decide (r.phase = done) && (r.i == 256) && (r.k == 3) && (c == 0)
  | m+1, r, c => good r && decide (r.cost ≤ c) && check m r.next (c-r.cost)

private def start : Row := ⟨load,0,0,0#64,0#64,0#64⟩
set_option maxHeartbeats 1800000 in
private theorem receipt : check 353 start 1221 = true := by decide +kernel

private abbrev Kept := RegsPreserved [.x2,.x5,.x6,.x7,.x28]
private def Outside (s t : MachineState) :=
  ∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a

private structure Inv (R : Word) (r : Row) (s : MachineState) : Prop where
  pc : s.pc = pcOf R r.phase
  sp : s.getReg .x2 = src r.k
  ptr : r.phase ≠ done → s.getReg .x6 = dst r.i
  val : s.getReg .x28 = r.v
  bits : r.phase ≠ load → s.getReg .x5 = r.a
  num : r.phase ≠ load → s.getReg .x7 = r.n
  input : ∀ k < 3, s.getMem (src k) = entry k
  out : ∀ j < r.i, s.getByte (pos j) = label j

private def MemInv (s : MachineState) (i : Nat) :=
  (∀ k < 3, s.getMem (src k) = entry k) ∧ (∀ j < i, s.getByte (pos j) = label j)

private theorem same {s t : MachineState} {i : Nat} (h : MemInv s i)
    (e : ∀ a, t.getMem a = s.getMem a) : MemInv t i := by
  exact ⟨fun k hk => (e _).trans (h.1 k hk), fun j hj => by
    unfold MachineState.getByte; rw [e]; exact h.2 j hj⟩

private theorem write {s t : MachineState} {i : Nat} (h : MemInv s i) (hi : i < 256)
    (e : ∀ a, t.getMem a = (s.setByte (pos i) (label i)).getMem a) :
    Outside s t ∧ MemInv t (i+1) := by
  have nat : (pos i).toNat = 0xfff970+i := bv_ofNat_toNat_of_lt (by omega)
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
    rw [nat, show (pos j).toNat = 0xfff970+j from bv_ofNat_toNat_of_lt (by omega)] at r; omega
  rw [getByte_setByte_ne _ _ _ _ ne]; exact h.2 j (by omega)

private theorem addr (i : Nat) : dst i + signExtend12 111#12 = pos i := by
  change BitVec.ofNat 64 (0xfff901+i) + BitVec.ofNat 64 111 = _
  rw [bv_ofNat_add]; unfold pos; congr 1; omega

/-- Instructions used after initialization. R is the address origin for
    the loop offsets. No instruction is fetched at R or R+4 by this loop. -/
structure BodyAt (image : Image) (R : Word) : Prop where
  at_load : CodeAt image (R + 8#64) ((words.drop 2).take 1)
  at_fill : CodeAt image (R + 12#64) ((words.drop 3).take 3)
  at_pop : CodeAt image (R + 16#64) ((words.drop 4).take 2)
  at_emit : CodeAt image (R + 24#64) ((words.drop 6).take 1)
  at_inc : CodeAt image (R + 28#64) ((words.drop 7).take 3)
  at_lab : CodeAt image (R + 40#64) ((words.drop 10).take 2)
  at_test : CodeAt image (R + 48#64) ((words.drop 12).take 2)
  at_last : CodeAt image (R + 56#64) ((words.drop 14).take 1)

private theorem bodyOfFull {image : Image} {R : Word} (h : CodeAt image R words) : BodyAt image R :=
  ⟨CodeAt.sub h 2 1 (by decide),
    CodeAt.sub h 3 3 (by decide),
    CodeAt.sub h 4 2 (by decide),
    CodeAt.sub h 6 1 (by decide),
    CodeAt.sub h 7 3 (by decide),
    CodeAt.sub h 10 2 (by decide),
    CodeAt.sub h 12 2 (by decide),
    CodeAt.sub h 14 1 (by decide)⟩

private theorem one {image : Image} {R : Word} (hc : BodyAt image R)
    (r : Row) (s : MachineState) (h : Inv R r s) (g : good r = true) :
    ∃ t, Steps image s r.cost r.cost t ∧ Inv R r.next t ∧ Outside s t ∧ Kept s t := by
  rcases r with ⟨p,i,k,a,n,v⟩
  have m : MemInv s i := ⟨h.input, h.out⟩
  have hp := h.pc
  have h2 : s.getReg .x2 = src k := h.sp
  have h6 := h.ptr
  have h28 : s.getReg .x28 = v := h.val
  cases p with
  | load =>
    have h6 : s.getReg .x6 = dst i := h6 (by simp)
    have hk : k < 3 := of_decide_eq_true g
    obtain ⟨u, hu, up, u5, ur, um⟩ := ld_step (A := 0xfffe10+8*k) (by decide)
      (show fetch image s = some (.base (.LD .x5 .x2 0#12)) by
        rw [CodeAt.fetch_at hc.at_load 0 0x00013283#32 rfl s (by simpa using hp)]; rfl) h2 (by omega) (by omega)
    have ue : u.getReg .x5 = entry k := u5.trans (m.1 k hk)
    have u2 := (ur .x2 (by decide)).trans h2
    change s.pc = R + 8#64 at hp
    have st := symRun_reloc fillRun fillIndep hc.at_fill u
      (by rw [up,hp]; bv_omega) trivial
    let t := fillRun.res.st.toState u (fillRun.res.pc.eval u + ((R+12#64)-0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := fun x =>
      (SymState.memEq_of_nil fillMem u t.pc x).trans (um x)
    have mm := same m mem
    have reg : Kept s t := fun z hz =>
      (SymState.regsPreserved fillPres u t.pc z hz).trans
        (ur z (fun eq => hz (by rw [eq]; decide)))
    refine ⟨t, hu.trans st, ⟨?_,?_,fun _ => ?_,?_,fun _ => ?_,fun _ => ?_,mm.1,mm.2⟩, fun x _ => mem x, reg⟩
    · change fillRun.res.pc.eval u + ((R+12#64)-0x1000#64) = R + 24#64
      simp only [fillRun.res,E.eval]; bv_omega
    · change u.getReg .x2 + 8#64 = src (k+1)
      rw [u2]; unfold src; rw [show 8#64 = BitVec.ofNat 64 8 from rfl,bv_ofNat_add]; congr 1 <;> omega
    · exact (ur .x6 (by decide)).trans h6
    · exact (ur .x28 (by decide)).trans h28
    · change u.getReg .x5 >>> 4 = entry k >>> 4; rw [ue]
    · change u.getReg .x5 &&& 15#64 = entry k &&& 15#64; rw [ue]
  | pop =>
    have h6 : s.getReg .x6 = dst i := h6 (by simp)
    have st := symRun_reloc popRun popIndep hc.at_pop s hp trivial
    let t := popRun.res.st.toState s (popRun.res.pc.eval s + ((R+16#64)-0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := SymState.memEq_of_nil popMem s t.pc
    have mm := same m mem
    have ha : s.getReg .x5 = a := h.bits (by simp)
    refine ⟨t,st,⟨?_,h2,fun _ => h6,h28,fun _ => ?_,fun _ => ?_,mm.1,mm.2⟩,fun x _ => mem x,
      SymState.regsPreserved popPres s t.pc⟩
    · change popRun.res.pc.eval s + ((R+16#64)-0x1000#64) = R+24#64
      simp only [popRun.res,E.eval]; bv_omega
    · change s.getReg .x5 >>> 4 = a >>> 4; rw [ha]
    · change s.getReg .x5 &&& 15#64 = a &&& 15#64; rw [ha]
  | emit =>
    have h6 : s.getReg .x6 = dst i := h6 (by simp)
    have hg : i < 255 ∧ v.truncate 8 = label i := by simpa [good] using g
    have hf : fetch image s = some (.base (.SB .x6 .x28 111#12)) := by
      rw [CodeAt.fetch_at hc.at_emit 0 0x07c307a3#32 rfl s (by simpa using hp)]; rfl
    have hi := hg.1
    have hs := Steps.of_sb hf (by
      rw [h6,addr]; apply accessValid_of_nat
      · unfold pos MEMORY_BYTES; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · omega)
    rw [h6,addr,h28,hg.2] at hs
    let u := (s.setByte (pos i) (label i)).setPC (s.pc+4#64)
    have u7 : u.getReg .x7 = n := h.num (by simp)
    have u6 : u.getReg .x6 = dst i := h6
    change s.pc = R + 24#64 at hp
    have up : u.pc = R + 28#64 := by change s.pc + 4#64 = _; rw [hp]; bv_omega
    have st := symRun_reloc incRun incIndep hc.at_inc u up trivial
    let t := incRun.res.st.toState u (incRun.res.pc.eval u + ((R+28#64)-0x1000#64))
    have mem : ∀ x, t.getMem x = (s.setByte (pos i) (label i)).getMem x :=
      SymState.memEq_of_nil incMem u t.pc
    obtain ⟨outside,mm⟩ := write m (by omega) mem
    refine ⟨t,hs.trans st,⟨?_,h2,fun _ => ?_,h28,fun _ => h.bits (by simp),fun _ => ?_,mm.1,mm.2⟩,
      outside, fun z hz => SymState.regsPreserved incPres u t.pc z hz⟩
    · rw [show t.pc = incRun.res.pc.eval u + ((R+28#64)-0x1000#64) from rfl]
      simp only [Row.next,incRun.res,E.eval,CmpOp.eval,BinOp.eval,u7]
      by_cases e : (n + 0xffffffffffffffff#64 != 0#64) = true <;>
        simp only [e,↓reduceIte, Bool.false_eq_true,pcOf] <;> bv_omega
    · change u.getReg .x6 + 1#64 = dst (i+1)
      rw [u6]; unfold dst; rw [show 1#64 = BitVec.ofNat 64 1 from rfl,bv_ofNat_add]; congr 1 <;> omega
    · change u.getReg .x7 + 0xffffffffffffffff#64 = n + 0xffffffffffffffff#64; rw [u7]
  | bump =>
    have h6 : s.getReg .x6 = dst i := h6 (by simp)
    have st := symRun_reloc labRun labIndep hc.at_lab s hp trivial
    let t := labRun.res.st.toState s (labRun.res.pc.eval s + ((R+40#64)-0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := SymState.memEq_of_nil labMem s t.pc
    have mm := same m mem
    have ha : s.getReg .x5 = a := h.bits (by simp)
    refine ⟨t,st,⟨?_,h2,fun _ => h6,?_,fun _ => ha,fun _ => h.num (by simp),mm.1,mm.2⟩,
      fun x _ => mem x,SymState.regsPreserved labPres s t.pc⟩
    · change labRun.res.pc.eval s + ((R+40#64)-0x1000#64) = pcOf R (if (a != 0#64) then pop else test)
      simp only [labRun.res,E.eval,CmpOp.eval,BinOp.eval,ha]
      by_cases e : (a != 0#64) = true <;>
        simp only [e,↓reduceIte, Bool.false_eq_true,pcOf] <;> bv_omega
    · change s.getReg .x28 + 1#64 = v + 1#64; rw [h28]
  | test =>
    have h6 : s.getReg .x6 = dst i := h6 (by simp)
    have st := symRun_reloc testRun testIndep hc.at_test s hp trivial
    let t := testRun.res.st.toState s (testRun.res.pc.eval s + ((R+48#64)-0x1000#64))
    have mem : ∀ x, t.getMem x = s.getMem x := SymState.memEq_of_nil testMem s t.pc
    have mm := same m mem
    refine ⟨t,st,⟨?_,h2,fun _ => h6,h28,fun _ => h.bits (by simp),fun _ => ?_,mm.1,mm.2⟩,
      fun x _ => mem x,SymState.regsPreserved testPres s t.pc⟩
    · change testRun.res.pc.eval s + ((R+48#64)-0x1000#64) =
        pcOf R (if ((dst i &&& 255#64) != 0#64) then load else last)
      simp only [testRun.res,E.eval,CmpOp.eval,BinOp.eval,h6]
      by_cases e : ((dst i &&& 255#64) != 0#64) = true <;>
        simp only [e,↓reduceIte, Bool.false_eq_true,pcOf] <;> bv_omega
    · change s.getReg .x6 &&& 255#64 = dst i &&& 255#64; rw [h6]
  | last =>
    have h6 : s.getReg .x6 = dst i := h6 (by simp)
    have hg : i = 255 ∧ label i = 0#8 := by simpa [good] using g
    have hf : fetch image s = some (.base (.SB .x6 .x0 111#12)) := by
      rw [CodeAt.fetch_at hc.at_last 0 0x060307a3#32 rfl s (by simpa using hp)]; rfl
    have hs := Steps.of_sb hf (by rw [h6,addr,hg.1]; decide)
    have hz : (s.getReg .x0).truncate 8 = label i := hg.2.symm
    rw [h6,addr,hz] at hs
    let t := (s.setByte (pos i) (label i)).setPC (s.pc+4#64)
    have hi := hg.1
    obtain ⟨outside,mm⟩ := write (t := t) m (by omega) (fun _ => rfl)
    change s.pc = R+56#64 at hp
    refine ⟨t,hs,⟨?_,h2,fun bad => False.elim (bad rfl),h28,fun _ => h.bits (by simp),fun _ => h.num (by simp),mm.1,mm.2⟩,
      outside,fun _ _ => rfl⟩
    · change s.pc+4#64 = R+60#64; rw [hp]; bv_omega
  | done => contradiction

private theorem complete {image : Image} {R : Word} (hc : BodyAt image R) (n : Nat) :
    ∀ (r : Row) (c : Nat) (s : MachineState), Inv R r s → check n r c = true →
    ∃ t, Steps image s c c t ∧ t.pc = R + 60#64 ∧ t.getReg .x2 = 0xfffe28#64 ∧
      (∀ i < 256, t.getByte (pos i) = label i) ∧ Outside s t ∧ Kept s t := by
  induction n with
  | zero =>
    intro r c s h hg
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hg
    obtain ⟨⟨⟨hp,hi⟩,hk⟩,hz⟩ := hg
    subst c
    refine ⟨s, Steps.refl _, ?_, ?_, ?_, fun _ _ => rfl, RegsPreserved.refl _ _⟩
    · rw [h.pc,hp]; rfl
    · rw [h.sp,hk]; rfl
    · rw [← hi]; exact h.out
  | succ n ih =>
    intro r c s h hg
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨⟨g,le⟩,next⟩ := hg
    obtain ⟨u,hu,ui,um,ur⟩ := one hc r s h g
    obtain ⟨t,ht,tp,t2,to',tm,tr⟩ := ih r.next _ u ui next
    exact ⟨t, Steps.of_eq (hu.trans ht) (by omega) (by omega), tp,t2,to',
      fun x hx => (tm x hx).trans (um x hx), ur.trans tr (fun _ h => h) (fun _ h => h)⟩

private theorem readInput {s : MachineState} (h : BootAt s) :
    ∀ k < 3, s.getMem (src k) = entry k := by
  have chk : ∀ k < 3, ∀ b < 8, bootData.getD (8*k+b) 0#8 = extractByte (entry k) b := by decide +kernel
  intro k hk
  unfold src
  apply wordOfBytes _ _ (by omega) (by omega)
  intro b hb
  rw [Nat.add_assoc]
  exact (h _ (by omega)).trans (chk k hk b hb)

private theorem finish {image : Image} {R : Word} {s u : MachineState} {n : Nat}
    (hc : BodyAt image R) (hin : BootAt s) (st : Steps image s n n u)
    (um : ∀ x, u.getMem x = s.getMem x) (ur : Kept s u) (ui : Inv R start u) :
    ∃ t, Steps image s (n + 1221) (n + 1221) t ∧ t.pc = R + 60#64 ∧ t.getReg .x2 = 0xfffe28#64 ∧ LebAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      (∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2,.x5,.x6,.x7,.x28] s t := by
  obtain ⟨t, ht, tp, t2, out, tm, tr⟩ := complete hc 353 start 1221 u ui receipt
  have keep := fun (x : Word) (hx : x.toNat < 0xfff970 ∨ 0xfffa70 ≤ x.toNat) => (tm x hx).trans (um x)
  refine ⟨t,st.trans ht,tp,t2,?_,?_,keep,ur.trans tr (fun _ h => h) (fun _ h => h)⟩
  · have bh := hin.of_getMem_eq (t := t) (fun x hx => keep x (.inr (by omega)))
    intro i hi
    have d := bh (24+i) (by omega)
    rw [show 0xfffe10 + (24+i) = 0xfffe28+i by omega] at d
    have chk : ∀ j < 472, bootData.getD (24+j) 0#8 = vfData.getD j 0#8 := by decide +kernel
    exact d.trans (chk i hi)
  · have chk : ∀ k < 32, ∀ b < 8,
        label (8*k+b) = extractByte (bytesToWordLE ((mtBytes.drop (8*k)).take 8)) b := by decide +kernel
    intro k hk
    apply wordOfBytes _ _ (by omega) (by omega)
    intro b hb
    rw [Nat.add_assoc]
    exact (out (8*k+b) (by omega)).trans (chk k hk b hb)

theorem run {image : Image} {R : Word} (hc : CodeAt image R words)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffe10#64) (hin : BootAt s) :
    ∃ t, Steps image s 1223 1223 t ∧ t.pc = R + 60#64 ∧ t.getReg .x2 = 0xfffe28#64 ∧ LebAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      (∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2,.x5,.x6,.x7,.x28] s t := by
  have st := symRun_reloc initRun initIndep (CodeAt.sub hc 0 2 (by decide)) s
    (by simpa using hpc) trivial
  let u := initRun.res.st.toState s (initRun.res.pc.eval s + ((R+0#64)-0x1000#64))
  have um : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil initMem s u.pc
  have ur : Kept s u := SymState.regsPreserved initPres s u.pc
  have ui : Inv R start u := by
    refine ⟨?_,hsp,fun _ => ?_,rfl,fun h => False.elim (h rfl),fun h => False.elim (h rfl),
      fun k hk => (um _).trans (readInput hin k hk),fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    · change initRun.res.pc.eval s + ((R+0#64)-0x1000#64) = R+8#64
      simp only [initRun.res,E.eval]; bv_omega
    · change s.getReg .x2 + 0xfffffffffffffaf1#64 = 0xfff901#64
      rw [hsp]; decide
  exact finish (bodyOfFull hc) hin st um ur ui

def shortInitWords : List (BitVec 32) := words.take 1
shrincs_block r5Init := symRun {} shortInitWords 0x2550#64 2

/-- Short verify bootstrap. Sign still uses the general two-instruction entry.
    The caller supplies x28 = 0 from the actual loader. -/
theorem runShort {image : Image}
    (head : CodeAt image 0x2550#64 shortInitWords) (hc : BodyAt image 0x254c#64)
    (s : MachineState) (hpc : s.pc = 0x2550#64) (hsp : s.getReg .x2 = 0xfffe10#64)
    (hzero : s.getReg .x28 = 0#64) (hin : BootAt s) :
    ∃ t, Steps image s 1222 1222 t ∧ t.pc = 0x2588#64 ∧ t.getReg .x2 = 0xfffe28#64 ∧ LebAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      (∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2,.x5,.x6,.x7,.x28] s t := by
  have st := symRun_sound r5Init head s hpc trivial
  let u := r5Init.res.toState s
  have um : ∀ x, u.getMem x = s.getMem x := fun _ => rfl
  have ur : Kept s u := SymState.regsPreserved (by decide) s u.pc
  have ui : Inv 0x254c#64 start u := by
    refine ⟨rfl, hsp, fun _ => ?_, hzero, fun h => False.elim (h rfl),
      fun h => False.elim (h rfl), fun k hk => (um _).trans (readInput hin k hk),
      fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    change s.getReg .x2 + 0xfffffffffffffaf1#64 = 0xfff901#64
    rw [hsp]; decide
  exact finish hc hin st um ur ui

end ShrincsGolfCandidate.S2769.Machine.MtExpand
