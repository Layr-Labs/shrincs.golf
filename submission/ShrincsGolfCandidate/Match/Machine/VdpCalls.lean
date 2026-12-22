-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): rows call the block start; a row call costs `quadCost + 9 + copyCost`
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): a row call costs `quadCost w p k + 11` + the copy; every row and group lemma takes `Zero` for the rows it writes (`zero_keep`).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): a row call costs 2,676 + the copy (was 2,786): the quad loop stops at an end pointer; `evaluate_regs` takes `QuadRegs`.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Cost and composition for a row computed four cells at a time and a copied prefix.
import ShrincsGolfCandidate.Match.Machine.VdpRoutines

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000




open Row2
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

def preCode : List (BitVec 32) := [0xf9c15503#32, 0x00210113#32, 0x00955613#32, 0x00361613#32, 0x40c58633#32, 0x1ff57513#32, 0x00058413#32, 0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0xde068713#32, 0x00000793#32, 0x00351813#32, 0x00048513#32, 0x010484b3#32]
def testCode : List (BitVec 32) := [0xf7611ee3#32]
def returnCode : List (BitVec 32) := [0x00008067#32]
shrincs_block preBlock := symRun {} (preCode.drop 1) 0x2b50#64 14
shrincs_block testBlock := symRun {} testCode 0x2bd0#64 1
shrincs_block retBlock := symRun {} returnCode 0x2bd4#64 1

structure Engine (im : Image) : Prop where
  pre : CodeAt im 0x2b4c preCode
  scan : CodeAt im 0x2b88 Row2.loop
  test : CodeAt im 0x2bd0 testCode
  ret : CodeAt im 0x2bd4 returnCode

def ptr (j : Nat) := W (0xfffcf4+2*j)
def half (j : Nat) := extractHalfword (bytesToWordLE ((rowDisk.drop (8*(j/4))).take 8)) (j%4)
def Stream (s : MachineState) := ∀ j < 24, s.getHalfword (W (0xfffc90+2*j)) = half j

theorem stream_keep {s t : MachineState} (h : Stream s)
    (m : ∀ x : Word, 0xffcf70 ≤ x.toNat → t.getMem x = s.getMem x) : Stream t := by
  intro j hj
  rw [← h j hj]
  unfold MachineState.getHalfword
  rw [m _ (by rw [alignToDword_toNat,W,bv_ofNat_toNat_of_lt (by omega)];omega)]

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl
theorem step_lhu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LHU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = BitVec.ofNat 64 a) (ha : a % 2 = 0) (hz : a + 2 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU rd rs off)) =
      some ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc]
  exact Steps.step hf step (Steps.refl _)


variable {im : Image} {s : MachineState} {j w p k d : Nat}

def Encoded (j w p k : Nat) : Prop :=
  let x := (half j).zeroExtend 64
  (x >>> ((9#64).toNat % 64)) <<< ((3#64).toNat % 64) = W (8*widthAt w p k) ∧
  (x &&& 511#64) <<< ((3#64).toNat % 64) = W (8*dpSpan w p (k+1)) ∧
  dpSpan w p (k+1) ≤ 2*Row2.pairs w p (k+1)

theorem launch (hc : Engine im) (hp : s.pc = 0x2b4c) (enc : Encoded j w p k)
    (hj : j < 24) (hs : Stream s) (h2 : s.getReg .x2 = ptr j)
    (ha : s.getReg .x11 = W (scratch k)) (hd : s.getReg .x9 = W d) (lim : w ≤ 54) (hk : k < 11) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = 0x2b88 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = ptr (j+1) ∧
      t.getReg .x7 = s.getReg .x7 ∧ t.getReg .x22 = s.getReg .x22 ∧
      t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      Regs t (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1)) d (scratch k+3552) 0 ∧
      ∀ x, t.getMem x = s.getMem x := by
  have hf : fetch im s = some (.base (.LHU .x10 .x2 0xf9c#12)) := by
    rw [CodeAt.fetch_at hc.pre 0 0xf9c15503#32 rfl s (by rw [hp];rfl)];rfl
  have su := step_lhu hf (a:=0xfffc90+2*j) (by
    rw [h2,ptr,W,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm _ (signExtend12 _),← BitVec.add_assoc,BitVec.ofNat_add]
    rfl) (by omega) (by unfold MEMORY_BYTES;omega)
  let u := (s.setReg .x10 ((s.getHalfword (W (0xfffc90+2*j))).zeroExtend 64)).setPC (s.pc+4)
  have u10 : u.getReg .x10 = (half j).zeroExtend 64 := by
    simp only [u,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0),hs j hj]
  have up : u.pc = 0x2b50 := by change s.pc+4 = _;rw [hp];rfl
  have u11 : u.getReg .x11 = W (scratch k) := ha
  have u9 : u.getReg .x9 = W d := hd
  have u2 : u.getReg .x2 = ptr j := h2
  have hc' : CodeAt im 0x2b50 (preCode.drop 1) := CodeAt.sub hc.pre 1 14 (by decide)
  let t := preBlock.res.toState u
  have ut : Steps im u 14 14 t := symRun_sound preBlock hc' u up trivial
  have dst : u.getReg .x11 + 4096#64 = W (scratch (k+1)) := by
    rw [u11,bv_ofNat_add (scratch k) 4096,show scratch k + 4096 = scratch (k+1) by unfold scratch;omega]
  refine ⟨t,su.trans ut,rfl,rfl,?_,rfl,rfl,?_,dst,⟨ha,?_,dst,hd,?_,rfl⟩,fun _ => rfl⟩
  · change u.getReg .x2 + 2#64 = _
    rw [u2,ptr,ptr,bv_ofNat_add _ 2,show 0xfffcf4+2*j+2 = 0xfffcf4+2*(j+1) by omega]
  · simp only [t,Result.toState_getReg,preBlock.res,RegFile.get,E.eval,BinOp.eval,u9,u10,enc.2.1,W,bv_ofNat_add]
  · have hb : widthAt w p k ≤ 54 := by unfold widthAt;split <;> omega
    simp only [t,Result.toState_getReg,preBlock.res,RegFile.get,E.eval,BinOp.eval,u11,u10,enc.1]
    exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
  · change u.getReg .x11 + 3552#64 = _
    rw [u11];exact bv_ofNat_add _ 3552

def runCost (w p k : Nat) := 15 + pairCost w p k + 1
def chunks (w p lo : Nat) : Nat → List Byte
  | 0 => []
  | n+1 => chunks w p lo n ++ segment w p (lo+n+1)

def groupCost (w p lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => groupCost w p lo n + runCost w p (lo+n)

theorem chunks_pack (w p lo n : Nat) :
    dpPack w p (widths w p (lo+n)) =
      dpPack w p (widths w p lo) ++ chunks w p lo n := by
  induction n with
  | zero => rw [chunks,Nat.add_zero,List.append_nil]
  | succ n ih =>
    rw [← Nat.add_assoc,widths_succ,dpPack,widths_length,ih,chunks,← List.append_assoc]
    congr 1
    unfold DpBoot.segment DpBoot.last
    rw [widths_succ,dpRows,List.getLastD_concat]

theorem chunks_size (w p lo n : Nat) :
    8*dpStart w p (lo+n+1) = 8*dpStart w p (lo+1) + (chunks w p lo n).length := by
  have h := congrArg List.length (chunks_pack w p lo n)
  rw [List.length_append,dpPack_length,dpPack_length,widths_length,widths_length] at h
  exact h

theorem keep_data {xs : List Byte} {base : Nat} {s t : MachineState} (h : DataAt xs base s)
    (keep : ∀ x, base ≤ x.toNat → x.toNat < base+xs.length → t.getMem x = s.getMem x)
    (ub : base+xs.length ≤ MEMORY_BYTES) : DataAt xs base t := by
  intro i hi
  rw [keep]
  · exact h i hi
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ub;omega)]
    omega
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ub;omega)]
    omega


theorem ptr_eq {a b : Nat} (ha : a ≤ 24) (hb : b ≤ 24) : ptr a = ptr b ↔ a = b := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [ptr,W,bv_ofNat_toNat_of_lt (show 0xfffcf4+2*a < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show 0xfffcf4+2*b < 2^64 by omega)] at e
    omega
  · exact congrArg ptr

theorem one_row {e : Nat} (hc : Engine im) (hp : s.pc = 0x2b4c) (enc : Encoded j w p k)
    (hj : j < 24) (hs : Stream s) (h2 : s.getReg .x2 = ptr j)
    (he : e ≤ 24) (h22 : s.getReg .x22 = ptr e)
    (ha : s.getReg .x11 = W (scratch k)) (hd : s.getReg .x9 = W d)
    (h : CellRow s w p k) (pad : Pad s) (zr : Zero s (k+1) (2*Row2.pairs w p (k+1)))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+3552 ≤ 0xffcf70) :
    ∃ t, Steps im s (runCost w p k) (runCost w p k) t ∧ t.pc = (if j+1=e then 0x2bd4 else 0x2b4c) ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = ptr (j+1) ∧
      t.getReg .x7 = s.getReg .x7 ∧ t.getReg .x22 = ptr e ∧
      t.getReg .x9 = W (d+8*dpSpan w p (k+1)) ∧ t.getReg .x11 = W (scratch (k+1)) ∧
      CellRow t w p (k+1) ∧ Pad t ∧ DataAt (segment w p (k+1)) d t ∧
      MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,0xffcf70)] s t := by
  obtain ⟨u,su,up,u1,u2,u7,u22,u9,u11,ur,um⟩ := launch hc hp enc hj hs h2 ha hd lim hk
  obtain ⟨v,uv,vp,r,vw,vz,vd,vm⟩ := Row2.build hc.scan up ur
    (fun i hi => (um _).trans (h i hi)) (fun j a i b c => (um _).trans (pad j a i b c))
    (fun i a b => (um _).trans (zr i a b)) hw lim hk ad dl du enc.2.2
  let t := testBlock.res.toState v
  have vt : Steps im v 1 1 t := symRun_sound testBlock hc.test v vp trivial
  have v2 := (r .x2 (by decide)).trans u2
  have v22 := (r .x22 (by decide)).trans (u22.trans h22)
  refine ⟨t,(su.trans uv).trans vt,?_,(r .x1 (by decide)).trans u1,v2,(r .x7 (by decide)).trans u7,
    v22,(r .x9 (by decide)).trans u9,(r .x11 (by decide)).trans u11,
    fun i hi => vw i hi,fun j a i b c => vz j a i b c,fun i hi => vd i hi,
    fun q hq => (vm q hq).trans (um q)⟩
  simp only [t,Result.toState,SymState.toState_pc,testBlock.res,E.eval,CmpOp.eval,bne_iff_ne,
    v2,v22,ne_eq,ptr_eq (by omega : j+1 ≤ 24) he]
  split_ifs <;> rfl

private theorem older {u t : MachineState} {j r d w p : Nat}
    (f : MemEqOutside [(scratch r,scratch r+3552),(d,0xffcf70)] u t)
    (h : CellRow u w p j) (hj : j < r) (hr : r ≤ 11) (hd : 0xff4a40 ≤ d) :
    CellRow t w p j := by
  intro i hi
  have := f (W (scratch j + 8*i))
  rw [this]
  · exact h i hi
  · rw [List.forall_mem_cons]
    simp only [List.forall_mem_cons,W,bv_ofNat_toNat_of_lt (n := scratch j + 8*i) (by unfold scratch;omega)]
    exact ⟨Or.inl (by unfold scratch;omega),Or.inl (by unfold scratch;omega),by simp⟩

/-- Yukon V-r: a later row's zero tail survives the rows before it. -/
theorem zero_keep {s t : MachineState} {m L lo n d : Nat} (z : Zero s m L)
    (f : MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,0xffcf70)] s t)
    (hm : lo+n < m) (hm' : m ≤ 11) (hd : 0xff4a40 ≤ d) : Zero t m L := by
  intro i h1 h2
  have := f (W (scratch m + 8*i))
  rw [this]
  · exact z i h1 h2
  · simp only [List.forall_mem_cons,W,bv_ofNat_toNat_of_lt (n := scratch m + 8*i) (by unfold scratch;omega)]
    exact ⟨Or.inr (by unfold scratch;omega),Or.inl (by unfold scratch;omega),by simp⟩


private theorem extend {s u t : MachineState} {lo n d len : Nat}
    (a : MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,0xffcf70)] s u)
    (b : MemEqOutside [(scratch (lo+n+1),scratch (lo+n+1)+3552),(d+len,0xffcf70)] u t) :
    MemEqOutside [(scratch (lo+1),scratch (lo+(n+1))+3552),(d,0xffcf70)] s t := by
  intro x hx
  simp at hx
  have l : scratch (lo+1) ≤ scratch (lo+n+1) := by unfold scratch;omega
  have r : scratch (lo+n)+3552 ≤ scratch (lo+(n+1))+3552 := by unfold scratch;omega
  refine (b x ?_).trans (a x ?_)
  · simp only [List.forall_mem_cons]
    exact ⟨hx.1.imp_left (fun h => lt_of_lt_of_le h l),
      hx.2.imp_left (fun h => lt_of_lt_of_le h (Nat.le_add_right ..)),by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨hx.1.imp_right (fun h => le_trans r h),hx.2,by simp⟩

/-- At each branch the permanent pointer marks a completed prefix. The next
write may use the *whole* suffix, even when overwriting an earlier overrun. -/
theorem rows (he : Engine im) {w p lo d b e : Nat}
    (n : Nat) {s : MachineState} (calls : ∀ i < n, Encoded (b+i) w p (lo+i))
    (room : ∀ i < n, d+(chunks w p lo i).length+3552 ≤ 0xffcf70)
    (hp : s.pc = 0x2b4c) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hs : Stream s) (h2 : s.getReg .x2 = ptr b) (h22 : s.getReg .x22 = ptr e)
    (be : b < e) (ee : e ≤ 24) (ne : b+n ≤ e)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n, Zero s (lo+j+1) (2*Row2.pairs w p (lo+j+1))) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n ≤ 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d) :
    ∃ t, Steps im s (groupCost w p lo n) (groupCost w p lo n) t ∧
      t.pc = (if b+n=e then 0x2bd4 else 0x2b4c) ∧ t.getReg .x11 = W (scratch (lo+n)) ∧
      t.getReg .x9 = W (d+(chunks w p lo n).length) ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = ptr (b+n) ∧
      t.getReg .x7 = s.getReg .x7 ∧ t.getReg .x22 = ptr e ∧
      (∀ j, lo ≤ j → j ≤ lo+n → CellRow t w p j) ∧ Pad t ∧ DataAt (chunks w p lo n) d t ∧
      MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,0xffcf70)] s t := by
  induction n with
  | zero =>
    refine ⟨s,Steps.refl _,?_,r,q,rfl,h2,rfl,h22,?_,pad,?_,fun _ _ => rfl⟩
    · rw [if_neg (by omega)];exact hp
    · intro j hj hj'
      rwa [show j = lo by omega]
    · intro i hi; change 8*i < 0 at hi; omega
  | succ n ih =>
    have du := room n (by omega)
    have al : (chunks w p lo n).length%8 = 0 := by have := chunks_size w p lo n; omega
    obtain ⟨u,su,up,ur,uq,u1,u2,u7,u22,uh,uz,ut,um⟩ :=
      ih (fun i hi => calls i (by omega)) (fun i hi => room i (by omega)) (by omega)
        (fun j hj => zs j (by omega)) (by omega)
    rw [if_neg (by omega)] at up
    have us := stream_keep hs (t:=u) (fun x hx => um x (by simp [scratch];omega))
    obtain ⟨t,step,tp,t1,t2,t7,t22,tq,tr,th,tz,td,tm⟩ :=
      one_row he up (calls n (by omega)) (by omega) us u2 ee u22 ur uq (uh _ (by omega) le_rfl) uz
        (zero_keep (zs n (by omega)) um (by omega) (by omega) dl) hw lim (by omega)
        (by omega) (by omega) du
    have before : DataAt (chunks w p lo n) d t := by
      apply keep_data ut _ (by unfold MEMORY_BYTES;omega)
      intro x hx hx'
      apply tm
      simp [scratch]
      omega
    have both := joinData before td rfl al
    refine ⟨t,su.trans step,tp,tr,?_,t1.trans u1,t2,t7.trans u7,t22,?_,tz,both,?_⟩
    · rw [chunks,List.length_append,segment_length hw,← Nat.add_assoc]
      exact tq
    · intro j hj hj'
      by_cases a : j = lo+n+1
      · rwa [a]
      · exact older tm (uh j hj (by omega)) (by omega) (by omega) (by omega)
    · exact extend um tm

end ShrincsGolfCandidate.S2769.Machine.Vdp
