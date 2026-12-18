-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk starts at 0xfff910 (0x600 higher: the rank part is 1,536 bytes shorter) and the decoder moved up by 56 words to 0x33e4; its addresses follow.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Yukon, 2026-12-16. Expand the verifier fold dictionary in place.
-- Word framing adapted from PiHiker's RankMemory and RankBytes and
-- matejbester's SrRead (PR 974). All checks use the Lean kernel.
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.Machine.Lz

namespace ShrincsGolfCandidate.S2769.Machine.VTape

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive
open Lz (W)

set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

namespace Dict

def src (i : Nat) := 0xfff984 + 2*i
def dst (i : Nat) := 0xfff7e8 + 4*i

def key (i : Nat) : Word :=
  let a := 116 + 2*i
  let m := bytesToWordLE ((payload.drop (8*(a/8))).take 8)
  (extractHalfword m (a%8/2)).zeroExtend 64

def decode (x : Word) : Word :=
  let y := (x &&& 63#64) <<< (3 : Nat)
  ((x >>> (6 : Nat)) <<< (16 : Nat)) + (y + (y <<< (3 : Nat))) + 0x3608#64

def value (i : Nat) : Word := if key i = 0#64 then 0 else decode (key i)
def price (i : Nat) : Nat := if key i = 0#64 then 2 else 10
def bill : Nat → Nat
  | 0 => 0
  | n+1 => bill n + (price n + 1 + 3)

theorem bill_eq : bill 206 = 2756 := by decide +kernel

def out := wordsLE (FoldStream.cells.drop 55)
def expected (j : Nat) := bytesToWordLE ((out.drop (8*j)).take 8)

theorem verified (j : Nat) (hj : j < 103) :
    (value (2*j)).truncate 32 = extractWord32 (expected j) 0 ∧
    (value (2*j+1)).truncate 32 = extractWord32 (expected j) 1 := by
  have checked : (List.range 103).all (fun k => decide (
      (value (2*k)).truncate 32 = extractWord32 (expected k) 0 ∧
      (value (2*k+1)).truncate 32 = extractWord32 (expected k) 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked j (List.mem_range.mpr hj))

def read (s : MachineState) (p : Nat) := s.getWord32 (W p)

structure Frame (a b : Nat) (s t : MachineState) : Prop where
  slot : ∀ i, i%4=0 → i+4 ≤ MEMORY_BYTES → (i < a ∨ b ≤ i) → read t i = read s i
  mem : ∀ q : Word, (q.toNat < a-a%8 ∨ b ≤ q.toNat) → t.getMem q = s.getMem q

private theorem halves (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 0 = v ∧
    extractWord32 (replaceWord32 w 1 v) 1 = v ∧
    extractWord32 (replaceWord32 w 1 v) 0 = extractWord32 w 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp [extractWord32, replaceWord32, hi,
      show 32+i < 64 by omega, show i < 64 by omega]
  · rw [show 4294967295#64 = (BitVec.allOnes 32).zeroExtend 64 by rfl]
    rw [BitVec.zeroExtend, BitVec.getElem_setWidth]
    simp
  · rw [show 4294967295#32 = BitVec.allOnes 32 by rfl]
    simp only [BitVec.getElem_allOnes, implies_true]

private theorem keepHigh (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 1 = extractWord32 w 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractWord32, replaceWord32, hi, show 32+i < 64 by omega, show i < 64 by omega,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
  rw [BitVec.getElem_not, BitVec.zeroExtend, BitVec.getElem_setWidth]
  simp

theorem put (s : MachineState) (p : Nat) (v : BitVec 32)
    (ha : p%4 = 0) (hz : p+4 ≤ MEMORY_BYTES) :
    let t := s.setWord32 (W p) v
    read t p = v ∧ Frame p (p+4) s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have pt : (W p).toNat = p := bv_ofNat_toNat_of_lt (by omega)
  intro t
  have off : p%8/4=0 ∨ p%8/4=1 := by omega
  refine ⟨?_,?_,?_⟩
  · simp only [read,t,MachineState.getWord32,MachineState.setWord32,
      MachineState.getMem_setMem_eq,byteOffset_eq,pt]
    rcases off with e|e <;> rw [e]
    · exact (halves _ _).1
    · exact (halves _ _).2.1
  · intro i hi hn ho
    have it : (W i).toNat = i := bv_ofNat_toNat_of_lt (by omega)
    simp only [read,t,MachineState.getWord32,MachineState.setWord32,byteOffset_eq,pt,it]
    by_cases he : alignToDword (W i) = alignToDword (W p)
    · have back := congrArg BitVec.toNat he
      rw [alignToDword_toNat,alignToDword_toNat,pt,it] at back
      rw [he,MachineState.getMem_setMem_eq]
      rcases off with e|e
      · rw [e,show i%8/4=1 by omega,keepHigh]
      · rw [e,show i%8/4=0 by omega,(halves _ _).2.2]
    · rw [MachineState.getMem_setMem_ne he]
  · intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,← BitVec.toNat_inj,alignToDword_toNat,pt]
    omega

private theorem half32 (w : Word) (d : Nat) (hd : d < 8) :
    (extractHalfword w (d/2)).toNat =
    (extractWord32 w (d/4)).toNat / 2^(16*(d%4/2)) % 65536 := by
  interval_cases d <;>
    simp [extractHalfword, extractWord32, BitVec.toNat_ushiftRight] <;> omega

private theorem unique (w v : Word)
    (lo : extractWord32 w 0 = extractWord32 v 0)
    (hi : extractWord32 w 1 = extractWord32 v 1) : w = v := by
  have a := congrArg BitVec.toNat lo
  have b := congrArg BitVec.toNat hi
  simp [extractWord32,BitVec.toNat_ushiftRight] at a b
  apply BitVec.eq_of_toNat_eq
  omega


variable {s t : MachineState} {i : Nat} {im : Image}

structure Data (s : MachineState) (i : Nat) : Prop where
  wrote : ∀ j < i, read s (dst j) = (value j).truncate 32
  next : ∀ j, i ≤ j → j < 206 → (s.getHalfword (W (src j))).zeroExtend 64 = key j

theorem initial (ld : DataAt payload 0xfff910 s) : Data s 0 := by
  refine ⟨by intro j hj; omega,?_⟩
  intro j _ hj
  have sl : (W (src j)).toNat = src j := bv_ofNat_toNat_of_lt (by unfold src; omega)
  have align : alignToDword (W (src j)) = W (0xfff910+8*((116+2*j)/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,sl,bv_ofNat_toNat_of_lt (by omega)]
    unfold src; omega
  have len : payload.length = 528 := by decide +kernel
  rw [MachineState.getHalfword,align,byteOffset_eq,sl,ld _ (by rw [len]; omega),
      show src j % 8 = (116+2*j)%8 by unfold src; omega]
  rfl

theorem Data.keep (d : Data s i) (h : ∀ q, t.getMem q = s.getMem q) : Data t i := by
  constructor
  · intro j hj
    simp only [read,MachineState.getWord32,h]
    exact d.wrote j hj
  · intro j lo hi
    simp only [MachineState.getHalfword,h]
    exact d.next j lo hi

/-- The store and the last unread LHU can share a dword. They are
    always in distinct 32-bit slots, even on the penultimate pass. -/
theorem Data.step (d : Data s i) (hi : i < 206)
    (write : read t (dst i) = (value i).truncate 32)
    (fr : Frame (dst i) (dst i+4) s t) : Data t (i+1) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  constructor
  · intro j hj
    by_cases eq : j = i
    · exact eq.symm ▸ write
    · exact (fr.slot (dst j) (by unfold dst; omega) (by unfold dst; omega)
        (.inl (by unfold dst; omega))).trans (d.wrote j (by omega))
  · intro j lo hj
    have keep := fr.slot (src j - src j%4) (by unfold src; omega)
      (by unfold src; omega) (.inr (by unfold src dst; omega))
    have h : t.getHalfword (W (src j)) = s.getHalfword (W (src j)) := by
      have sl : (W (src j)).toNat = src j := bv_ofNat_toNat_of_lt (by unfold src; omega)
      have al : (W (src j-src j%4)).toNat = src j-src j%4 :=
        bv_ofNat_toNat_of_lt (by unfold src; omega)
      have ae : alignToDword (W (src j-src j%4)) = alignToDword (W (src j)) := by
        apply BitVec.eq_of_toNat_eq
        rw [alignToDword_toNat,alignToDword_toNat,sl,al]; omega
      simp only [read,MachineState.getWord32,ae,byteOffset_eq,al,
        show (src j-src j%4)%8/4=src j%8/4 by omega] at keep
      apply BitVec.eq_of_toNat_eq
      simp only [MachineState.getHalfword,byteOffset_eq,sl,
        half32 _ (src j%8) (by omega),keep]
    rw [h]
    exact d.next j (by omega) hj

theorem Data.result (d : Data s 206) : DataAt out 0xfff7e8 s := by
  intro j hj
  have len : out.length = 824 := by rw [out,wordsLE_length,List.length_drop,FoldStream.cells_len]
  rw [len] at hj
  have lo := d.wrote (2*j) (by omega)
  have hi := d.wrote (2*j+1) (by omega)
  have cv := verified j (by omega)
  have a (k : Nat) (hk : k < 206) : (W (dst k)).toNat = dst k :=
    bv_ofNat_toNat_of_lt (by unfold dst; omega)
  have eq (k : Nat) (hk : k < 206) (he : k/2=j) :
      alignToDword (W (dst k)) = W (0xfff7e8+8*j) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,a k hk,bv_ofNat_toNat_of_lt (by omega)]
    unfold dst; omega
  rw [read,MachineState.getWord32,eq _ (by omega) (by omega),byteOffset_eq,a _ (by omega),
    show dst (2*j)%8/4 = 0 by unfold dst; omega] at lo
  rw [read,MachineState.getWord32,eq _ (by omega) (by omega),byteOffset_eq,a _ (by omega),
    show dst (2*j+1)%8/4 = 1 by unfold dst; omega] at hi
  exact unique _ _ (lo.trans cv.1) (hi.trans cv.2)

shrincs_block setupBlock := symRun {} ((dictionary.drop 0).take 2) 0x342c#64 2
shrincs_block mathBlock := symRun {} ((dictionary.drop 4).take 8) 0x343c#64 8
shrincs_block advanceBlock := symRun {} ((dictionary.drop 13).take 3) 0x3460#64 3
shrincs_block doneBlock := symRun {} ((dictionary.drop 16).take 1) 0x346c#64 1

structure Regs (s : MachineState) (i : Nat) : Prop where
  sp : s.getReg .x2 = W 0xfff630
  base : s.getReg .x11 = 0x3608#64
  dest : s.getReg .x10 = W (dst i)
  ptr : s.getReg .x28 = W (src i)

def pos (i : Nat) : Word := if i=206 then 0x346c#64 else 0x3434#64

theorem load (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3434)
    (hi : i < 206) (r : Regs s i) (d : Data s i) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = 0x3438 ∧ Regs u i ∧
      u.getReg .x6 = key i ∧ ∀ q, u.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.LHU .x6 .x28 0)) :=
    (CodeAt.fetch_at hc 2 0x000e5303#32 rfl s hp).trans rfl
  have addr : s.getReg .x28 + signExtend12 0#12 = W (src i) := by
    rw [r.ptr]; exact BitVec.add_zero _
  have acc : accessValid (W (src i)) 2 = true := by
    have hm : MEMORY_BYTES = 2^24 := rfl
    unfold src
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let u := (s.setReg .x6 ((s.getHalfword (W (src i))).zeroExtend 64)).setPC (s.pc+4)
  have st : ordinaryStep s (.base (.LHU .x6 .x28 0)) = some u := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,u]
  refine ⟨u,Steps.step hf st (Steps.refl _),?_,⟨r.sp,r.base,r.dest,r.ptr⟩,?_,fun _ => rfl⟩
  · change s.pc+4 = _
    rw [hp]; rfl
  · exact d.next i le_rfl hi

theorem front (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3434)
    (hi : i < 206) (r : Regs s i) (d : Data s i) :
    ∃ u, Steps im s (price i) (price i) u ∧ u.pc = 0x345c ∧ Regs u i ∧
      u.getReg .x6 = value i ∧ ∀ q, u.getMem q = s.getMem q := by
  obtain ⟨v,sv,pv,rv,x,m⟩ := load hc hp hi r d
  have hf : fetch im v = some (.base (.BEQ .x6 .x0 36)) :=
    (CodeAt.fetch_at hc 3 0x02030263#32 rfl v pv).trans rfl
  let w := v.setPC (if key i = 0#64 then 0x345c else 0x343c)
  have br : Steps im v 1 1 w := by
    refine Steps.step hf ?_ (Steps.refl _)
    change some (if (v.getReg .x6 == 0#64) = true then v.setPC (v.pc+36)
      else v.setPC (v.pc+4)) = some w
    simp only [x,beq_iff_eq,pv,w]
    split <;> rfl
  by_cases z : key i = 0#64
  · rw [price,if_pos z,value,if_pos z]
    exact ⟨w,sv.trans br,if_pos z,⟨rv.sp,rv.base,rv.dest,rv.ptr⟩,x.trans z,m⟩
  · rw [price,if_neg z,value,if_neg z]
    have pw : w.pc = 0x343c := if_neg z
    have run := symRun_sound mathBlock (CodeAt.sub hc 4 8 (by decide)) w pw trivial
    refine ⟨_,(sv.trans br).trans run,rfl,⟨rv.sp,rv.base,rv.dest,rv.ptr⟩,?_,m⟩
    have w6 : w.getReg .x6 = key i := x
    have w11 : w.getReg .x11 = 0x3608#64 := rv.base
    simp only [Result.toState,SymState.toState_getReg,mathBlock.res,RegFile.get,RegFile.set,
      E.eval,BinOp.eval,w6,w11]
    rfl

theorem store (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x345c)
    (hi : i < 206) (r : Regs s i) (x : s.getReg .x6 = value i) (d : Data s i) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x3460 ∧ Regs t i ∧ Data t (i+1) ∧
      MemEqOutside [(0xfff7e8,0xfffb20)] s t := by
  have hf : fetch im s = some (.base (.SW .x10 .x6 0)) :=
    (CodeAt.fetch_at hc 12 0x00652023#32 rfl s hp).trans rfl
  have addr : s.getReg .x10 + signExtend12 0#12 = W (dst i) := by
    rw [r.dest]; exact BitVec.add_zero _
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (W (dst i)) 4 = true := by
    unfold dst
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let t := (s.setWord32 (W (dst i)) ((value i).truncate 32)).setPC (s.pc+4)
  have st : ordinaryStep s (.base (.SW .x10 .x6 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,t,x]
  obtain ⟨wr,fr⟩ := put s (dst i) ((value i).truncate 32)
    (by unfold dst; omega) (by unfold dst; omega)
  refine ⟨t,Steps.step hf st (Steps.refl _),?_,⟨r.sp,r.base,r.dest,r.ptr⟩,?_,?_⟩
  · change s.pc+4 = _
    rw [hp]; rfl
  · exact d.step hi wr ⟨fr.slot,fr.mem⟩
  · intro q hq
    apply fr.mem
    have bound := hq (0xfff7e8,0xfffb20) (List.mem_singleton.mpr rfl)
    dsimp only at bound
    unfold dst; omega

theorem advance (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3460)
    (hi : i < 206) (r : Regs s i) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pos (i+1) ∧ Regs t (i+1) ∧
      ∀ q, t.getMem q = s.getMem q := by
  have run := symRun_sound advanceBlock (CodeAt.sub hc 13 3 (by decide)) s hp trivial
  have a : s.getReg .x28 + 2#64 = W (src (i+1)) := by
    rw [r.ptr,show src (i+1) = src i+2 by unfold src; omega]
    exact bv_ofNat_add _ 2
  have b : s.getReg .x10 + 4#64 = W (dst (i+1)) := by
    rw [r.dest,show dst (i+1) = dst i+4 by unfold dst; omega]
    exact bv_ofNat_add _ 4
  have done : s.getReg .x28 + 2#64 = s.getReg .x10 + 4#64 ↔ i+1 = 206 := by
    rw [a,b,← BitVec.toNat_inj]
    unfold src dst
    rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨_,run,?_,⟨r.sp,r.base,b,a⟩,fun _ => rfl⟩
  change (if s.getReg .x28 + 2#64 != s.getReg .x10 + 4#64 then 0x3434#64 else 0x346c#64)
    = pos (i+1)
  simp only [bne_iff_ne,ne_eq,done,ite_not,pos]

theorem loop (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3434)
    (r : Regs s 0) (d : Data s 0) (n : Nat) (hn : n ≤ 206) :
    ∃ t, Steps im s (bill n) (bill n) t ∧ t.pc = pos n ∧ Regs t n ∧ Data t n ∧
      MemEqOutside [(0xfff7e8,0xfffb20)] s t := by
  induction n with
  | zero => exact ⟨s,Steps.refl _,hp,r,d,MemEqOutside.refl _ _⟩
  | succ n ih =>
    obtain ⟨u,su,pu,ru,du,mu⟩ := ih (by omega)
    rw [pos,if_neg (by omega)] at pu
    obtain ⟨v,uv,pv,rv,x,mv⟩ := front hc pu hn ru du
    obtain ⟨w,vw,pw,rw',dw,mw⟩ := store hc pv hn rv x (du.keep mv)
    obtain ⟨t,wt,pt,rt,mt⟩ := advance hc pw hn rw'
    refine ⟨t,su.trans ((uv.trans vw).trans wt),pt,rt,dw.keep mt,?_⟩
    exact fun q hq => (mt q).trans ((mw q hq).trans ((mv q).trans (mu q hq)))

end Dict

theorem dict_run {im : Image} {s : MachineState}
    (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x342c)
    (hr : s.getReg .x2 = W 0xfff630) (h10 : s.getReg .x10 = W 0xfff7e8)
    (h28 : s.getReg .x28 = W 0xfff984) (ld : DataAt payload 0xfff910 s) :
    ∃ t, Steps im s 2759 2759 t ∧ t.pc = 0x30d8 ∧ t.getReg .x2 = W 0xfff630 ∧
      DataAt (wordsLE (FoldStream.cells.drop 55)) 0xfff7e8 t ∧
      MemEqOutside [(0xfff7e8,0xfffb20)] s t := by
  have pre := symRun_sound Dict.setupBlock (CodeAt.sub hc 0 2 (by decide)) s hp trivial
  let u := Dict.setupBlock.res.toState s
  have r : Dict.Regs u 0 := ⟨hr,rfl,h10,h28⟩
  have d : Dict.Data u 0 := (Dict.initial ld).keep (fun _ => rfl)
  obtain ⟨v,uv,pv,rv,dv,m⟩ := Dict.loop hc rfl r d 206 le_rfl
  rw [Dict.bill_eq] at uv
  have endPC : v.pc = 0x346c := pv
  have post := symRun_sound Dict.doneBlock (CodeAt.sub hc 16 1 (by decide)) v endPC trivial
  refine ⟨_,(pre.trans uv).trans post,rfl,rv.sp,?_,?_⟩
  · exact fun i hi => dv.result i hi
  · exact fun q hq => m q hq

end ShrincsGolfCandidate.S2769.Machine.VTape
