-- Modified 2026-12-16 by PiHiker. Load each run and the two indexed halfwords.
import ShrincsGolfCandidate.Match.Machine.RankPairs
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

abbrev Cell := BitVec 32

def low (c : Cell) : Cell := (c.zeroExtend 64 &&& 0xfffffff#64).truncate 32
def excess (c : Cell) : Nat := (c.zeroExtend 64 >>> 28).toNat
def expand (c : Cell) := List.replicate (excess c + 1) (low c)
def flat (xs : List Cell) := xs.flatMap expand

theorem small (c : Cell) : excess c < 16 := by
  have := c.isLt
  unfold excess
  rw [BitVec.toNat_ushiftRight,BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

structure Cursor (s : MachineState) (a e d : Nat) : Prop where
  src : s.getReg .x8 = W (a+256)
  stop : s.getReg .x27 = W (e+256)
  dst : s.getReg .x9 = W d
  endCount : s.getReg .x28 = 0xffffffffffffffff

structure Run (s : MachineState) (a e d n : Nat) (v : Cell) : Prop extends Cursor s a e d where
  val : (s.getReg .x5).truncate 32 = v
  rem : s.getReg .x6 = W n

def hiCode : List (BitVec 32) := [0x00d2d313#32, 0x03f2f393#32, 0x00139393#32, 0x01b383b3#32]
shrincs_block hiBlock := symRun {} hiCode 0x1000#64 5
def loCode : List (BitVec 32) := [0x01039393#32, 0x0052d293#32, 0x0fe2f293#32, 0x01b282b3#32]
shrincs_block loBlock := symRun {} loCode 0x1000#64 5
def joinCode : List (BitVec 32) := [0x0072e2b3#32, 0x00240413#32]
shrincs_block joinBlock := symRun {} joinCode 0x1000#64 3

def advanceCode : List (BitVec 32) := [
  0x00448493#32, 0xfff30313#32, 0xffc31ae3#32]
shrincs_block advanceBlock := symRun {} advanceCode 0x1000#64 4

def againCode : List (BitVec 32) := [
  0xfbb41ee3#32]
shrincs_block againBlock := symRun {} againCode 0x1000#64 2

def loopCode : List Cell := [0xf0045283#32] ++ hiCode ++
  [0xf003d383#32] ++ loCode ++ [0xf002d283#32] ++ joinCode ++
  [0x0054a023#32] ++ advanceCode ++ againCode

structure Loop (im : Image) (pc : Word) : Prop where
  load : CodeAt im pc [0xf0045283#32]
  hi : CodeAt im (pc+4) hiCode
  loadHi : CodeAt im (pc+20) [0xf003d383#32]
  lo : CodeAt im (pc+24) loCode
  loadLo : CodeAt im (pc+40) [0xf002d283#32]
  join : CodeAt im (pc+44) joinCode
  write : CodeAt im (pc+52) [0x0054a023#32]
  step : CodeAt im (pc+56) advanceCode
  test : CodeAt im (pc+68) againCode

def setup (h : CodeAt im pc loopCode) : Loop im pc :=
  ⟨by have z := CodeAt.sub h 0 1 (by decide)
      rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at z
      exact z,CodeAt.sub h 1 4 (by decide),
   CodeAt.sub h 5 1 (by decide),CodeAt.sub h 6 4 (by decide),
   CodeAt.sub h 10 1 (by decide),CodeAt.sub h 11 2 (by decide),
   CodeAt.sub h 13 1 (by decide),CodeAt.sub h 14 3 (by decide),CodeAt.sub h 17 1 (by decide)⟩

private theorem valid {a : Nat} (ha : a%4=0) (hb : a+4 ≤ MEMORY_BYTES) :
    accessValid (W a) 4 = true := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  apply accessValid_of_nat <;> rw [W,bv_ofNat_toNat_of_lt (by omega)] <;> omega

/-- LHU for the three biased cursors, following FoldGen.step_lhu. -/
private theorem step_lhu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LHU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = BitVec.ofNat 64 a) (ha : a % 2 = 0) (hz : a + 2 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU rd rs off)) =
      some ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc]
  exact Steps.step hf step (Steps.refl _)

private theorem back (a : Nat) :
    W (a+256) + signExtend12 0xf00#12 = W a := by
  rw [W,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem pair_addr (e : Nat) (q : Word) :
    q + W (e+256) + signExtend12 0xf00#12 = W (e+q.toNat) := by
  rw [BitVec.add_assoc,back,BitVec.add_comm q]
  unfold W
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]

open Pairs

theorem load_cell {a d e : Nat} {x : Token} (h : Loop im pc)
    (hp : s.pc = pc) (r : Cursor s a e d) (ha : a%2=0) (hb : a+2 ≤ MEMORY_BYTES)
    (he : e%2=0) (hz : e+256 ≤ MEMORY_BYTES)
    (hx : s.getHalfword (W a) = x) (dict : Table s e) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = pc+52 ∧ Run t (a+2) e d (count x) (value x) ∧
      (∀ q, t.getMem q = s.getMem q) := by
  have hf : fetch im s = some (.base (.LHU .x5 .x8 0xf00#12)) :=
    (CodeAt.fetch_at h.load 0 0xf0045283#32 rfl s (by simpa using hp)).trans rfl
  have su := step_lhu hf (a:=a) (by rw [r.src];exact back _) ha hb
  change s.getHalfword (BitVec.ofNat 64 a) = x at hx
  rw [hx,hp] at su
  let u := (s.setReg .x5 (x.zeroExtend 64)).setPC (pc+4)
  have c5 : u.getReg .x5 = x.zeroExtend 64 := by
    unfold u
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]
  have uv := symRun_reloc hiBlock rfl h.hi u rfl trivial
  let v := hiBlock.res.st.toState u (hiBlock.res.pc.eval u + (pc+4-0x1000#64))
  have vp : v.pc = pc+20 := bv_reloc_off pc 4#64 4112#64 20#64 rfl
  have v7 : v.getReg .x7 = upper x + W (e+256) := by
    change ((u.getReg .x5 &&& 63#64) <<< 1) + u.getReg .x27 = _
    rw [c5, show u.getReg .x27 = W (e+256) from r.stop]
    rfl
  have f1 : fetch im v = some (.base (.LHU .x7 .x7 0xf00#12)) :=
    (CodeAt.fetch_at h.loadHi 0 0xf003d383#32 rfl v (by simpa using vp)).trans rfl
  obtain ⟨h0,h1⟩ := upper_bound x
  have vw := step_lhu f1 (a:=e+(upper x).toNat) (by rw [v7,pair_addr]) (by omega) (by omega)
  have vh : (v.getHalfword (BitVec.ofNat 64 (e+(upper x).toNat))).zeroExtend 64 =
      atOff (upper x) := dict (upper x) h0 h1
  rw [vh,vp,BitVec.add_assoc] at vw
  let w := (v.setReg .x7 (atOff (upper x))).setPC (pc+24)
  have w7 : w.getReg .x7 = atOff (upper x) := by
    unfold w
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x7 ≠ Reg.x0)]
  have wz := symRun_reloc loBlock rfl h.lo w rfl trivial
  let z := loBlock.res.st.toState w (loBlock.res.pc.eval w + (pc+24-0x1000#64))
  have zp : z.pc = pc+40 := bv_reloc_off pc 24#64 4112#64 40#64 rfl
  have z5 : z.getReg .x5 = lower x + W (e+256) := by
    change ((w.getReg .x5 >>> 5) &&& 254#64) + w.getReg .x27 = _
    rw [show w.getReg .x5 = x.zeroExtend 64 from c5,show w.getReg .x27 = W (e+256) from r.stop]
    rfl
  have f2 : fetch im z = some (.base (.LHU .x5 .x5 0xf00#12)) :=
    (CodeAt.fetch_at h.loadLo 0 0xf002d283#32 rfl z (by simpa using zp)).trans rfl
  obtain ⟨l0,l1⟩ := lower_bound x
  have zy := step_lhu f2 (a:=e+(lower x).toNat) (by rw [z5,pair_addr]) (by omega) (by omega)
  have zl : (z.getHalfword (BitVec.ofNat 64 (e+(lower x).toNat))).zeroExtend 64 =
      atOff (lower x) := dict (lower x) l0 l1
  rw [zl,zp,BitVec.add_assoc] at zy
  let y := (z.setReg .x5 (atOff (lower x))).setPC (pc+44)
  have y5 : y.getReg .x5 = atOff (lower x) := by
    unfold y
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]
  have yt := symRun_reloc joinBlock rfl h.join y rfl trivial
  have all := ((((su.trans uv).trans vw).trans wz).trans zy).trans yt
  refine ⟨_,all,bv_reloc_off pc 44#64 4104#64 52#64 rfl,⟨?_,?_,?_⟩,fun _ => rfl⟩
  · refine ⟨?_,r.stop,r.dst,r.endCount⟩
    change s.getReg .x8 + 2#64 = W (a+2+256)
    rw [r.src,show a+2+256 = a+256+2 by omega,W,W,bv_ofNat_add (a+256) 2]
  · change (y.getReg .x5 ||| (w.getReg .x7 <<< 16)).truncate 32 = value x
    rw [y5,w7]
    rfl
  · change u.getReg .x5 >>> 13 = W (count x)
    rw [c5,count,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem cntEnd {n : Nat} (hn : n < 16) :
    W n + 0xffffffffffffffff#64 = 0xffffffffffffffff#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_add,W,bv_ofNat_toNat_of_lt (by omega)]
  norm_num
  omega

theorem write_once {a d e n : Nat} {v : Cell} (h : Loop im pc)
    (hp : s.pc = pc+52) (r : Run s a e d n v) (hd : d%4=0)
    (hb : d+4 ≤ MEMORY_BYTES) (hn : n < 16) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if n=0 then pc+68 else pc+52) ∧
      Cursor t a e (d+4) ∧ (t.getReg .x5).truncate 32 = v ∧
      t.getReg .x6 = W n + 0xffffffffffffffff#64 ∧
      read t d = v ∧ Frame d (d+4) s t := by
  have hf : fetch im s = some (.base (.SW .x9 .x5 0#12)) :=
    (CodeAt.fetch_at h.write 0 0x0054a023#32 rfl s (by simpa using hp)).trans rfl
  let u := (s.setWord32 (W d) v).setPC (pc+56)
  have su : Steps im s 1 1 u := by
    refine Steps.step hf ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 0#12 = (0 : Word) from rfl,r.dst,show W d + (0 : Word) = W d from BitVec.add_zero _,
      valid hd hb,if_true,r.val,hp,u,BitVec.add_assoc]
    rfl
  have step := symRun_reloc advanceBlock rfl h.step u rfl trivial
  let p := advanceBlock.res.pc.eval u + (pc+56-0x1000#64)
  let t := advanceBlock.res.st.toState u p
  have c6 : u.getReg .x6 = W n := r.rem
  have c9 : u.getReg .x9 = W d := r.dst
  have c28 : u.getReg .x28 = 0xffffffffffffffff#64 := r.endCount
  have wr := put s d v hd hb
  refine ⟨t,su.trans step,?_,⟨r.src,r.stop,?_,r.endCount⟩,r.val,?_,wr.1,?_⟩
  · dsimp only [t,SymState.toState_pc,p]
    simp only [advanceBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,c6,c28,cntEnd hn]
    split_ifs
    · exact bv_reloc_off pc 56#64 4108#64 68#64 rfl
    · exact bv_reloc_off pc 56#64 4092#64 52#64 rfl
  · change u.getReg .x9 + 4#64 = W (d+4)
    rw [c9,W,W,BitVec.ofNat_add]
  · change u.getReg .x6 + 0xffffffffffffffff#64 = _
    rw [c6]
  · exact ⟨wr.2.slot,wr.2.mem⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot
