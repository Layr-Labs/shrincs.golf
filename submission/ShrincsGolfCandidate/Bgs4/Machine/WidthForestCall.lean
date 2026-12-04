import ShrincsGolfCandidate.Bgs4.Machine.WidthForestMask
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook Images CodebookHelpers
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

inductive Side where | sign | verify deriving DecidableEq
def start : Side → Word | .sign => 0x25f8 | .verify => 0x218c
def donor : Side → Word | .sign => 0x1744 | .verify => 0x1874
def emit : Side → Word | .sign => 0x2798 | .verify => 0x232c
def back : Side → Word | .sign => 0x1118 | .verify => 0x10b4
def firstWord : Side → BitVec 32 | .sign => 0x94cff0ef | .verify => 0xee8ff0ef
def firstImm : Side → BitVec 21 | .sign => BitVec.ofInt 21 (0x1744-0x25f8) | .verify => BitVec.ofInt 21 (0x1874-0x218c)

theorem jump {img : Image} {base target : Word} {w : BitVec 32}
    (code : CodeAt img base [w]) (off : BitVec 21) (dec : decodeInstruction w=some (.base (.JAL .x1 off)))
    (dest : base+signExtend21 off=target) (s : MachineState) (pc : s.pc=base) :
    ∃ t, Steps img s 1 1 t ∧ t.pc=target ∧ t.getReg .x1=base+4#64 ∧ RegsPreserved [.x1] s t ∧
      ∀ a,t.getMem a=s.getMem a := by
  have hf := CodeAt.fetch_at code 0 w rfl s (by simpa using pc)
  rw [dec] at hf
  refine ⟨_,Steps.of_jal_ra hf,?_,?_,?_,fun _ => rfl⟩
  · change s.pc+_=_;rwa [pc]
  · change (s.setReg .x1 (s.pc+4#64)).getReg .x1=_;rw [MachineState.getReg_setReg_eq (by decide),pc]
  · intro r hr
    change (s.setReg .x1 _).getReg r=_
    apply MachineState.getReg_setReg_ne
    intro he;subst r;exact hr (by simp)

structure Loaded (img : Image) (side : Side) : Prop where
  first : CodeAt img (start side) [firstWord side]
  unrank : CodeAt img (donor side) bgsUnrankCode
  masks : CodeAt img (start side+4#64) WidthForestMask.code
  call : CodeAt img (start side+144#64) [0x110000ef#32]

def clob : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x28,.x29,.x30,.x31]

/-- Execute the original #167 unrank in place, compute the seven guaranteed width flags
from its output, and call the common sparse-bit emitter. The DP and rank have their
published meanings. -/
theorem first_emit {img : Image} {side : Side} (loaded : Loaded img side)
    (s : MachineState) (pc : s.pc=start side) (r : Fin BGS_N)
    (value : s.getReg .x10=BitVec.ofNat 64 r.val) (dp : BgsDpTableAt s) :
    ∃ k c t, k≤537 ∧ c≤537 ∧ Steps img s k c t ∧ t.pc=emit side ∧ t.getReg .x1=start side+148#64 ∧
    t.getReg .x10=s.getReg .x20 ∧ t.getReg .x29=7#64 ∧
    (∀ j : Fin 7,(t.getReg .x12).getLsbD j.val=decide (WidthEdges.savedShort j.val ((bgsUnrank r) j).val)) ∧
    RegsPreserved clob s t ∧ MemEqOutside bgsUnrankMem s t ∧
    (∀ j : Fin 7,(t.getByte (ADDR_DIGITS+BitVec.ofNat 64 j.val)).toNat=((bgsUnrank r) j).val) := by
  obtain ⟨a,sa,pa,ra,rega,ma⟩ := jump (target:=donor side) loaded.first (firstImm side) (by cases side <;> rfl)
    (by cases side <;> rfl) s pc
  have dpa : BgsDpTableAt a := by intro i hi j hj;simpa only [MachineState.getHalfword,ma] using dp i hi j hj
  obtain ⟨k,c,b,hk,hc,ab,pb,digs,regb,mb⟩ := bgsUnrank_spec loaded.unrank r a pa
    ((rega .x10 (by decide)).trans value) dpa
  rw [ra] at pb
  have even : (start side+4#64 &&& ~~~1#64)=start side+4#64 := by cases side <;> rfl
  rw [even] at pb
  obtain ⟨d,bd,pd,di,dm,dn,regd,md⟩ := WidthForestMask.extract _ _ loaded.masks b pb
  have pd' : d.pc=start side+144#64 := by rw [pd,BitVec.add_assoc];rfl
  obtain ⟨t,dt,pt,tr,rt,mt⟩ := jump (target:=emit side) loaded.call 0x110#21 rfl (by cases side <;> rfl) d pd'
  refine ⟨1+k+35+1,1+c+35+1,t,by omega,by omega,((sa.trans ab).trans bd).trans dt,pt,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [tr,BitVec.add_assoc];rfl
  · rw [rt .x10 (by decide),di,regb .x20 (by decide),rega .x20 (by decide)]
  · exact (rt .x29 (by decide)).trans dn
  · intro j;rw [rt .x12 (by decide),dm];exact WidthForestMask.width_bit b digs j
  · intro u hu
    rw [rt u (fun hm => hu ((show [.x1] ⊆ clob by decide) hm)),
      regd u (fun hm => hu ((show [.x10,.x11,.x12,.x28,.x29] ⊆ clob by decide) hm)),
      regb u (fun hm => hu ((show bgsUnrankClob ⊆ clob by decide) hm)),
      rega u (fun hm => hu ((show [.x1] ⊆ clob by decide) hm))]
  · intro u hu;rw [mt,md,mb u hu,ma]
  · intro j;simpa only [MachineState.getByte,mt,md] using digs j

end ShrincsGolfCandidate.Bgs4.Machine.WidthForestCall
#print axioms ShrincsGolfCandidate.Bgs4.Machine.WidthForestCall.first_emit
