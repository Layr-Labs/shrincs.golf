import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def body : List (BitVec 32) := [0x00167593#32,0x0015cf93#32,0x000202b7#32,0x0202e303#32,0x01f303b3#32,0x0272a023#32,0x07733393#32,0x007fffb3#32,0x00635393#32,0x00339393#32,0x007283b3#32,0x0003b383#32,0x0063d3b3#32,0x01f3f3b3#32,0x000012b7#32,0xbe02829b#32,0x00655313#32,0x00331313#32,0x006282b3#32,0x0002b303#32,0x00100f93#32,0x00af9fb3#32,0xffffcf93#32,0x01f37333#32,0x00a393b3#32,0x00736333#32,0x0062b023#32,0x00150513#32,0x00165613#32,0xfffe8e93#32]
shrincs_block stepBlock := symRun {noAlias := true} body 0x232c#64 30

def cursor (s : MachineState) : Word := (extractWord32 (s.getMem 0x20020#64) 0).zeroExtend 64

def blockAt (base x : Word) : Word := ((x >>> 6) <<< 3) + base

private theorem blockAt_nat (base x : Word) (hb : base.toNat ≤ 131072) (hx : x.toNat <185) :
    (blockAt base x).toNat = x.toNat/64*8+base.toNat := by
  simp only [blockAt,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega

private theorem obligations (s : MachineState) (hi : (s.getReg .x10).toNat<184) (hc : (cursor s).toNat≤184) :
    stepBlock.res.obligs s := by
  let i := s.getReg .x10
  have hid := blockAt_nat 3040#64 i (by decide) (by dsimp [i];omega)
  have hcd := blockAt_nat 0x20000#64 (cursor s) (by decide) (by omega)
  have h1 : blockAt 3040#64 i ≠ 0x20020#64 := by
    intro h;have he := congrArg BitVec.toNat h;rw [hid] at he;dsimp [i] at *;omega
  have h2 : blockAt 0x20000#64 (cursor s) ≠ 0x20020#64 := by
    intro h;have he := congrArg BitVec.toNat h;rw [hcd] at he;change (cursor s).toNat/64*8 + 131072 = 131104 at he;omega
  have h3 : accessValid (blockAt 3040#64 i) 8 := by
    apply accessValid_of_nat <;> rw [hid] <;> dsimp [i,MEMORY_BYTES] at * <;> omega
  have h4 : accessValid (blockAt 0x20000#64 (cursor s)) 8 := by
    apply accessValid_of_nat <;> rw [hcd] <;> dsimp [MEMORY_BYTES] at * <;> omega
  exact ⟨h1,h3,h2,h4⟩

def wide (s : MachineState) : Word := (s.getReg .x12 &&& 1#64) ^^^ 1#64

def newWord (s : MachineState) : Word :=
  let i := s.getReg .x10
  let c := cursor s
  let pick := (s.getMem (blockAt 0x20000#64 c) >>> (c.toNat%64)) &&&
    (wide s &&& (if BitVec.ult c 119#64 then 1#64 else 0#64))
  let old := s.getMem (blockAt 3040#64 i)
  (old &&& ((1#64 <<< (i.toNat%64)) ^^^ 0xffffffffffffffff#64)) ||| (pick <<< (i.toNat%64))

def mergedCursor (s : MachineState) : Word :=
  replaceWord32 (s.getMem 0x20020#64) 0 ((cursor s+wide s).truncate 32)

def nextMem (s : MachineState) (addr : Word) : Word :=
  if addr=blockAt 3040#64 (s.getReg .x10) then newWord s else
  if addr=0x20020#64 then mergedCursor s else s.getMem addr

theorem executed {img : Image} (loaded : CodeAt img 0x232c#64 body) (s : MachineState)
    (entry : s.pc=0x232c#64) (hi : (s.getReg .x10).toNat<184) (hc : (cursor s).toNat≤184) :
    ∃ t, Steps img s 30 30 t ∧ t.pc=0x23a4#64 ∧
      t.getReg .x10=s.getReg .x10+1#64 ∧ t.getReg .x12=s.getReg .x12 >>> 1 ∧
      t.getReg .x29=s.getReg .x29-1#64 ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x29,.x31] s t ∧
      ∀ a,t.getMem a=nextMem s a := by
  refine ⟨stepBlock.res.toState s, symRun_sound stepBlock loaded s entry (obligations s hi hc),
    rfl,rfl,rfl,?_,?_,?_⟩
  · change s.getReg .x29 + 0xffffffffffffffff#64 = _;rw [BitVec.sub_eq_add_neg];rfl
  · exact SymState.regsPreserved (by decide : regFilePreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x29,.x31] stepBlock.res.st.regs=true) s _
  · intro a;rfl

end ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
#print axioms ShrincsGolfCandidate.Bgs4.Machine.WidthEmit.executed
