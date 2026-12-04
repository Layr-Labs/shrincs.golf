import ShrincsGolfCandidate.Bgs4.Machine.WidthSignLegacy
import ShrincsGolfCandidate.Bgs4.Machine.WidthTailWire
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Images Wire Scheme WidthTail WidthTailWire WidthSignLegacy
local instance : NeZero D_LAYERS := ⟨by decide⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 30000
private theorem codeAt : CodeAt image 0x2a30 WidthTail.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def output (s : MachineState) : Option WidthWire.Short :=
  if s.getReg .x10=0#64 then some (readBuffer s LAYOUT_SIG 2989) else none

theorem pack (s : MachineState) (pc : s.pc=0x2a30#64) (ra : s.getReg .x1=0x23e4#64)
    (p : ParsedSig) (hp : Encodable p) (rb : readBuffer s LAYOUT_SIG S_BYTES=encodeSig p)
    (fs : List Bool) (len : fs.length=184) (mask : WidthRoute.SignFlags fs s)
    (values : CountersAt s p.ctrFts.toNat (p.ctrsHt 0).toNat (p.ctrsHt 1).toNat (p.ctrsHt 2).toNat (p.ctrsHt 3).toNat) :
    ∃ t n m,Steps image s n m t ∧ n≤4200 ∧ m≤4200 ∧ t.pc=0x23e4#64 ∧
      output t=WidthWire.pack fs (encodeSig p) := by
  let raw := encodeSig p
  let v := (high raw).toNat
  let f := p.ctrFts.toNat
  let a := (p.ctrsHt 0).toNat
  let b := (p.ctrsHt 1).toNat
  let c := (p.ctrsHt 2).toNat
  let d := (p.ctrsHt 3).toNat
  have parts : WidthCounter.raw (trail raw)=(f,a,b,c,d) := rawVec p hp
  have packable : WidthWire.Packable fs raw ↔ WidthBits.clean fs v ∧ Fits fs f a b c d := by
    change (fs.length=184 ∧ WidthBits.lanes fs≤119 ∧ WidthBits.clean fs v ∧ WidthCounter.FitsTail (trail raw)) ↔ _
    simp only [WidthCounter.FitsTail,parts,len,true_and,Fits]
    tauto
  by_cases clean : WidthBits.clean fs v
  · obtain ⟨t,n,m,steps,bn,bm,ret,result,kept,writes⟩ := finish codeAt s pc fs v f a b c d
      len clean p.ctrFts.isLt (hp 0) (hp 1) (hp 2) (hp 3) values (flags mask) (bitmap rb)
    refine ⟨t,n,m,steps,bn,bm,by rw [ret,ra];rfl,?_⟩
    by_cases fit : Fits fs f a b c d
    · have accepted := packable.mpr ⟨clean,fit⟩
      change output t=WidthWire.pack fs raw
      rw [output,result,if_pos fit,WidthWire.pack,if_pos accepted]
      change some (readBuffer t LAYOUT_SIG 2989)=some (WidthWire.compress fs raw)
      apply congrArg some
      apply readCompact s t raw fs rb kept
      intro j hj
      simp only [WidthCounter.packTail,parts]
      exact writes fit j hj
    · have refused := fun valid => fit (packable.mp valid).2
      change output t=WidthWire.pack fs raw
      simp only [output,result,if_neg fit,WidthWire.pack,if_neg refused]
      rfl
  · have max : v<2^fs.length := by rw [len];exact (high raw).isLt
    obtain ⟨t,n,m,steps,bn,bm,ret,result⟩ := rejectDirty codeAt s pc fs v len max clean (flags mask) (bitmap rb)
    refine ⟨t,n,m,steps,bn,bm,by rw [ret,ra];rfl,?_⟩
    have refused := fun valid => clean (packable.mp valid).1
    change output t=WidthWire.pack fs raw
    simp only [output,result,WidthWire.pack,if_neg refused]
    rfl
#print axioms pack
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignPack
