import ShrincsGolfCandidate.Caps2833.Signer.DigestInput
import ShrincsGolfCandidate.Caps2833.Verify.BootStable
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

shrincs_block outputBlock := symRun { noAlias := true } digestOutput 0x1c5c#64 18
abbrev afterOutput (s : MachineState) := outputBlock.res.toState s
def packedHi (raw : BitVec 256) : Word :=
  let v:=triple 48 raw
  (v.2.2 <<< 48) ||| v.2.1

def addLow (raw : BitVec 256) (negLow : Word) : Word := ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0 + negLow
def addHigh (raw : BitVec 256) (negLow negHigh : Word) : Word :=
  let carry : Word := if BitVec.ult (addLow raw negLow) (ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0) then 1 else 0
  (negHigh + carry) + packedHi raw

private theorem limbs (u : MachineState) :
    let lo:=u.getMem (u.getReg .x2+200)
    let y:=(u.getMem (u.getReg .x2+208) <<< 16) >>> 16
    let residue:=rv64_remu ((rv64_remu (u.getMem (u.getReg .x2+224)) (u.getReg .x24)) * (u.getReg .x25) +
       rv64_remu (u.getMem (u.getReg .x2+216)) (u.getReg .x24)) (u.getReg .x24)
    let x := lo+u.getReg .x17
    let carry : Word := if BitVec.ult x lo then 1 else 0
    ((afterOutput u).getReg .x11,(afterOutput u).getReg .x12) =
      (x,(u.getReg .x16+carry)+((residue <<< 48) ||| y)) := by rfl

theorem finish (s : MachineState) (a : BitVec 256) (sp : s.getReg .x2=stack)
    (divisor : s.getReg .x24=36079#64) (mult : s.getReg .x25=22193#64) :
    let t := writeHash (ready s) a
    let v := afterOutput t
    Steps signImage t 17 29 v ∧ v.pc=0x1ca0 ∧
    (v.getReg .x11,v.getReg .x12)=(addLow a (s.getReg .x17),addHigh a (s.getReg .x17) (s.getReg .x16)) := by
  dsimp only
  let t:=writeHash (ready s) a
  have sp' : t.getReg .x2=stack:=sp
  refine ⟨symRun_sound outputBlock digestOutput_at t rfl ?_,rfl,?_⟩
  · simp [Result.obligs,outputBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp',stack] <;> decide
  · have eq:=limbs t
    dsimp only at eq
    rw [eq]
    obtain ⟨x0,x1,x2,x3⟩:=writeHash_getMem_words (ready s) a
    have dest : (ready s).getReg .x12 = destination := by change s.getReg .x2+200=destination;rw [sp]
    rw [dest] at x0 x1 x2 x3
    have hs0 : t.getReg .x24=36079#64:=divisor
    have hs1 : t.getReg .x25=22193#64:=mult
    rw [sp',hs0,hs1]
    change (t.getMem destination+t.getReg .x17, _) = _
    rw [show t.getMem destination=_ from x0,show t.getMem (stack+208)=_ from x1,
       show t.getMem (stack+216)=_ from x2,show t.getMem (stack+224)=_ from x3]
    unfold addHigh addLow packedHi
    dsimp [triple,ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt,residue]
    rw [BitVec.add_comm (rv64_remu (a.extractLsb' 192 64) 36079#64 * 22193#64)]
    rfl

#print axioms finish
end ShrincsGolfCandidate.Caps2833.Signer.Digest
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffc80#64
abbrev source : Word := sp+448
abbrev destination : Word := sp+416
def q (s : MachineState) : Query := qBlock1 (s.getMem source) (s.getMem (source+8))
  (s.getReg .x10) (s.getReg .x12) (s.getMem (source+32)) (s.getMem (source+40))
  (s.getReg .x11) (s.getMem (source+56))
abbrev pre (s : MachineState) := b1898 s
abbrev first (s : MachineState) (a : BitVec 256) := b18b8 (writeHash (pre s) a)
abbrev post (s : MachineState) (a : BitVec 256) := b18d8 (first s a)

private theorem pre_ok (s : MachineState) (stack : s.getReg .x2=sp) :
    b1898Sym.res.obligs s := by
  simp [Result.obligs,b1898Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide

private theorem first_ok (s : MachineState) (stack : s.getReg .x2=sp) :
    b18b8Sym.res.obligs s := by
  simp [Result.obligs,b18b8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide

private theorem post_ok (s : MachineState) (stack : s.getReg .x2=sp) :
    b18d8Sym.res.obligs s := by
  simp [Result.obligs,b18d8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide

theorem form_query (s : MachineState) (stack : s.getReg .x2=sp) :
    hashInput (pre s)=q s := by
  apply hashInput_eq_qBlock1 (pre s) source
  · change s.getReg .x2+448=source;rw [stack]
  · rfl
  · decide
  · decide
  all_goals simp [pre,b1898,b1898Sym.res,Result.toState,SymState.toState_getMem,
    memEval,Addr.eval,E.eval,stack,source,sp]

theorem hash_valid (s : MachineState) (stack : s.getReg .x2=sp) :
    hashArgumentsValid (pre s)=true := by
  apply hashArgumentsValid_of (pre s) source destination 1
  · change s.getReg .x2+448=source;rw [stack]
  · rfl
  · change s.getReg .x2+416=destination;rw [stack]
  all_goals decide

theorem round_head (s : MachineState) (pc : s.pc=0x1898#64) (stack : s.getReg .x2=sp) :
    Steps keygenImage s 7 7 (pre s) ∧ (pre s).pc=0x18b4#64 ∧
    (pre s).getReg .x5=0#64 ∧ hashArgumentsValid (pre s)=true ∧ hashInput (pre s)=q s :=
  ⟨b1898_steps s pc (pre_ok s stack),rfl,rfl,hash_valid s stack,form_query s stack⟩

private theorem processed (u : MachineState) :
    let z := b18d8 (b18b8 u)
    (z.getReg .x10,z.getReg .x12,z.getReg .x11) =
      (u.getMem (u.getReg .x2+416), (u.getMem (u.getReg .x2+424) <<< 15) >>> 15,
       rv64_remu (rv64_remu (u.getMem (u.getReg .x2+440)) (u.getReg .x21) * u.getReg .x7 +
         rv64_remu (u.getMem (u.getReg .x2+432)) (u.getReg .x21)) (u.getReg .x21)) := by rfl

theorem round_tail (s : MachineState) (a : BitVec 256) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (res : s.getReg .x7=22193#64)
    (nocapture : s.getReg .x24=0#64) :
    Steps keygenImage (writeHash (pre s) a) 15 27 (post s a) ∧
    (post s a).pc=0x188c#64 ∧
    ((post s a).getReg .x10,(post s a).getReg .x12,(post s a).getReg .x11)=Projection.triple 49 a := by
  have sp0 : (writeHash (pre s) a).getReg .x2=sp := stack
  have sp1 : (first s a).getReg .x2=sp:=stack
  have e1 := b18b8_steps (writeHash (pre s) a) rfl (first_ok _ sp0)
  have e2 := b18d8_steps (first s a) rfl (post_ok _ sp1)
  refine ⟨e1.trans e2,?_,?_⟩
  · change (if (s.getReg .x24 == 0#64) then 0x188c#64 else 0x18f4#64)=_
    simp [nocapture]
  · obtain ⟨v0,v1,v2,v3⟩:=writeHash_getMem_words (pre s) a
    have output : (pre s).getReg .x12=destination:=by change s.getReg .x2+416=destination;rw [stack]
    rw [output] at v0 v1 v2 v3
    let u := writeHash (pre s) a
    change ((b18d8 (b18b8 u)).getReg .x10,(b18d8 (b18b8 u)).getReg .x12,(b18d8 (b18b8 u)).getReg .x11)=_
    rw [processed u]
    have hs : u.getReg .x2=sp:=stack
    have hd : u.getReg .x21=36079#64:=divisor
    have hr : u.getReg .x7=22193#64:=res
    rw [hs,hd,hr]
    change (u.getMem destination,(u.getMem (destination+8) <<< 15) >>> 15,
      rv64_remu (rv64_remu (u.getMem (destination+24)) 36079#64 * 22193#64+
        rv64_remu (u.getMem (destination+16)) 36079#64) 36079#64)=_
    rw [show u.getMem destination=_ from v0,show u.getMem (destination+8)=_ from v1,
      show u.getMem (destination+16)=_ from v2,show u.getMem (destination+24)=_ from v3,BitVec.add_comm]
    rfl

#print axioms round_head
#print axioms round_tail
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev advance (s : MachineState) (a : BitVec 256) := b188c (post s a)
def clobbered : List Reg := [.x5,.x10,.x11,.x12,.x25,.x26,.x27]

theorem round_run (s : MachineState) (start : s.pc=0x1898#64) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (res : s.getReg .x7=22193#64)
    (nocapture : s.getReg .x24=0#64) :
    SimRun keygenImage s (qQuery (q s)) 26 (fun t a c=>t=advance s a ∧ c=⟨26,167,1,1⟩) := by
  obtain ⟨step,pc,flag,valid,query⟩:=round_head s start stack
  have oracle:=SimRun.of_hash (b18b4_fetch _ pc) flag valid query
  have prehash:=SimRun.steps_then step oracle
  apply prehash.then_steps_var (M:=18)
  intro t a c hc _
  obtain ⟨c',⟨rfl,rfl⟩,_,rfl⟩:=hc
  obtain ⟨tail,ret,_⟩:=round_tail s a stack divisor res nocapture
  have branch:=b188c_steps (post s a) ret (by trivial)
  exact ⟨18,30,advance s a,by decide,tail.trans branch,rfl,rfl⟩


private theorem keep94 (s : MachineState) : RegsPreserved clobbered s (b1898 s) :=
  SymState.regsPreserved (st:=b1898Sym.res.st) (by decide +kernel) _ _
private theorem keepb4 (s : MachineState) : RegsPreserved clobbered s (b18b8 s) :=
  SymState.regsPreserved (st:=b18b8Sym.res.st) (by decide +kernel) _ _
private theorem keepd4 (s : MachineState) : RegsPreserved clobbered s (b18d8 s) :=
  SymState.regsPreserved (st:=b18d8Sym.res.st) (by decide +kernel) _ _
private theorem keep88 (s : MachineState) : RegsPreserved [.x25,.x26] s (b188c s) :=
  SymState.regsPreserved (st:=b188cSym.res.st) (by decide +kernel) _ _

theorem advance_registers (s : MachineState) (a : BitVec 256) (r : Reg) (stable : r∉clobbered) :
    (advance s a).getReg r = s.getReg r := by
  have b : r∉[Reg.x25,.x26] := by simp [clobbered] at stable ⊢;tauto
  exact (keep88 _ r b).trans ((keepd4 _ _ stable).trans ((keepb4 _ _ stable).trans
    ((writeHash_regsPreserved clobbered _ _ _ stable).trans (keep94 _ _ stable))))

theorem advance_node (s : MachineState) (a : BitVec 256) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (res : s.getReg .x7=22193#64)
    (nocapture : s.getReg .x24=0#64) :
    ((advance s a).getReg .x10,(advance s a).getReg .x12,(advance s a).getReg .x11)=Projection.triple 49 a := by
  unfold advance
  rw [keep88 _ .x10 (by decide),keep88 _ .x12 (by decide),keep88 _ .x11 (by decide)]
  exact (round_tail s a stack divisor res nocapture).2.2

private theorem dec_count (t : MachineState) :
    (b188c t).getReg .x25=t.getReg .x25-1 ∧
    (b188c t).pc=(if t.getReg .x25-1=0#64 then 0x1798#64 else 0x1898#64) := by
  have ar (x : Word) : x+0xffffffffffffffff#64=x-1:=by rw [BitVec.sub_eq_add_neg];rfl
  constructor
  · exact ar _
  · simp only [b188c,Result.toState_pc,b188cSym.res,E.eval,CmpOp.eval,BinOp.eval,beq_iff_eq,ar]

theorem advance_count (s : MachineState) (a : BitVec 256) :
    (advance s a).getReg .x25=s.getReg .x25-1 ∧
    (advance s a).pc=(if s.getReg .x25-1=0#64 then 0x1798#64 else 0x1898#64) := by
  have n94 (t : MachineState) : (b1898 t).getReg .x25=t.getReg .x25:=rfl
  have nb4 (t : MachineState) : (b18b8 t).getReg .x25=t.getReg .x25:=rfl
  have nd4 (t : MachineState) : (b18d8 t).getReg .x25=t.getReg .x25:=rfl
  simpa only [post,first,pre,nd4,nb4,writeHash_getReg,n94] using dec_count (post s a)

private theorem post_mem (t : MachineState) (a : Word) :
    (b188c (b18d8 (b18b8 t))).getMem a =
      if a=t.getReg .x2+448 then t.getMem (t.getReg .x2+448)+t.getReg .x22 else t.getMem a := by
  change (if a=(t.getReg .x2+448#64) then t.getMem (t.getReg .x2+448#64)+t.getReg .x22 else t.getMem a)=_
  rfl

private theorem pre_mem (s : MachineState) (a : Word) :
    (pre s).getMem a=(if a=s.getReg .x2+496 then s.getReg .x11 else
      if a=s.getReg .x2+472 then s.getReg .x12 else
      if a=s.getReg .x2+464 then s.getReg .x10 else s.getMem a) := by
  simp only [pre,b1898,Result.toState_getMem,b1898Sym.res,memEval,Addr.eval,E.eval]
  rfl

theorem advance_untouched (s : MachineState) (ans : BitVec 256) (stack : s.getReg .x2=sp) (a : Word)
    (n0 : a≠destination) (n1 : a≠destination+8) (n2 : a≠destination+16) (n3 : a≠destination+24)
    (n4 : a≠source) (n5 : a≠sp+464) (n6 : a≠sp+472) (n7 : a≠sp+496) :
    (advance s ans).getMem a=s.getMem a := by
  have d0 : (pre s).getReg .x12=destination:=by change s.getReg .x2+416=destination;rw [stack]
  let u:=writeHash (pre s) ans
  have sp0:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans (keep94 _ .x2 (by decide) |>.trans stack)
  change (b188c (b18d8 (b18b8 u))).getMem a=_
  rw [post_mem,sp0,show sp+448=source from rfl,if_neg n4]
  change (writeHash (pre s) ans).getMem a=_
  rw [writeHash_getMem_ne _ _ _ (d0 ▸ n0) (d0 ▸ n1) (d0 ▸ n2) (d0 ▸ n3),
    pre_mem,stack,if_neg n7,if_neg n6,if_neg n5]

theorem advance_frame (s : MachineState) (ans : BitVec 256) (stack : s.getReg .x2=sp) (a : Word)
    (outside : a.toNat<destination.toNat ∨ source.toNat+64≤a.toNat) :
    (advance s ans).getMem a=s.getMem a := by
  apply advance_untouched s ans stack a <;> rintro rfl <;> exact absurd outside (by decide)

theorem advance_header (s : MachineState) (ans : BitVec 256) (stack : s.getReg .x2=sp)
    (stride : s.getReg .x22=0x100000000#64) :
    (advance s ans).getMem source=s.getMem source+0x100000000#64 := by
  let u:=writeHash (pre s) ans
  have sp0:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans (keep94 _ .x2 (by decide) |>.trans stack)
  have st:u.getReg .x22=0x100000000#64:=(writeHash_getReg _ _ _).trans (keep94 _ .x22 (by decide) |>.trans stride)
  have dest : (pre s).getReg .x12=destination:=by change s.getReg .x2+416=destination;rw [stack]
  change (b188c (b18d8 (b18b8 u))).getMem source=_
  rw [post_mem,sp0,st,show sp+448=source from rfl,if_pos rfl]
  change (writeHash (pre s) ans).getMem source+_=_
  rw [writeHash_getMem_ne _ _ _ (by rw [dest];decide) (by rw [dest];decide) (by rw [dest];decide) (by rw [dest];decide),
      pre_mem,stack,if_neg (by decide),if_neg (by decide),if_neg (by decide)]

#print axioms round_run
#print axioms advance_frame
#print axioms advance_header
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
end
