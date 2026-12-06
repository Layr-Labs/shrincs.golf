import ShrincsGolfCandidate.Caps2833.Forest.TreeFrameABI
import ShrincsGolfCandidate.Caps2833.Forest.RomParams
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Signer.SignParamMemory
import ShrincsGolfCandidate.Caps2833.Forest.PairRequest
import ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Child0

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev w (x : Nat) : Word := .ofNat 64 x
abbrev shp (r : Bool) (j : Fin 12) := RomParams.shape r j.val
abbrev shapeAddr (r : Bool) (j : Fin 12) := w (0xffd686+12*r.toNat+j.val)
abbrev capAddr (r : Bool) (j : Fin 12) := w (0xffd668+5*shp r j)
abbrev digitsAddr (j : Fin 12) := w (0x1b009c+5*j.val)
abbrev rowAddr (j : Fin 12) := w (0x1b0000+4*j.val)
abbrev slotPtr (j : Fin 12) := w (0x190000+24*offset j)
abbrev shapeOff (r : Bool) (j : Fin 12) := 0xffd686-16337280+12*r.toNat+j.val
abbrev capOff (r : Bool) (j : Fin 12) (k : Fin 5) := 0xffd668-16337280+5*shp r j+k.val
private theorem table_values : ∀ (r : Bool) (j : Fin 12) (k : Fin 5),
    RomParams.raw true (shapeOff r j) 8=shp r j ∧
    RomParams.raw true (capOff r j k) 8=(rowCaps r j)[k.val]?.getD 0 ∧
    RomParams.locationAt true (shapeOff r j)=shapeAddr r j ∧
    RomParams.locationAt true (capOff r j k)=capAddr r j+w k.val ∧
    shapeOff r j<WotsRank.Machine.sizeFor true ∧ capOff r j k<WotsRank.Machine.sizeFor true :=by
  decide +kernel

structure Material (s : MachineState) (d : Decoded) : Prop extends DecodedState s d where
  shape : ∀ j,s.getByte (shapeAddr d.route j)=.ofNat 8 (shp d.route j)
  caps : ∀ (j : Fin 12) (k : Fin 5),s.getByte (capAddr d.route j+w k.val)=.ofNat 8 ((rowCaps d.route j)[k.val]?.getD 0)
theorem material {s : MachineState} {d : Decoded} (fs : DecodedState s d) (ro : Signer.rodata s) :
    Material s d :=by
  have B (j : Fin 12) (k : Fin 5) := table_values d.route j k
  have T (j : Fin 12) (k : Fin 5) :
      s.getByte (shapeAddr d.route j)=.ofNat 8 (shp d.route j) ∧
      s.getByte (capAddr d.route j+w k.val)=.ofNat 8 ((rowCaps d.route j)[k.val]?.getD 0) :=by
    obtain ⟨v0,v1,ad0,ad1,h0,h1⟩:=B j k
    have H:=RomParams.byte (Signer.Parameters.loaded ro) _ h0
    have G:=RomParams.byte (Signer.Parameters.loaded ro) _ h1
    rw [ad0,v0] at H;rw [ad1,v1] at G
    exact ⟨by rw [←H,BitVec.ofNat_toNat,BitVec.setWidth_eq],by rw [←G,BitVec.ofNat_toNat,BitVec.setWidth_eq]⟩
  exact ⟨fs,fun j=>(T j 0).1,fun j k=>(T j k).2⟩
#print axioms material
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.TreeBlocks.Block
open F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

abbrev head (s:MachineState) := b3790 (b377c (b3778 (b3758 (b3754 (b3740 s)))))
structure Head (s t:MachineState) (d:Decoded) (j:Fin 12) (owner:Nat) : Prop where
  pc : t.pc=0x3794#64
  row : t.getReg .x31=w j
  dest : t.getReg .x19=s.getReg .x10
  fs : t.getReg .x22=0x1b00d8#64
  rowTest : t.getReg .x7=w j+0xfffffffffffffff5#64
  rowBase : t.getReg .x15=rowAddr j
  array : t.getReg .x29=0x1b0000#64
  row4 : t.getReg .x28=w (4*j.val)
  rowTag : t.getReg .x10=w (256*j.val)
  ownerTag : t.getReg .x11=w (4096*owner)
  shape5 : t.getReg .x6=w (5*shp d.route j)
  fsOwner : t.getReg .x16=w (ownerAt d j)
  other : ∀r, r∉[.x6,.x7,.x10,.x11,.x15,.x16,.x19,.x22,.x28,.x29,.x31] → t.getReg r=s.getReg r
  mem : ∀a,t.getMem a=s.getMem a

private theorem wnat32 (k:Nat) (lt:k<256) : (BitVec.ofNat 32 k).signExtend 64=w k :=
  (show ∀v:Fin 256, (BitVec.ofNat 32 v.val).signExtend 64=w v.val by decide +kernel) ⟨k,lt⟩

theorem head_run (s:MachineState) (d:Decoded) (j:Fin 12) (owner:Fin 256)
    (pc:s.pc=0x3740#64) (rr:s.getReg .x11=w j) (ow:s.getReg .x12=w owner)
    (mat:Material s d) (owBound:ownerAt d j<256) :
    Steps signImage s 21 24 (head s) ∧ Head s (head s) d j owner :=by
  let a:=b3740 s
  have P:=b3740_steps s pc (by trivial)
  have f:a.getReg .x22=0x1b00d8#64:=rfl
  have addr:a.getReg .x22+signExtend12 3888#12=0x1b0008#64:=by rw [f];rfl
  let b:=b3754 a
  have Q:=b3754_steps a rfl (by rw [addr];decide)
  have route:b.getReg .x10=w d.route.toNat:=by
    change (a.getWord32 (a.getReg .x22+signExtend12 3888#12)).zeroExtend 64=_
    rw [addr,show a.getWord32 0x1b0008#64=.ofNat 32 d.route.toNat from mat.route]
    cases d.route <;>rfl
  have r1:b.getReg .x11=w j:=rr
  have r2:b.getReg .x31=w j:=rr
  have g : b.getReg .x29=0x1b0000#64:=rfl
  let c:=b3758 b
  have Qpc:b.pc=0x3758#64:=rfl
  have R:=b3758_steps b Qpc (by trivial)
  have sh:c.getReg .x10=shapeAddr d.route j:=by
    simp only [c,b3758,Result.toState_getReg,b3758Sym.res,RegFile.get,E.eval,BinOp.eval,route,r2]
    cases d.route <;>fin_cases j <;>rfl
  have addr2:c.getReg .x10+signExtend12 0#12=shapeAddr d.route j:=by rw [sh,show signExtend12 0#12=0#64 by rfl,BitVec.add_zero]
  let e:=b3778 c
  have V:=b3778_steps c rfl (by rw [addr2]; exact (show ∀(r:Bool)(i:Fin 12),accessValid (shapeAddr r i) 1=true by decide +kernel) d.route j)
  have shap:e.getReg .x6=w (shp d.route j):=by
    change (c.getByte (c.getReg .x10+signExtend12 0#12)).zeroExtend 64=_
    rw [addr2,show c.getByte (shapeAddr d.route j)=_ from mat.shape j]
    cases d.route <;>fin_cases j <;>rfl
  have j4:c.getReg .x28=w (4*j.val):=by
    simp only [c,b3758,Result.toState_getReg,b3758Sym.res,RegFile.get,E.eval,BinOp.eval,r1]
    fin_cases j <;>rfl
  have jbase:c.getReg .x15=rowAddr j:=by
    simp only [c,b3758,Result.toState_getReg,b3758Sym.res,RegFile.get,E.eval,BinOp.eval,r1,g]
    fin_cases j <;>rfl
  let u:=b377c e
  have ep:e.pc=0x377c#64:=rfl
  have U:=b377c_steps e ep (by trivial)
  have er:e.getReg .x31=w j:=(keep3778 c .x31 (by decide)).trans ((keep3758 b .x31 (by decide)).trans ((keep3754 a .x31 (by decide)).trans ((show a.getReg .x31=w j from rr))))
  have eo:e.getReg .x12=w owner:=(keep3778 c .x12 (by decide)).trans ((keep3758 b .x12 (by decide)).trans ((keep3754 a .x12 (by decide)).trans ((keep3740 s .x12 (by decide)).trans (ow))))
  have ba:u.getReg .x15=rowAddr j:=(keep377c e .x15 (by decide)).trans ((keep3778 c .x15 (by decide)).trans (jbase))
  have addr3:u.getReg .x15+signExtend12 12#12=0x1b000c#64+w (4*j.val):=by rw [ba];fin_cases j <;>rfl
  let v:=b3790 u
  have V2:=b3790_steps u rfl (by rw [addr3];exact (show ∀i:Fin 12,accessValid (0x1b000c#64+w (4*i.val)) 4=true by decide +kernel) j)
  have own:v.getReg .x16=w (ownerAt d j):=by
    change (u.getWord32 (u.getReg .x15+signExtend12 12#12)).signExtend 64=_
    rw [addr3,show u.getWord32 (0x1b000c#64+w (4*j.val))=_ from mat.owners j,wnat32 _ owBound]
  have rtest:a.getReg .x7=w j+0xfffffffffffffff5#64:=by change s.getReg .x11+0xfffffffffffffff5#64= _;rw [rr]
  refine ⟨P.trans (Q.trans (R.trans (V.trans (U.trans V2)))),rfl,(keep3790 u .x31 (by decide)).trans ((keep377c e .x31 (by decide)).trans (er)),(keep3790 u .x19 (by decide)).trans ((keep377c e .x19 (by decide)).trans ((keep3778 c .x19 (by decide)).trans ((keep3758 b .x19 (by decide)).trans ((keep3754 a .x19 (by decide)).trans (rfl))))),(keep3790 u .x22 (by decide)).trans ((keep377c e .x22 (by decide)).trans ((keep3778 c .x22 (by decide)).trans ((keep3758 b .x22 (by decide)).trans ((keep3754 a .x22 (by decide)).trans (f))))),(keep3790 u .x7 (by decide)).trans ((keep377c e .x7 (by decide)).trans ((keep3778 c .x7 (by decide)).trans ((keep3758 b .x7 (by decide)).trans ((keep3754 a .x7 (by decide)).trans (rtest))))),(keep3790 u .x15 (by decide)).trans (ba),(keep3790 u .x29 (by decide)).trans ((keep377c e .x29 (by decide)).trans ((keep3778 c .x29 (by decide)).trans ((keep3758 b .x29 (by decide)).trans (g)))),(keep3790 u .x28 (by decide)).trans ((keep377c e .x28 (by decide)).trans ((keep3778 c .x28 (by decide)).trans (j4))),?_,?_,?_,own,?_,?_⟩
  · apply (keep3790 u .x10 (by decide)).trans
    simp only [u,b377c,Result.toState_getReg,b377cSym.res,RegFile.get,E.eval,BinOp.eval,er]
    fin_cases j <;>rfl
  · apply (keep3790 u .x11 (by decide)).trans
    simp only [u,b377c,Result.toState_getReg,b377cSym.res,RegFile.get,E.eval,BinOp.eval,eo]
    exact (show ∀o:Fin 256, (w o.val <<< (32#64).toNat) >>> (20#64).toNat=w (4096*o.val) by decide +kernel) owner
  · apply (keep3790 u .x6 (by decide)).trans
    simp only [u,b377c,Result.toState_getReg,b377cSym.res,RegFile.get,E.eval,BinOp.eval,shap]
    cases d.route <;>fin_cases j <;>rfl
  · intro r hr
    apply (keep3790 u r (fun h=>hr ((by decide : ∀q∈_, q∈[.x6,.x7,.x10,.x11,.x15,.x16,.x19,.x22,.x28,.x29,.x31]) r h))).trans
    apply (keep377c e r (fun h=>hr ((by decide : ∀q∈_, q∈[.x6,.x7,.x10,.x11,.x15,.x16,.x19,.x22,.x28,.x29,.x31]) r h))).trans
    apply (keep3778 c r (fun h=>hr ((by decide : ∀q∈_, q∈[.x6,.x7,.x10,.x11,.x15,.x16,.x19,.x22,.x28,.x29,.x31]) r h))).trans
    apply (keep3758 b r (fun h=>hr ((by decide : ∀q∈_, q∈[.x6,.x7,.x10,.x11,.x15,.x16,.x19,.x22,.x28,.x29,.x31]) r h))).trans
    apply (keep3754 a r (fun h=>hr ((by decide : ∀q∈_, q∈[.x6,.x7,.x10,.x11,.x15,.x16,.x19,.x22,.x28,.x29,.x31]) r h))).trans
    apply (keep3740 s r (fun h=>hr ((by decide : ∀q∈_, q∈[.x6,.x7,.x10,.x11,.x15,.x16,.x19,.x22,.x28,.x29,.x31]) r h))).trans
    rfl
  · intro x
    apply (mem3790 u x).trans
    apply (mem377c e x).trans
    apply (mem3778 c x).trans
    apply (mem3758 b x).trans
    apply (mem3754 a x).trans
    apply (mem3740 s x).trans
    rfl
#print axioms head_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
abbrev selCost (matchRow:Bool) := if matchRow then 12 else 7
abbrev selCycles (matchRow:Bool) := if matchRow then 15 else 7
def mid (s : MachineState) (matchRow : Bool) :=
  if matchRow then b37b0 (b37ac (b3794 s)) else b37c4 (b3794 s)
structure Selected (n : Fin 5) (j : Fin 12) (owner : Nat) (matchRow : Bool) (s t:MachineState) : Prop where
  pc : t.pc=0x37c8#64
  slot : t.getReg .x12=(if matchRow then slotPtr j else 0)
  capBase : t.getReg .x5=0xffd668#64
  digitsBase : t.getReg .x29=0x1b009c#64
  row5 : t.getReg .x28=w (5*j.val)
  save : t.getMem (TreeFrame.cell n 88)=w owner
  frame : ∀a,a≠TreeFrame.cell n 88 → t.getMem a=s.getMem a
  regs : RegsPreserved [.x5,.x12,.x16,.x17,.x28,.x29] s t

theorem finite_eq (a b : Nat) (ha:a<256) (hb:b<256) : (w a = w b) ↔ a=b :=by
  constructor
  · intro h;have eq:=congrArg BitVec.toNat h;simp [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a<2^64),Nat.mod_eq_of_lt (by omega : b<2^64)] at eq;omega
  · rintro rfl;rfl
private theorem distinct_offset : ∀ (n:Fin 5) (j:Fin 12),
    alignToDword (0x1b006c#64+w (4*j.val)) ≠ TreeFrame.cell n 88 := by decide +kernel

theorem select_run (s:MachineState) (n:Fin 5) (j:Fin 12) (owner fsOwner:Fin 256)
    (pc:s.pc=0x3794#64) (stk:s.getReg .x2=TreeFrame.frameSp n) (rr:s.getReg .x31=w j)
    (ow:s.getReg .x12=w owner) (fso:s.getReg .x16=w fsOwner)
    (r4:s.getReg .x28=w (4*j.val)) (g:s.getReg .x29=0x1b0000#64)
    (row:s.getReg .x15=rowAddr j)
    (off:s.getWord32 (0x1b006c#64+w (4*j.val))=.ofNat 32 (offset j)) :
    let matchRow:=decide (fsOwner.val=owner.val)
    Steps signImage s (selCost matchRow) (selCycles matchRow) (mid s matchRow) ∧
    Selected n j owner.val matchRow s (mid s matchRow) :=by
  let t:=b3794 s
  have E0:=b3794_steps s pc (by simp [Result.obligs,b3794Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk] <;>fin_cases n <;>decide +kernel)
  have cond : t.pc=(if fsOwner.val=owner.val then 0x37ac#64 else 0x37c4#64):=by
    change (if s.getReg .x16 != s.getReg .x12 then 0x37c4#64 else 0x37ac#64)=_
    rw [ow,fso];by_cases eq:fsOwner.val=owner.val
    · simp [eq]
    · have h:=mt (finite_eq fsOwner owner fsOwner.isLt owner.isLt).mp eq;simp [h,eq]
  have c5:t.getReg .x5=0xffd668#64:=rfl
  have dBase:t.getReg .x29=0x1b009c#64:=by
    simp only [t,b3794,b3794Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,g];rfl
  have r5:t.getReg .x28=w (5*j.val):=by
    change s.getReg .x28+s.getReg .x31=_
    rw [r4,rr];fin_cases j <;>rfl
  have store:t.getMem (TreeFrame.cell n 88)=w owner:=by
    simp only [t,b3794,b3794Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,ow,stk,TreeFrame.cell,if_true]
  have frame(a:Word)(h:a≠TreeFrame.cell n 88):t.getMem a=s.getMem a:=by
    simp only [t,b3794,b3794Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,stk,if_neg h]
  dsimp only
  by_cases eq:fsOwner.val=owner.val
  · rw [decide_eq_true eq];change Steps _ _ 12 15 (b37b0 (b37ac t)) ∧ _
    have pcT:t.pc=0x37ac#64:=by simpa only [if_pos eq] using cond
    have ptr:t.getReg .x15=rowAddr j:=(keep3794 s _ (by decide)).trans row
    have ad:t.getReg .x15+signExtend12 108#12=0x1b006c#64+w (4*j.val):=by rw [ptr];fin_cases j <;>rfl
    have E1:=b37ac_steps t pcT (by rw [ad];exact (show ∀k:Fin 12,accessValid (0x1b006c#64+w (4*k.val)) 4=true by decide +kernel) j)
    let u:=b37ac t
    have om:t.getWord32 (0x1b006c#64+w (4*j.val))=.ofNat 32 (offset j):=by
      trans s.getWord32 (0x1b006c#64+w (4*j.val));unfold MachineState.getWord32;rw [frame _ (distinct_offset n j)];exact off
    have o:u.getReg .x12=w (offset j):=by
      change (t.getWord32 (t.getReg .x15+signExtend12 108#12)).zeroExtend 64=_
      rw [ad,om];fin_cases j <;>rfl
    have up:u.pc=0x37b0#64:=by change t.pc+4=_;rw [pcT];rfl
    have E2:=b37b0_steps u up (by trivial)
    refine ⟨E0.trans (E1.trans E2),rfl,?_,c5,dBase,r5,store,frame,?_⟩
    · change (b37b0 u).getReg .x12=slotPtr j
      simp only [b37b0,b37b0Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,o]
      fin_cases j <;>rfl
    · exact (keep3794 s).trans ((keep37ac t).trans (c:=[.x12,.x16]) (keep37b0 u) (by decide) (by decide)) (by decide) (by decide)
  · rw [decide_eq_false eq];change Steps _ _ 7 7 (b37c4 t) ∧ _
    have E1:=b37c4_steps t (by simpa only [if_neg eq] using cond) (by trivial)
    exact ⟨E0.trans E1,rfl,rfl,c5,dBase,r5,store,frame,(keep3794 s).trans (keep37c4 t) (by decide) (by decide)⟩
#print axioms select_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
abbrev tail (s:MachineState) := b37d4 (b37d0 (b37c8 s))
abbrev tag (j:Fin 12) (owner:Nat) :=w (4096*owner+256*j.val)
structure TailIn (s:MachineState) (d:Decoded) (j:Fin 12) (owner height:Nat) : Prop where
  rowTest : s.getReg .x7=w j+0xfffffffffffffff5#64
  rowBase : s.getReg .x15=rowAddr j
  shape5 : s.getReg .x6=w (5*shp d.route j)
  capBase : s.getReg .x5=0xffd668#64
  digitsBase : s.getReg .x29=0x1b009c#64
  row5 : s.getReg .x28=w (5*j.val)
  rowTag : s.getReg .x10=w (256*j.val)
  ownerTag : s.getReg .x11=w (4096*owner)
  h : s.getReg .x13=w height
  leaf : s.getWord32 (0x1b003c#64+w (4*j.val))=.ofNat 32 (d.leaves j)
structure TailOut (s t:MachineState) (d:Decoded) (j:Fin 12) (owner height:Nat) : Prop where
  pc : t.pc=(if height=0 then 0x3ab4#64 else 0x37f4#64)
  depth : t.getReg .x7=4
  shortRow : t.getReg .x16=(if j.val=11 then 1 else 0)
  leaf : t.getReg .x17=w (d.leaves j)
  caps : t.getReg .x6=capAddr d.route j
  digits : t.getReg .x5=digitsAddr j
  baseTag : t.getReg .x20=tag j owner
  mask : t.getReg .x21=0x1ffffffffffff#64
  coeff : t.getReg .x23=22193
  ones : t.getReg .x30=0xffffffffffffffff#64
  regs : RegsPreserved [.x5,.x6,.x7,.x15,.x16,.x17,.x20,.x21,.x23,.x30] s t
  mem : ∀a,t.getMem a=s.getMem a

theorem tail_run (s:MachineState) (d:Decoded) (j:Fin 12) (owner:Nat) (height:Fin 5)
    (pc:s.pc=0x37c8#64) (inb:TailIn s d j owner height) (leafBound:d.leaves j<256) :
    Steps signImage s 11 11 (tail s) ∧ TailOut s (tail s) d j owner height :=by
  let a:=b37c8 s
  have E0:=b37c8_steps s pc (by trivial)
  have short:a.getReg .x16=(if j.val=11 then 1 else 0):=by
    simp only [a,b37c8,Result.toState_getReg,b37c8Sym.res,RegFile.get,E.eval,BinOp.eval,inb.rowTest]
    fin_cases j <;>rfl
  have base:a.getReg .x15=rowAddr j:=(keep37c8 s _ (by decide)).trans inb.rowBase
  have ad:a.getReg .x15+signExtend12 60#12=0x1b003c#64+w (4*j.val):=by rw [base];fin_cases j <;>rfl
  let b:=b37d0 a
  have E1:=b37d0_steps a rfl (by rw [ad];exact (show ∀k:Fin 12,accessValid (0x1b003c#64+w (4*k.val)) 4=true by decide +kernel) j)
  have leaf:b.getReg .x17=w (d.leaves j):=by
    change (a.getWord32 (a.getReg .x15+signExtend12 60#12)).signExtend 64=_
    rw [ad,show a.getWord32 (0x1b003c#64+w (4*j.val))=_ from inb.leaf]
    exact (show ∀k:Fin 256,(BitVec.ofNat 32 k.val).signExtend 64=w k.val by decide +kernel) ⟨_,leafBound⟩
  have E2:=b37d4_steps b rfl (by trivial)
  have nc(q:Reg)(h:q∉[.x7,.x16,.x17]):b.getReg q=s.getReg q:=
    ((keep37c8 s).trans (keep37d0 a) (by decide) (by decide) : RegsPreserved [.x7,.x16,.x17] s b) q h
  have bh:b.getReg .x13=w height:=(nc _ (by decide)).trans inb.h
  have c5:b.getReg .x5=0xffd668#64:=(nc _ (by decide)).trans inb.capBase
  have sh:b.getReg .x6=w (5*shp d.route j):=(nc _ (by decide)).trans inb.shape5
  have d0:b.getReg .x29=0x1b009c#64:=(nc _ (by decide)).trans inb.digitsBase
  have r5:b.getReg .x28=w (5*j.val):=(nc _ (by decide)).trans inb.row5
  have ow:b.getReg .x11=w (4096*owner):=(nc _ (by decide)).trans inb.ownerTag
  have jr:b.getReg .x10=w (256*j.val):=(nc _ (by decide)).trans inb.rowTag
  refine ⟨E0.trans (E1.trans E2),?_,rfl,(keep37d4 b _ (by decide)).trans ((keep37d0 a _ (by decide)).trans short),(keep37d4 b _ (by decide)).trans leaf,?_,?_,?_,rfl,rfl,rfl,?_,fun _=>rfl⟩
  · change (if b.getReg .x13==0#64 then 0x3ab4#64 else 0x37f4#64)=_
    rw [bh];fin_cases height <;>rfl
  · change b.getReg .x5+b.getReg .x6=_
    rw [c5,sh];cases d.route <;>fin_cases j <;>rfl
  · change b.getReg .x28+b.getReg .x29=_
    rw [r5,d0];fin_cases j <;>rfl
  · change b.getReg .x11+b.getReg .x10=_
    rw [ow,jr];exact (BitVec.ofNat_add ..).symm
  · exact ((keep37c8 s).trans (c:=[.x7,.x16,.x17]) (keep37d0 a) (by decide) (by decide)).trans (keep37d4 b) (by decide) (by decide)
#print axioms tail_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev ownerMatch (d:Decoded) (j:Fin 12) (owner:Nat) := decide (ownerAt d j=owner)
abbrev cycles (hit:Bool) := if hit then 50 else 42
abbrev steps (hit:Bool) := if hit then 44 else 39
abbrev runState (s:MachineState) (hit:Bool) := tail (mid (head s) hit)
structure Inputs (s:MachineState) (n:Fin 5) (j:Fin 12) (owner height idx:Nat) : Prop where
  sp : s.getReg .x2=TreeFrame.frameSp n
  row : s.getReg .x11=w j
  owner : s.getReg .x12=w owner
  ht : s.getReg .x13=w height
  ix : s.getReg .x14=w idx
structure Ready (d:Decoded) (j:Fin 12) (n:Fin 5) (owner height idx:Nat) (s t:MachineState) : Prop where
  pc : t.pc=(if height=0 then 0x3ab4#64 else 0x37f4#64)
  sp : t.getReg .x2=TreeFrame.frameSp n
  row : t.getReg .x31=w j
  dest : t.getReg .x19=s.getReg .x10
  fs : t.getReg .x22=0x1b00d8#64
  rowTag : t.getReg .x10=w (256*j.val)
  ownerTag : t.getReg .x11=w (4096*owner)
  h : t.getReg .x13=w height
  ix : t.getReg .x14=w idx
  slot : t.getReg .x12=if ownerMatch d j owner then slotPtr j else 0
  depth : t.getReg .x7=4
  shortRow : t.getReg .x16=if j.val=11 then 1 else 0
  leaf : t.getReg .x17=w (d.leaves j)
  caps : t.getReg .x6=capAddr d.route j
  digits : t.getReg .x5=digitsAddr j
  baseTag : t.getReg .x20=tag j owner
  mask : t.getReg .x21=0x1ffffffffffff#64
  coeff : t.getReg .x23=22193
  ones : t.getReg .x30=0xffffffffffffffff#64
  save : t.getMem (TreeFrame.cell n 88)=w owner
  mem : ∀a,a≠TreeFrame.cell n 88 → t.getMem a=s.getMem a

theorem run (s:MachineState) (d:Decoded) (j:Fin 12) (n:Fin 5) (owner:Fin 256) (height:Fin 5) (idx:Nat)
    (pc:s.pc=0x3740#64) (inb:Inputs s n j owner.val height.val idx) (mat:Material s d)
    (owBound:ownerAt d j<256) (leafBound:d.leaves j<256) :
    let hit:=ownerMatch d j owner.val
    Steps signImage s (steps hit) (cycles hit) (runState s hit) ∧ Ready d j n owner.val height.val idx s (runState s hit) :=by
  obtain ⟨E0,A⟩:=head_run s d j owner pc inb.row inb.owner mat owBound
  let a:=head s
  have off:a.getWord32 (0x1b006c#64+w (4*j.val))=.ofNat 32 (offset j):=by
    unfold MachineState.getWord32;rw [A.mem];exact mat.offsets j
  let hit:=ownerMatch d j owner.val
  let b:=mid a hit
  obtain ⟨E1,B⟩:=select_run a n j owner ⟨ownerAt d j,owBound⟩ A.pc ((A.other _ (by decide)).trans inb.sp) A.row
    ((A.other _ (by decide)).trans inb.owner) A.fsOwner A.row4 A.array A.rowBase off
  have ad:alignToDword (0x1b003c#64+w (4*j.val))≠TreeFrame.cell n 88:=
    (show ∀(d:Fin 5)(k:Fin 12),alignToDword (0x1b003c#64+w (4*k.val))≠TreeFrame.cell d 88 by decide +kernel) n j
  have lf:b.getWord32 (0x1b003c#64+w (4*j.val))=.ofNat 32 (d.leaves j):=by
    unfold MachineState.getWord32;rw [B.frame _ ad,A.mem];exact mat.leaves j
  have H:TailIn b d j owner height:=
    ⟨(B.regs _ (by decide)).trans A.rowTest,(B.regs _ (by decide)).trans A.rowBase,
      (B.regs _ (by decide)).trans A.shape5,B.capBase,B.digitsBase,B.row5,
      (B.regs _ (by decide)).trans A.rowTag,(B.regs _ (by decide)).trans A.ownerTag,
      (B.regs _ (by decide)).trans ((A.other _ (by decide)).trans inb.ht),lf⟩
  obtain ⟨E2,C⟩:=tail_run b d j owner height B.pc H leafBound
  have N:21+selCost hit+11=steps hit:=by cases hit <;>rfl
  have F:24+selCycles hit+11=cycles hit:=by cases hit <;>rfl
  have all:= (E0.trans E1).trans E2
  change Steps _ _ (21+selCost hit+11) (24+selCycles hit+11) _ at all
  rw [N,F] at all
  refine ⟨all,C.pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,C.depth,C.shortRow,C.leaf,C.caps,C.digits,C.baseTag,C.mask,C.coeff,C.ones,?_,?_⟩
  · exact (C.regs _ (by decide)).trans ((B.regs _ (by decide)).trans ((A.other _ (by decide)).trans inb.sp))
  · exact (C.regs _ (by decide)).trans ((B.regs _ (by decide)).trans A.row)
  · exact (C.regs _ (by decide)).trans ((B.regs _ (by decide)).trans A.dest)
  · exact (C.regs _ (by decide)).trans ((B.regs _ (by decide)).trans A.fs)
  · exact (C.regs _ (by decide)).trans H.rowTag
  · exact (C.regs _ (by decide)).trans H.ownerTag
  · exact (C.regs _ (by decide)).trans H.h
  · exact (C.regs _ (by decide)).trans ((B.regs _ (by decide)).trans ((A.other _ (by decide)).trans inb.ix))
  · exact (C.regs _ (by decide)).trans B.slot
  · exact (C.mem _).trans B.save
  · exact fun a h=>(C.mem a).trans ((B.frame a h).trans (A.mem a))
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
def words := b37f4Words++b381cWords++b383cWords++b385cWords++b387cWords
theorem code : CodeAt signImage 0x37f4#64 words :=
  Signer.Code.codeAt 2557 words (by decide) (by decide +kernel)
shrincs_block parentSym := symRun {noAlias:=true} words 0x37f4#64 42
abbrev setup (s:MachineState) := parentSym.res.toState s
theorem exec (n:Fin 5) (s:MachineState) (p:s.pc=0x37f4#64) (stk:s.getReg .x2=TreeFrame.frameSp n) :
    Steps signImage s 41 47 (setup s) :=by
  apply symRun_sound parentSym code s p
  apply stackValid_sound s _ stk
  exact (show ∀k:Fin 5, parentSym.res.st.obl.all (stackValid (TreeFrame.frameSp k))=true by decide +kernel) n

def writes : List Nat := [8,16,24,32,40,48,56,64,72,80]
theorem unchanged (n:Fin 5) (s:MachineState) (stk:s.getReg .x2=TreeFrame.frameSp n)
    (a:Word) (h:∀k∈writes,a≠TreeFrame.cell n k): (setup s).getMem a=s.getMem a :=by
  apply Result.toState_getMem_frame
  intro v hv
  simp only [parentSym.res,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Addr.eval,E.eval,stk] <;> first | apply h _ (by decide)
#print axioms exec
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv TreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev dt (j:Fin 12) (h:Nat):=rowDepth j.val-h
abbrev shrt (j:Fin 12):Word:=if j.val=11 then 1 else 0
abbrev rawD (j:Fin 12) (h:Nat):Word:=BinOp.eval (.w .sub) 4 (shrt j+w h)
abbrev rawGuard (j:Fin 12):Word:=(if BitVec.ult (w j.val+0xfffffffffffffffb#64) 1 then 1 else 0) ||| shrt j
abbrev down (h:Nat):Word:=BinOp.eval (.w .add) (w h) 0xffffffffffffffff#64
abbrev delta (j:Fin 12) (h:Nat):=w (dt j h*2^20)
abbrev captureStep (j:Fin 12) (h:Nat):=w (24*((guarded j.val).toNat+dt j h))
theorem math : ∀(j:Fin 12)(k:Fin 5),0<k.val → k.val≤rowDepth j.val →
    (rawD j k.val <<< 32) >>> 32=w (dt j k.val) ∧
    (rawD j k.val <<< 32) >>> 12=delta j k.val ∧
    down k.val=w (k.val-1) ∧
    rawGuard j*24#64+w (dt j k.val)*24#64=captureStep j k.val :=by decide +kernel
theorem leaf_shift : ∀(lf:Fin 256)(k:Fin 5),0<k.val →
    BinOp.eval (.w .srl) (w lf.val) (down k.val)=w (lf.val >>> (k.val-1)) :=by decide +kernel
theorem twicen : ∀ ix:Fin 16,(w ix.val <<< 33) >>> 32=w (2*ix.val) :=by decide +kernel
theorem cap_set : ∀ (j:Fin 12) (b:Bool), (if BitVec.ult 0 (if b then slotPtr j else 0) then 1#64 else 0#64)=(if b then 1 else 0) :=by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv TreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev expr (k:Nat) : E :=
  ((parentSym.res.st.mem.find? (fun p=>p.1.off==w k)).map Prod.snd).getD (.c 0)
theorem stored (n:Fin 5) (s:MachineState) (stk:s.getReg .x2=TreeFrame.frameSp n) (i:Fin 10):
    (setup s).getMem (TreeFrame.cell n (8+8*i.val))=(expr (8+8*i.val)).eval s:=by
  simp only [setup,Result.toState_getMem,parentSym.res,memEval,Addr.eval,E.eval,stk]
  fin_cases n <;>fin_cases i <;>rfl
#print axioms stored
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv TreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev rawDt (s:MachineState) := BinOp.eval (.w .sub) (s.getReg .x7) (s.getReg .x16+s.getReg .x13)
abbrev rawDown (s:MachineState) :=BinOp.eval (.w .add) (s.getReg .x13) 0xffffffffffffffff#64
abbrev rawGuardReg (s:MachineState) :Word :=
  (if BitVec.ult (s.getReg .x31+0xfffffffffffffffb#64) 1 then 1 else 0) ||| s.getReg .x16
abbrev selPtr (d:Decoded) (j:Fin 12) (owner:Nat) : Word := if ownerMatch d j owner then slotPtr j else 0
abbrev pairTag (j:Fin 12) (owner h:Nat) := delta j h+tag j owner+12#64
structure Values (d:Decoded) (j:Fin 12) (owner h idx:Nat) (s:MachineState) : Prop where
  level : (rawDt s <<< 32) >>> 32=w (dt j h)
  shifted : (rawDt s <<< 32) >>> 12=delta j h
  down : rawDown s=w (h-1)
  path : BinOp.eval (.w .srl) (s.getReg .x17) (rawDown s)=w (d.leaves j >>> (h-1))
  capOffset : rawGuardReg s*24#64+((rawDt s <<< 32) >>> 32)*24#64=captureStep j h
  twice : (s.getReg .x14 <<< 33) >>> 32=w (2*idx)
  live : (if BitVec.ult 0 (s.getReg .x12) then 1#64 else 0#64)=(if ownerMatch d j owner then 1 else 0)
  base : s.getReg .x11+s.getReg .x10=tag j owner

theorem values {d:Decoded} {j:Fin 12} {n:Fin 5} {owner:Nat} {before s:MachineState} (h:Fin 5) (idx:Fin 16)
    (H:Ready d j n owner h.val idx.val before s) (pos:0<h.val) (fit:h.val≤rowDepth j.val)
    (lf:d.leaves j<256) : Values d j owner h.val idx.val s :=by
  obtain ⟨de,shift,dd,cap⟩:=math j h pos fit
  have raw:rawDt s=rawD j h.val:=by unfold rawDt rawD;rw [H.depth,H.shortRow,H.h]
  have sub:rawDown s=TreeParent.down h.val:=by unfold rawDown down;rw [H.h]
  have gd:rawGuardReg s=rawGuard j:=by unfold rawGuardReg rawGuard;rw [H.row,H.shortRow]
  refine ⟨by rw [raw,de],by rw [raw,shift],sub.trans dd,?_,?_,?_,?_,?_⟩
  · rw [H.leaf,sub];exact leaf_shift ⟨_,lf⟩ h pos
  · rw [gd,raw,de,cap]
  · rw [H.ix];exact twicen idx
  · rw [H.slot];exact cap_set j (ownerMatch d j owner)
  · rw [H.ownerTag,H.rowTag];exact (BitVec.ofNat_add ..).symm
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv TreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev loc (s:MachineState) (n:Fin 5) (k:Nat) := s.getMem (TreeFrame.cell n k)
structure Locals (d:Decoded) (j:Fin 12) (n:Fin 5) (owner h idx:Nat) (out:Word) (s:MachineState) : Prop where
  shift : loc s n 8=delta j h
  index : loc s n 16=w idx
  tagBase : loc s n 24=tag j owner
  dest : loc s n 32=out
  chainTag : loc s n 40=pairTag j owner h
  unsigned : loc s n 48=0xffffffff#64
  siblingTest : loc s n 56=w (d.leaves j >>> (h-1))
  digit : loc s n 64=digitsAddr j+w (dt j h)
  cap : loc s n 72=capAddr d.route j+w (dt j h)
  childHeight : loc s n 80=w (h-1)
  ownerWord : loc s n 88=w owner

theorem locals {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h idx:Nat} {before s:MachineState}
    (H:Ready d j n owner h idx before s) (V:Values d j owner h idx s) :
    Locals d j n owner h idx (before.getReg .x10) (setup s) :=by
  constructor
  · exact (stored n s H.sp 0).trans V.shifted
  · exact (stored n s H.sp 1).trans H.ix
  · exact (stored n s H.sp 2).trans H.baseTag
  · exact (stored n s H.sp 3).trans H.dest
  · apply (stored n s H.sp 4).trans
    change ((rawDt s <<< 32) >>> 12+(s.getReg .x11+s.getReg .x10))+12#64=_
    rw [V.shifted,V.base]
  · apply (stored n s H.sp 5).trans
    change (s.getReg .x30 >>> 32)=_;rw [H.ones];rfl
  · exact (stored n s H.sp 6).trans V.path
  · apply (stored n s H.sp 7).trans
    change s.getReg .x5+((rawDt s <<< 32) >>> 32)=_;rw [H.digits,V.level]
  · apply (stored n s H.sp 8).trans
    change s.getReg .x6+((rawDt s <<< 32) >>> 32)=_;rw [H.caps,V.level]
  · exact (stored n s H.sp 9).trans V.down
  · apply (unchanged n s H.sp _ ?_).trans H.save
    intro k hk;unfold writes at hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h|h|h|h|h|h|h <;>subst k <;>fin_cases n <;>decide +kernel

theorem Locals.keep {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h idx:Nat} {out:Word} {s t:MachineState}
    (L:Locals d j n owner h idx out s)
    (held:∀i:Fin 11,loc t n (8+8*i.val)=loc s n (8+8*i.val)) :
    Locals d j n owner h idx out t :=
  ⟨(held 0).trans L.shift,(held 1).trans L.index,(held 2).trans L.tagBase,(held 3).trans L.dest,
   (held 4).trans L.chainTag,(held 5).trans L.unsigned,(held 6).trans L.siblingTest,(held 7).trans L.digit,
   (held 8).trans L.cap,(held 9).trans L.childHeight,(held 10).trans L.ownerWord⟩
#print axioms locals
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
open Forest.TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev fixedRegs : List Reg := [.x2,.x18,.x19,.x21,.x22,.x23,.x25,.x26,.x27]
structure Fixed (d:Decoded) (j:Fin 12) (n:Fin 5) (owner h idx:Nat) (s:MachineState) : Prop where
  sp : s.getReg .x2=TreeFrame.frameSp n
  capture : s.getReg .x18=(if ownerMatch d j owner then 1 else 0)
  increment : s.getReg .x19=0x10000000#64
  mask : s.getReg .x21=0x1ffffffffffff#64
  fs : s.getReg .x22=0x1b00d8#64
  coeff : s.getReg .x23=22193
  baseIndex : s.getReg .x25=w (2*idx)
  divisor : s.getReg .x26=36079
  outSlot : s.getReg .x27=selPtr d j owner+captureStep j h
theorem Fixed.keep {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h idx:Nat} {s t:MachineState}
    (F:Fixed d j n owner h idx s) (held:∀q∈fixedRegs,t.getReg q=s.getReg q):Fixed d j n owner h idx t :=
  ⟨(held _ (by decide)).trans F.sp,(held _ (by decide)).trans F.capture,(held _ (by decide)).trans F.increment,
   (held _ (by decide)).trans F.mask,(held _ (by decide)).trans F.fs,(held _ (by decide)).trans F.coeff,
   (held _ (by decide)).trans F.baseIndex,(held _ (by decide)).trans F.divisor,(held _ (by decide)).trans F.outSlot⟩
structure Phase (j:Fin 12) (n:Fin 5) (second:Bool) (s:MachineState) : Prop where
  writeTo : s.getReg .x8=TreeFrame.childBank n second
  flag : s.getReg .x24=if second then 0 else 1
  row : s.getReg .x31=w j
  bit : s.getReg .x15=w second.toNat
structure Controller (d:Decoded) (j:Fin 12) (n:Fin 5) (owner h idx:Nat) (out:Word)
    (second:Bool) (s:MachineState) : Prop where
  fixed : Fixed d j n owner h idx s
  locals : Locals d j n owner h idx out s
  phase : Phase j n second s

theorem prepared {d:Decoded} {j:Fin 12} {n:Fin 5} {owner:Nat} {before s:MachineState} (h:Fin 5) (idx:Fin 16)
    (H:Ready d j n owner h.val idx.val before s) (pos:0<h.val) (fit:h.val≤rowDepth j.val)
    (lf:d.leaves j<256) :
    Steps signImage s 41 47 (setup s) ∧ (setup s).pc=0x38b8#64 ∧
    Controller d j n owner h.val idx.val (before.getReg .x10) false (setup s) ∧
    (∀a,(∀k∈writes,a≠TreeFrame.cell n k) → (setup s).getMem a=s.getMem a) :=by
  have V:=values h idx H pos fit lf
  have E:=exec n s (by simpa only [if_neg (by omega : h.val≠0)] using H.pc) H.sp
  refine ⟨E,rfl,⟨⟨H.sp,V.live,rfl,H.mask,H.fs,H.coeff,V.twice,rfl,?_⟩,locals H V,⟨?_,rfl,H.row,rfl⟩⟩,unchanged n s H.sp⟩
  · change s.getReg .x12+(rawGuardReg s*24#64+((rawDt s <<< 32) >>> 32)*24#64)=_
    rw [H.slot,V.capOffset]
  · change s.getReg .x2+152#64=_
    rw [H.sp];rfl

abbrev childIx (idx:Nat) (second:Bool) :=2*idx+second.toNat
theorem index_bits : ∀(idx:Fin 16)(second:Bool),
    w second.toNat ||| w (2*idx.val) = w (childIx idx.val second) ∧
    ((w (childIx idx.val second)).truncate 32).signExtend 64=w (childIx idx.val second) :=by decide +kernel
structure Child (d:Decoded) (j:Fin 12) (n:Fin 5) (owner h idx:Nat) (out:Word)
    (second:Bool) (s:MachineState) : Prop where
  call : TreeTable.Inputs s n j owner (h-1) (childIx idx second)
  pc : s.pc=0x3708#64
  ra : s.getReg .x1=0x38dc#64
  dest : s.getReg .x10=TreeFrame.cell n 128
  index : s.getReg .x9=w (childIx idx second)
  rowCopy : s.getReg .x20=w j
  writeTo : s.getReg .x8=TreeFrame.childBank n second
  flag : s.getReg .x24=if second then 0 else 1
  fixed : Fixed d j n owner h idx s
  locals : Locals d j n owner h idx out s

theorem call {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h:Nat} (idx:Fin 16) {out:Word} {second:Bool} {s:MachineState}
    (pc:s.pc=0x38b8#64) (ctl:Controller d j n owner h idx.val out second s) :
    Steps signImage s 9 9 (b38b8 s) ∧ Child d j n owner h idx.val out second (b38b8 s) ∧
    ∀a,(b38b8 s).getMem a=s.getMem a:=by
  obtain ⟨E,C⟩:=TreeFrame.callChild n s pc ctl.fixed.sp
  obtain ⟨ib,ext⟩:=index_bits idx second
  have both:s.getReg .x15 ||| s.getReg .x25=w (childIx idx.val second):=by rw [ctl.phase.bit,ctl.fixed.baseIndex,ib]
  have F:Fixed d j n owner h idx.val (b38b8 s):=by
    apply ctl.fixed.keep
    intro q hq;exact SymState.regsPreserved (st:=b38b8Sym.res.st) (clob:=[.x1,.x9,.x10,.x11,.x12,.x13,.x14,.x20]) (by decide) s _ q (by
      intro qcl;have dis:∀r∈fixedRegs,r∉[.x1,.x9,.x10,.x11,.x12,.x13,.x14,.x20]:=by decide
      exact dis q hq qcl)
  refine ⟨E,⟨⟨C.sp,C.hgt.trans ctl.phase.row,C.level.trans ctl.locals.ownerWord,
    C.tree.trans ctl.locals.childHeight,?_⟩,C.pc,C.ra,C.dest,C.index.trans both,C.heightCopy.trans ctl.phase.row,
    ctl.phase.writeTo,ctl.phase.flag,F,ctl.locals.keep (fun i=>C.mem _)⟩,C.mem⟩
  rw [C.child,both,ext]
#print axioms prepared
#print axioms call
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
open Forest.TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev current (n:Fin 4):Fin 5:=⟨n.val,by omega⟩
theorem child_enter {d:Decoded} {j:Fin 12} (n:Fin 4) {owner h idx:Nat} {out:Word} {second:Bool} {s:MachineState}
    (C:Child d j (current n) owner h idx out second s) :
    let t:=TreeFrame.entered s
    Steps signImage s 14 14 t ∧ t.pc=0x3740#64 ∧ t.getReg .x10=TreeFrame.cell (current n) 128 ∧
    Inputs t n.succ j owner (h-1) (childIx idx second) ∧ TreeFrame.Saved n.succ s t ∧
    ∀k:Fin 432,t.getMem (TreeFrame.cell (current n) k)=s.getMem (TreeFrame.cell (current n) k):=by
  obtain ⟨E,F⟩:=TreeFrame.enter n.succ s C.pc C.call.sp
  exact ⟨E,F.pc,(F.regs _ (by decide)).trans C.dest,⟨F.sp,(F.regs _ (by decide)).trans C.call.row,
    (F.regs _ (by decide)).trans C.call.owner,(F.regs _ (by decide)).trans C.call.ht,
    (F.regs _ (by decide)).trans C.call.ix⟩,F.saved,TreeFrame.enter_preserves_parent n F⟩

structure Returned (d:Decoded) (j:Fin 12) (n:Fin 5) (owner h idx:Nat) (out:Word)
    (second:Bool) (s:MachineState) : Prop where
  pc : s.pc=0x38dc#64
  index : s.getReg .x9=w (childIx idx second)
  rowCopy : s.getReg .x20=w j
  writeTo : s.getReg .x8=TreeFrame.childBank n second
  flag : s.getReg .x24=if second then 0 else 1
  fixed : Fixed d j n owner h idx s
  locals : Locals d j n owner h idx out s
theorem resume {d:Decoded} {j:Fin 12} (n:Fin 4) {owner h idx:Nat} {out:Word} {second:Bool} {s pre t:MachineState}
    (C:Child d j (current n) owner h idx out second s) (R:TreeFrame.Returned n.succ s pre t)
    (bank:∀i:Fin 11,loc t (current n) (8+8*i.val)=loc s (current n) (8+8*i.val)) :
    Returned d j (current n) owner h idx out second t :=by
  have E : t.pc=0x38dc#64:=by rw [R.pc,C.ra];rfl
  have sp:t.getReg .x2=s.getReg .x2:=R.sp.trans C.call.sp.symm
  have F:Fixed d j (current n) owner h idx t:=by
    apply C.fixed.keep
    intro q hq
    by_cases qsp:q=.x2
    · subst q;exact sp
    · have h:∃k,TreeFrame.slot q=some k:=by
        cases q <;> simp [fixedRegs,TreeFrame.slot] at hq qsp ⊢
      obtain ⟨k,hk⟩:=h;exact R.saved q k hk
  exact ⟨E,(R.saved _ 408 rfl).trans C.index,(R.saved _ 384 rfl).trans C.rowCopy,
    (R.saved _ 416 rfl).trans C.writeTo,(R.saved _ 352 rfl).trans C.flag,F,C.locals.keep bank⟩

theorem accept_child {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h idx:Nat} {out:Word} (second:Bool) (s:MachineState)
    (pc:s.pc=0x3898#64) (F:Fixed d j n owner h idx s) (L:Locals d j n owner h idx out s)
    (dst:s.getReg .x8=TreeFrame.childBank n second) (flag:s.getReg .x24=if second then 0 else 1)
    (row:s.getReg .x31=w j) :
    let t:=b3898 s
    Steps signImage s 8 8 t ∧ t.pc=(if second then 0x39f0#64 else 0x38b8#64) ∧
    TreeFrame.Bank t (TreeFrame.childBank n second) (s.getReg .x11) (s.getReg .x12) (s.getReg .x10) ∧
    Controller d j n owner h idx out true t ∧
    (∀a,a≠TreeFrame.childBank n second → a≠TreeFrame.childBank n second+8#64 → a≠TreeFrame.childBank n second+16#64 →
      t.getMem a=s.getMem a) :=by
  obtain ⟨E,P,B,writeTo,bit,zero,M⟩:=TreeFrame.saveChild n s second pc F.sp dst flag
  have F2:Fixed d j n owner h idx (b3898 s):=by
    apply F.keep
    intro q hq
    exact SymState.regsPreserved (st:=b3898Sym.res.st) (clob:=[.x8,.x10,.x15,.x24]) (by decide) s _ q (by
      intro qcl;have dis:∀r∈fixedRegs,r∉[.x8,.x10,.x15,.x24]:=by decide
      exact dis q hq qcl)
  have L2:Locals d j n owner h idx out (b3898 s):=by
    apply L.keep
    intro i
    have dists:∀(n:Fin 5)(z:Bool)(i:Fin 11),TreeFrame.cell n (8+8*i.val)≠TreeFrame.childBank n z ∧
        TreeFrame.cell n (8+8*i.val)≠TreeFrame.childBank n z+8#64 ∧ TreeFrame.cell n (8+8*i.val)≠TreeFrame.childBank n z+16#64 :=by decide +kernel
    obtain ⟨a,b,c⟩:=dists n second i;exact M _ a b c
  exact ⟨E,P,B,⟨F2,L2,⟨writeTo,zero,row,bit⟩⟩,M⟩
#print axioms child_enter
#print axioms resume
#print axioms accept_child
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev capN (d:Decoded) (j:Fin 12) (k:Nat) :=(rowCaps d.route j)[k]?.getD 0
abbrev sibling (lf h c:Nat) :=decide (((lf >>> (h-1)) ^^^ 1)=c)
abbrev flagWord (b:Bool):Word:=if b then 1 else 0
def physicalFlag (path child:Word):Word :=
  if BitVec.ult (BinOp.eval (.w .add) (path ^^^ child) 0 + 0xffffffffffffffff#64) 1 then 1 else 0
theorem flag_value : ∀(p:Fin 256)(c:Fin 32),physicalFlag (w p.val) (w c.val)=flagWord (decide ((p.val ^^^ 1)=c.val)) :=by decide +kernel
theorem mask_flag (own test:Bool) (x:Word) :
    (0#64-(flagWord own &&& flagWord test)) &&& x=(if own && test then x else 0) :=by
  cases own <;>cases test <;>simp [flagWord] <;> exact BitVec.allOnes_and
theorem num8 (x:Nat) (lt:x<256) : (BitVec.ofNat 8 x).zeroExtend 64=w x:=
  (show ∀k:Fin 256,(BitVec.ofNat 8 k.val).zeroExtend 64=w k.val by decide +kernel) ⟨x,lt⟩
theorem caps_small : ∀(r:Bool)(j:Fin 12)(k:Fin 5),((rowCaps r j)[k.val]?.getD 0)<256:=by decide +kernel
theorem depthIndex (j:Fin 12) (h:Nat):dt j h<5:=by
  have B : rowDepth j.val≤4:= (show ∀k:Fin 12,rowDepth k.val≤4 by decide +kernel) j
  unfold dt;omega
structure BranchData (s:MachineState) (d:Decoded) (j:Fin 12) (h:Nat) : Prop where
  cap : (s.getByte (capAddr d.route j+w (dt j h))).zeroExtend 64=w (capN d j (dt j h))
  digit : (s.getByte (digitsAddr j+w (dt j h))).zeroExtend 64=w (d.digits j (dt j h))
theorem branchData {s:MachineState} {d:Decoded} (j:Fin 12) (h:Nat) (mat:Material s d)
    (bound:d.digits j (dt j h)<256):BranchData s d j h:=by
  let k:Fin 5:=⟨dt j h,depthIndex j h⟩
  have ad:digitsAddr j+w k.val=0x1b009c#64+w (5*j.val+k.val):=
    (show ∀(j:Fin 12)(k:Fin 5),digitsAddr j+w k.val=0x1b009c#64+w (5*j.val+k.val) by decide +kernel) j k
  constructor
  · rw [mat.caps j k];exact num8 _ (caps_small d.route j k)
  · rw [ad,mat.digits j k];exact num8 _ bound
#print axioms branchData
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
open Forest.TreeBlocks.Block
set_option autoImplicit false
abbrev loadRegs : List Reg := [.x10,.x11,.x12,.x13,.x14,.x17]
theorem R38dc (s:MachineState) : RegsPreserved loadRegs s (b38dc s) :=by
  exact SymState.regsPreserved (st:=b38dcSym.res.st) (by decide) s _
theorem R38e0 (s:MachineState) : RegsPreserved loadRegs s (b38e0 s) :=by
  intro q h;cases q <;>first | (exfalso;apply h;decide) | rfl
theorem R38e4 (s:MachineState) : RegsPreserved loadRegs s (b38e4 s) :=by
  exact SymState.regsPreserved (st:=b38e4Sym.res.st) (by decide) s _
theorem R38e8 (s:MachineState) : RegsPreserved loadRegs s (b38e8 s) :=by
  intro q h;cases q <;>first | (exfalso;apply h;decide) | rfl
theorem R38ec (s:MachineState) : RegsPreserved loadRegs s (b38ec s) :=by
  exact SymState.regsPreserved (st:=b38ecSym.res.st) (by decide) s _
theorem R3900 (s:MachineState) : RegsPreserved loadRegs s (b3900 s) :=by
  exact SymState.regsPreserved (st:=b3900Sym.res.st) (by decide) s _
abbrev reloaded (s:MachineState) := (b3900 (b38ec (b38e8 (b38e4 (b38e0 (b38dc s))))))
theorem reload_regs (s:MachineState) : RegsPreserved loadRegs s (reloaded s) :=by
  let a1:=b38dc s
  let a2:=b38e0 a1
  let a3:=b38e4 a2
  let a4:=b38e8 a3
  let a5:=b38ec a4
  let a6:=b3900 a5
  intro q h
  apply (R3900 a5 q h).trans
  apply (R38ec a4 q h).trans
  apply (R38e8 a3 q h).trans
  apply (R38e4 a2 q h).trans
  apply (R38e0 a1 q h).trans
  apply (R38dc s q h).trans
  rfl
theorem reload_mem (s:MachineState) (x:Word) : (reloaded s).getMem x=s.getMem x:=rfl
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end
