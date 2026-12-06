import ShrincsGolfCandidate.Caps2833.PacketRaw
import ShrincsGolfCandidate.Caps2833.PacketLowSeven
import ShrincsGolfCandidate.Caps2833.PacketTrim
import ShrincsGolfCandidate.Caps2833.PacketDisposition

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketKeygenCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

/-- The complete emitted expand_rank_group subroutine, including unusual threshold-equality input. -/
theorem physical : KeygenCall :=by
  intro s g input output frame ans pc arg
  let c:=PacketInitialKeygen.config g ans input output frame
  have size : g≤512:=by rcases arg.supported with h|h|h <;> omega
  obtain ⟨kd,b,d,start,kdB,ready,frB,frD,memD,memB⟩:=PacketInitialKeygen.enter s g input output frame ans pc arg
  obtain ⟨kl,cl,u,loop,klB,clB,inv,frU,memU⟩:=PacketLoop.all c (PacketIterationKeygen.one s g input output frame ans arg) size b ready
  obtain ⟨kv,cv,v,choose,kvB,cvB,pcV,flagV,frV,nodes,memV⟩:=PacketSelectionKeygen.select u s g input output frame ans arg inv
  obtain ⟨t,restore,done,stackT,statusT,r8,r9,r18,r19,r20,r21,r22,r23,r24,r25,frT,memT⟩:=
    PacketStack.pop PacketStack.keygen_restore v frame pcV ((frV .x2 (by decide)).trans inv.stack) ⟨arg.stackAlign,arg.stackArea.ok⟩
  have keep (x : Word) (out : away x output.toNat (24*g)) (scratch : away x (frame.toNat+16) 1024) :
      v.getMem x=(PacketStack.saved d frame).getMem x:=
    (memV x out).trans ((memU x ⟨out,scratch⟩).trans (memB x scratch))
  have saved (n : Nat) (lo : 1040≤n) (hi : n≤1112) : v.getMem (frame+BitVec.ofNat 64 n)=(PacketStack.saved d frame).getMem (frame+BitVec.ofNat 64 n):=by
    obtain ⟨h0,h1⟩:=PacketSaved.separated frame output g n arg.stackArea.ok arg.outputBelowStack lo hi
    exact keep _ h0 h1
  have ra:v.getReg .x1=s.getReg .x1:=(frV .x1 (by decide)).trans ((frU .x1 (by decide)).trans (frB .x1 (by decide)))
  refine ⟨_,_,t,((start.trans loop).trans choose).trans restore,by omega,by omega,
    by rwa [ra] at done,statusT.trans flagV,?_,fun a ha k=>(memT _).trans (nodes a ha k),?_⟩
  · intro r hr
    cases r
    case x0 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x1 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x2 => exact stackT.trans arg.stack.symm
    case x3 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x4 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x5 => exact False.elim (hr (by decide))
    case x6 => exact False.elim (hr (by decide))
    case x7 => exact False.elim (hr (by decide))
    case x8 => exact r8.trans ((saved 1112 (by decide) (by decide)).trans ((PacketSaved.get8 d frame).trans (frD .x8 (by decide))))
    case x9 => exact r9.trans ((saved 1104 (by decide) (by decide)).trans ((PacketSaved.get9 d frame).trans (frD .x9 (by decide))))
    case x10 => exact False.elim (hr (by decide))
    case x11 => exact False.elim (hr (by decide))
    case x12 => exact False.elim (hr (by decide))
    case x13 => exact False.elim (hr (by decide))
    case x14 => exact False.elim (hr (by decide))
    case x15 => exact False.elim (hr (by decide))
    case x16 => exact False.elim (hr (by decide))
    case x17 => exact False.elim (hr (by decide))
    case x18 => exact r18.trans ((saved 1096 (by decide) (by decide)).trans ((PacketSaved.get18 d frame).trans (frD .x18 (by decide))))
    case x19 => exact r19.trans ((saved 1088 (by decide) (by decide)).trans ((PacketSaved.get19 d frame).trans (frD .x19 (by decide))))
    case x20 => exact r20.trans ((saved 1080 (by decide) (by decide)).trans ((PacketSaved.get20 d frame).trans (frD .x20 (by decide))))
    case x21 => exact r21.trans ((saved 1072 (by decide) (by decide)).trans ((PacketSaved.get21 d frame).trans (frD .x21 (by decide))))
    case x22 => exact r22.trans ((saved 1064 (by decide) (by decide)).trans ((PacketSaved.get22 d frame).trans (frD .x22 (by decide))))
    case x23 => exact r23.trans ((saved 1056 (by decide) (by decide)).trans ((PacketSaved.get23 d frame).trans (frD .x23 (by decide))))
    case x24 => exact r24.trans ((saved 1048 (by decide) (by decide)).trans ((PacketSaved.get24 d frame).trans (frD .x24 (by decide))))
    case x25 => exact r25.trans ((saved 1040 (by decide) (by decide)).trans ((PacketSaved.get25 d frame).trans (frD .x25 (by decide))))
    case x26 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x27 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x28 => exact False.elim (hr (by decide))
    case x29 => exact False.elim (hr (by decide))
    case x30 => exact False.elim (hr (by decide))
    case x31 => exact False.elim (hr (by decide))
  · intro a h0 h1
    have h2:away a (frame.toNat+16) 1024:=by rcases h1 with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
    have h3:away a (frame.toNat+1040) 80:=by rcases h1 with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
    exact (memT a).trans ((keep a h0 h2).trans ((PacketRanges.save_away d frame a arg.stackArea.ok h3).trans (memD a)))
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketKeygenCall
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTailSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketContract
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24]

theorem store (s : MachineState) (g j : Nat) (input output lo rem : Word) (ans : Nat→BitVec 256)
    (room : j<g) (ok : g=512 ∨ g=44 ∨ g=296) (pc : s.pc=0x3e68#64)
    (index : s.getReg .x17=BitVec.ofNat 64 j) (stride : s.getReg .x31=24#64) (dest : s.getReg .x12=output)
    (source : s.getReg .x10=input) (bit : s.getReg .x19=BitVec.ofNat 64 (113*j))
    (low : s.getReg .x21=lo) (offset : s.getReg .x18=BitVec.ofNat 64 (113*j%8))
    (r : s.getReg .x9=rem) (stop : s.getReg .x6=BitVec.ofNat 64 g)
    (tape : TapeAt s input g ans) (aligned : input.toNat%8=0) (alignOut : output.toNat%8=0)
    (area : input.toNat+32*physicalCount g≤MEMORY_BYTES) (oa : output.toNat+24*g≤MEMORY_BYTES)
    (apart : input.toNat+32*physicalCount g+8≤output.toNat) :
    let high:=BitVec.ofNat 64 (plane ans 0 (lowWords g)/2^(113*j+64)%2^49)
    let d:=output+BitVec.ofNat 64 (24*j)
    ∃ t,Steps signImage s 32 35 t ∧ t.pc=(if j+1=g then 0x3fec#64 else 0x3ee8#64) ∧
       t.getReg .x17=BitVec.ofNat 64 (j+1) ∧ RegsPreserved regs s t ∧
       ∀ x,t.getMem x=(PacketStore.triple s d lo high rem).getMem x :=by
  dsimp only
  let ix : Fin 512:=⟨j,by rcases ok with rfl|rfl|rfl <;> omega⟩
  let sh : Fin 8:=⟨113*j%8,Nat.mod_lt _ (by decide)⟩
  let start:=113*j/8
  let dst:=output+BitVec.ofNat 64 (24*j)
  let p:=input+BitVec.ofNat 64 (start+8)
  have ranges:=PacketWindow.ranges g j ok room
  have v0 : accessValid dst 8=true:=by
    simpa only [slot,Fin.val_zero,Nat.mul_zero,Nat.add_zero] using PacketStore.valid output j g room alignOut oa 0
  let a:=PacketCellSign.b1aa8 s
  obtain ⟨mid,ipA,stA,rawA,frA,memA⟩:=PacketCellSign.middle s ix input output lo pc index stride dest source bit low v0
  have beyond : input.toNat+32*physicalCount g≤dst.toNat:=by
    have d:=PacketStore.natural output j g room oa 0
    simp only [slot,Fin.val_zero,Nat.mul_zero,Nat.add_zero] at d
    dsimp only [dst];omega
  have afterStore:=PacketEffects.one_below s input dst lo g ans tape area beyond
  have tapeA:=PacketEffects.tape_congr _ a _ _ _ afterStore memA
  have within : ∀ b : Fin 7, accessValid (p+BitVec.ofNat 64 b.val) 1=true :=fun b=>
    PacketGathers.acc input g (start+8) b.val area (by have:=b.isLt;dsimp only [start];omega)
  obtain ⟨b,collect,ipB,highB,frB,memB⟩:=PacketLowSeven.run PacketLowSeven.sign_at a p ipA rawA within
  have value : (b.getReg .x19).toNat=PacketWindow.gather (PacketWindow.byte (plane ans 0 (lowWords g))) (start+8) 7 :=by
    rw [highB];exact PacketGathers.seven _ _ _ _ tapeA aligned area _ (by dsimp only [start];omega)
  have highN:=PacketSplice.high (plane ans 0 (lowWords g)) start sh (b.getReg .x19) value
  have highBV : PacketCellFacts.masked (b.getReg .x19) sh.val = BitVec.ofNat 64 (plane ans 0 (lowWords g)/2^(113*j+64)%2^49) :=by
    apply BitVec.eq_of_toNat_eq
    rw [highN,ranges.2.2,BitVec.toNat_ofNat]
    have room:=Nat.mod_lt (plane ans 0 (lowWords g)/2^(113*j+64)) (by decide : 0<2^49)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have a8 : accessValid (dst+8#64) 8=true:=(PacketStore.field output j 1) ▸ PacketStore.valid output j g room alignOut oa 1
  have a16 : accessValid (dst+16#64) 8=true:=(PacketStore.field output j 2) ▸ PacketStore.valid output j g room alignOut oa 2
  obtain ⟨endStep,endPc,next,frT,memT⟩:=PacketCellSign.finish b j g room (by rcases ok with rfl|rfl|rfl <;> decide)
    sh dst (b.getReg .x19) rem ipB ((frB .x17 (by decide)).trans ((frA .x17 (by decide)).trans index))
    ((frB .x6 (by decide)).trans ((frA .x6 (by decide)).trans stop)) rfl
    ((frB .x18 (by decide)).trans ((frA .x18 (by decide)).trans offset)) ((frB .x20 (by decide)).trans stA)
    ((frB .x9 (by decide)).trans ((frA .x9 (by decide)).trans r)) a8 a16
  refine ⟨_,(mid.trans collect).trans endStep,endPc,next,?_,?_⟩
  · intro j h
    have sm : j∉[Reg.x19,.x20] ∧ j∉[Reg.x19,.x21,.x22,.x23,.x24] ∧ j∉[Reg.x17,.x18] :=by
      cases j <;> first | exact False.elim (h (by decide)) | decide
    exact (frT j sm.2.2).trans ((frB j sm.2.1).trans (frA j sm.1))
  · intro x
    rw [highBV] at memT
    exact (memT x).trans (PacketEffects.store_congr _ _ _ _
      (PacketEffects.store_congr _ _ _ _ (fun y=>(memB y).trans (memA y))) x)
#print axioms store
end ShrincsGolfCandidate.Caps2833.PacketTailSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketIterationSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

/-- One complete pass of the actual per-label loop, including the quotient,
    discarded leading zeroes, low-bit windows, three writes, and the back edge. -/
theorem one (origin : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256)
    (arg : Arguments origin g input output frame (signTables g) 0xffc668#64 ans) :
  Iteration signImage (PacketInitialSign.config g ans input output frame) :=by
  intro j s lt inv
  let c:=PacketInitialSign.config g ans input output frame
  let xs:=active c j
  let next:=active c (j+1)
  let base:=frame+12#64
  let lo:=PacketFields.data g ans j 0
  let hi:=PacketFields.data g ans j 1
  let rem:=PacketFields.data g ans j 2
  let d:=output+BitVec.ofNat 64 (24*j)
  have within : j<g:=lt
  have width : xs.length≤256:=PacketDisposition.active_bound g j ans arg.supported
  have width' : next.length≤256:=PacketDisposition.active_bound g (j+1) ans arg.supported
  have pc := inv.pc
  change s.pc=(if j=g then 0x3fec#64 else 0x3ee8#64) at pc
  rw [if_neg (by omega : j≠g)] at pc
  have baseN : base.toNat=frame.toNat+12:=PacketRanges.addr_nat frame arg.stackArea.ok 12 (by decide)
  have fa:=arg.stackAlign
  have fr : frame.toNat+1120≤16777216:=arg.stackArea.ok
  have aligned : base.toNat%4=0 :=by omega
  have room : base.toNat+4*xs.length+4≤MEMORY_BYTES:=by change _≤16777216;omega
  obtain ⟨kd,cd,u,division,bkd,bcd,pcU,countU,remU,arryU,regU,memU⟩:=PacketDigitSign.physical base s xs.length width room aligned pc inv.count inv.base inv.multiplier inv.negative
  have arr : reads s base xs.length=xs:=inv.array
  rw [arr] at countU remU arryU memU
  have next_def : PacketLongDiv.remain xs 1=next:=rfl
  rw [next_def] at countU arryU
  have remainder : u.getReg .x9=rem:=BitVec.eq_of_toNat_eq (remU.trans (PacketFields.digit g j ans))
  have plen : (PacketLongDiv.pass xs 0).1.length≤256:=by rw [PacketLongDiv.pass_length];exact width
  have ukeep (x : Word) (h : away x (frame.toNat+16) 1024) : u.getMem x=s.getMem x:=
    (memU x).trans (PacketRanges.writes_away s frame _ x arg.stackAlign arg.stackArea.ok plen h)
  have tapeU:=PacketIterationMemory.raw_congr s u g input frame ans inv.tape arg.sourceArea.ok arg.sourceBelowStack
    (fun x h=>ukeep x (Or.inl (by omega)))
  obtain ⟨kl,cl,b,low,bkl,bcl,pcB,bit,shift,lowB,regB,memB⟩:=PacketReadSign.low u g j input ans within arg.supported pcU
    ((regU .x17 (by decide)).trans inv.idx) ((regU .x28 (by decide)).trans inv.width) ((regU .x10 (by decide)).trans inv.raw)
    ((regU .x5 (by decide)).trans inv.ptr) ((regU .x29 (by decide)).trans inv.byteTest) tapeU arg.sourceAlign arg.sourceArea.ok
  have tapeB:=PacketEffects.tape_congr u b _ _ _ tapeU memB
  obtain ⟨t,last,pcT,idxT,regT,memT⟩:=PacketTailSign.store b g j input output lo rem ans within arg.supported pcB
    ((regB .x17 (by decide)).trans ((regU .x17 (by decide)).trans inv.idx))
    ((regB .x31 (by decide)).trans ((regU .x31 (by decide)).trans inv.stride))
    ((regB .x12 (by decide)).trans ((regU .x12 (by decide)).trans inv.buffer))
    ((regB .x10 (by decide)).trans ((regU .x10 (by decide)).trans inv.raw)) bit lowB shift
    ((regB .x9 (by decide)).trans remainder) ((regB .x6 (by decide)).trans ((regU .x6 (by decide)).trans inv.stop))
    tapeB arg.sourceAlign arg.outputAlign arg.sourceArea.ok arg.outputArea.ok arg.sourceBeforeOutput
  have finalMem (x : Word) : t.getMem x=(PacketStore.triple b d lo hi rem).getMem x:=memT x
  have stable : RegsPreserved temp s t:=by
    intro r out
    have good : r∉PacketDigit.regs ∧ r∉PacketReadSign.regs ∧ r∉PacketTailSign.regs :=by
      cases r <;> first | exact False.elim (out (by decide)) | decide
    exact (regT r good.2.2).trans ((regB r good.2.1).trans (regU r good.1))
  have outside (x : Word) (out : away x output.toNat (24*g)) : t.getMem x=u.getMem x:=
    (finalMem x).trans ((PacketStore.other b output j lo hi rem x (PacketIterationMemory.outside_slot output x j g within arg.outputArea.ok out)).trans (memB x))
  have outLow:=arg.outputBelowStack
  have above (x : Word) (out : frame.toNat≤x.toNat) : t.getMem x=u.getMem x:=outside x (Or.inr (by omega))
  have arrayT:=(PacketIterationMemory.reads_congr_above u t frame next.length width' arg.stackArea.ok arg.stackAlign above).trans arryU
  refine ⟨_,_,t,(division.trans low).trans last,by omega,by omega,?_,stable,?_⟩
  · refine ⟨⟨pcT,idxT,(regT .x15 (by decide)).trans ((regB .x15 (by decide)).trans countU),arrayT,
      (stable .x7 (by decide)).trans inv.base,(stable .x10 (by decide)).trans inv.raw,(stable .x11 (by decide)).trans inv.cohort,
      (stable .x12 (by decide)).trans inv.buffer,(stable .x13 (by decide)).trans inv.table,(stable .x14 (by decide)).trans inv.refcount,
      (stable .x6 (by decide)).trans inv.stop,(stable .x16 (by decide)).trans inv.tag,(stable .x5 (by decide)).trans inv.ptr,
      (stable .x2 (by decide)).trans inv.stack,(stable .x30 (by decide)).trans inv.multiplier,(stable .x8 (by decide)).trans inv.negative,
      (stable .x28 (by decide)).trans inv.width,(stable .x29 (by decide)).trans inv.byteTest,(stable .x31 (by decide)).trans inv.stride⟩,?_,?_,?_⟩
    · intro i bound k
      by_cases last:i=j
      · subst i
        exact (finalMem _).trans ((PacketStore.get b output j lo hi rem k).trans (by fin_cases k <;> rfl))
      · have early : i<j:=by omega
        have old:=PacketIterationMemory.old_slot output frame g i (by omega) arg.outputArea.ok outLow k
        exact (finalMem _).trans ((PacketStore.other b output j lo hi rem _
          (PacketStore.noalias output g i j (by omega) within last arg.outputArea.ok k)).trans
          ((memB _).trans ((ukeep _ (Or.inl (by omega))).trans (inv.written i early k))))
    · exact PacketEffects.tape_congr _ t input g ans (PacketStore.before b output input g j ans lo hi rem within tapeB arg.outputArea.ok arg.sourceArea.ok arg.sourceBeforeOutput) finalMem
    · exact PacketIterationMemory.table_congr s t (signTables g) frame g inv.tableData arg.tableArea.ok arg.staticAboveStack.1 arg.stackAlign
        (fun x h=>(above x (by omega)).trans (ukeep x (Or.inr (by omega))))
  · intro x ext;exact (outside x ext.1).trans (ukeep x ext.2)
#print axioms one
end ShrincsGolfCandidate.Caps2833.PacketIterationSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSignCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketContract PacketLoop
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

/-- The complete emitted expand_rank_group subroutine, including unusual threshold-equality input. -/
theorem physical : SignCall :=by
  intro s g input output frame ans pc arg
  let c:=PacketInitialSign.config g ans input output frame
  have size : g≤512:=by rcases arg.supported with h|h|h <;> omega
  obtain ⟨kd,b,d,start,kdB,ready,frB,frD,memD,memB⟩:=PacketInitialSign.enter s g input output frame ans pc arg
  obtain ⟨kl,cl,u,loop,klB,clB,inv,frU,memU⟩:=PacketLoop.all c (PacketIterationSign.one s g input output frame ans arg) size b ready
  obtain ⟨kv,cv,v,choose,kvB,cvB,pcV,flagV,frV,nodes,memV⟩:=PacketSelectionSign.select u s g input output frame ans arg inv
  obtain ⟨t,restore,done,stackT,statusT,r8,r9,r18,r19,r20,r21,r22,r23,r24,r25,frT,memT⟩:=
    PacketStack.pop PacketStack.sign_restore v frame pcV ((frV .x2 (by decide)).trans inv.stack) ⟨arg.stackAlign,arg.stackArea.ok⟩
  have keep (x : Word) (out : away x output.toNat (24*g)) (scratch : away x (frame.toNat+16) 1024) :
      v.getMem x=(PacketStack.saved d frame).getMem x:=
    (memV x out).trans ((memU x ⟨out,scratch⟩).trans (memB x scratch))
  have saved (n : Nat) (lo : 1040≤n) (hi : n≤1112) : v.getMem (frame+BitVec.ofNat 64 n)=(PacketStack.saved d frame).getMem (frame+BitVec.ofNat 64 n):=by
    obtain ⟨h0,h1⟩:=PacketSaved.separated frame output g n arg.stackArea.ok arg.outputBelowStack lo hi
    exact keep _ h0 h1
  have ra:v.getReg .x1=s.getReg .x1:=(frV .x1 (by decide)).trans ((frU .x1 (by decide)).trans (frB .x1 (by decide)))
  refine ⟨_,_,t,((start.trans loop).trans choose).trans restore,by omega,by omega,
    by rwa [ra] at done,statusT.trans flagV,?_,fun a ha k=>(memT _).trans (nodes a ha k),?_⟩
  · intro r hr
    cases r
    case x0 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x1 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x2 => exact stackT.trans arg.stack.symm
    case x3 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x4 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x5 => exact False.elim (hr (by decide))
    case x6 => exact False.elim (hr (by decide))
    case x7 => exact False.elim (hr (by decide))
    case x8 => exact r8.trans ((saved 1112 (by decide) (by decide)).trans ((PacketSaved.get8 d frame).trans (frD .x8 (by decide))))
    case x9 => exact r9.trans ((saved 1104 (by decide) (by decide)).trans ((PacketSaved.get9 d frame).trans (frD .x9 (by decide))))
    case x10 => exact False.elim (hr (by decide))
    case x11 => exact False.elim (hr (by decide))
    case x12 => exact False.elim (hr (by decide))
    case x13 => exact False.elim (hr (by decide))
    case x14 => exact False.elim (hr (by decide))
    case x15 => exact False.elim (hr (by decide))
    case x16 => exact False.elim (hr (by decide))
    case x17 => exact False.elim (hr (by decide))
    case x18 => exact r18.trans ((saved 1096 (by decide) (by decide)).trans ((PacketSaved.get18 d frame).trans (frD .x18 (by decide))))
    case x19 => exact r19.trans ((saved 1088 (by decide) (by decide)).trans ((PacketSaved.get19 d frame).trans (frD .x19 (by decide))))
    case x20 => exact r20.trans ((saved 1080 (by decide) (by decide)).trans ((PacketSaved.get20 d frame).trans (frD .x20 (by decide))))
    case x21 => exact r21.trans ((saved 1072 (by decide) (by decide)).trans ((PacketSaved.get21 d frame).trans (frD .x21 (by decide))))
    case x22 => exact r22.trans ((saved 1064 (by decide) (by decide)).trans ((PacketSaved.get22 d frame).trans (frD .x22 (by decide))))
    case x23 => exact r23.trans ((saved 1056 (by decide) (by decide)).trans ((PacketSaved.get23 d frame).trans (frD .x23 (by decide))))
    case x24 => exact r24.trans ((saved 1048 (by decide) (by decide)).trans ((PacketSaved.get24 d frame).trans (frD .x24 (by decide))))
    case x25 => exact r25.trans ((saved 1040 (by decide) (by decide)).trans ((PacketSaved.get25 d frame).trans (frD .x25 (by decide))))
    case x26 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x27 => exact (frT _ (by decide)).trans ((frV _ (by decide)).trans ((frU _ (by decide)).trans (frB _ (by decide))))
    case x28 => exact False.elim (hr (by decide))
    case x29 => exact False.elim (hr (by decide))
    case x30 => exact False.elim (hr (by decide))
    case x31 => exact False.elim (hr (by decide))
  · intro a h0 h1
    have h2:away a (frame.toNat+16) 1024:=by rcases h1 with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
    have h3:away a (frame.toNat+1040) 80:=by rcases h1 with h|h;exact Or.inl (by omega);exact Or.inr (by omega)
    exact (memT a).trans ((keep a h0 h2).trans ((PacketRanges.save_away d frame a arg.stackArea.ok h3).trans (memD a)))
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketSignCall
end
