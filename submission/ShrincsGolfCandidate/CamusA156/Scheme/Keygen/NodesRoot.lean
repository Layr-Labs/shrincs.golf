-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.InstallNodes
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.GroupTable
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 550000
set_option maxRecDepth 15000
section
namespace A156.KG.Nodes
open A156.KG A156.KG.Install A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def keyBody : List (BitVec 32):=[
 0x00b13023,0x02051593,0x0205d693,0x0375b5b3,0x00bc05b3,0x0165a023,0x00c5a223,0x03a686b3,
 0x0016199b,0x01991a63,0x00dc0633,0x00860593,0x01b62423,0x0280006f,0xff890593,0x0015b593,
 0x09c9b713,0x00174713,0x00e5f733,0x00dc0833,0x00880593,0x00e82423,0x0a070a63,0x00000813,
 0x00000893,0x00dc0633,0x01060713,0x00c00793,0x00f62823,0x00100613,0x00dc06b3,0x0116a623,
 0x0004a883,0x0116aa23,0x00042883,0x0116ac23,0x0206a423,0x0206a223,0x0206a023,0x0006ae23,
 0x03b50a63,0x00179613,0x0004a683,0x4100083b,0x00c87633,0x00c78633,0x00c68633,0x00c4a023,
 0x00072603,0x00042683,0x00c68633,0x00c42023,0x0005a603,0x0a061463,0x00151a1b,0x000a0513,
 0x00090593,0x00098613,0x00048693,0x00040713,0x00000097,0xe98080e7,0x001a051b,0x00198613,
 0x0019091b,0xfffb0b13,0xefdff06f,0xfff90893,0x02089893,0x01e8d713,0x00ea8733,0x00072783,
 0x01080713,0x00f82823,0x00100813,0x00800293,0x00590c63,0x00700293,0x00591e63,0x0026161b,
 0x09b00293,0x00c2f863,0x00000613,0x00000893,0xf29ff06f,0x0208d613,0x00261613,0x00013883,
 0x00c88633,0x00066883,0x00000613,0xfff00293,0x011298bb,0xfff8c893,0xf01ff06f]
def scanBodyNode : List (BitVec 32):=[
 0x330bb683,0x02051593,0x0205d713,0x0385b5b3,0x00b685b3,0x0165a023,0x00c5a223,0x03a70733,
 0x0016199b,0x01991a63,0x00e68633,0x00860593,0x01b62423,0x0280006f,0xff890593,0x0015b593,
 0x09c9b793,0x0017c793,0x00f5f7b3,0x00e688b3,0x00888593,0x00f8a423,0x0a078a63,0x00000893,
 0x00000293,0x00e68633,0x01060793,0x00c00813,0x01062823,0x00100613,0x00e686b3,0x0056a623,
 0x0004a703,0x00e6aa23,0x00042703,0x00e6ac23,0x0206a423,0x0206a223,0x0206a023,0x0006ae23,
 0x03b50a63,0x00181613,0x0004a683,0x4110073b,0x00c77633,0x00c80633,0x00c68633,0x00c4a023,
 0x0007a603,0x00042683,0x00c68633,0x00c42023,0x0005a603,0x0a061463,0x00151a1b,0x000a0513,
 0x00090593,0x00098613,0x00048693,0x00040713,0x00000097,0xe98080e7,0x001a051b,0x00198613,
 0x0019091b,0xfffb0b13,0xef9ff06f,0xfff90293,0x02029293,0x01e2d793,0x00fa87b3,0x0007a803,
 0x01088793,0x0108a823,0x00100893,0x00800313,0x00690c63,0x00700313,0x00691e63,0x0026161b,
 0x09b00313,0x00c37863,0x00000613,0x00000293,0xf29ff06f,0x0202d613,0x00261613,0x00013283,
 0x00c28633,0x00066283,0x00000613,0xfff00313,0x005312bb,0xfff2c293,0xf01ff06f]
def buffer : Site→ List (BitVec 32) | .key=>keyBody | .scan=>scanBodyNode
theorem buffer_size (z : Site) : (buffer z).length=95:=by cases z <;> rfl
theorem locate (z : Site) :
  CodeAt z.image (setupPC z 7024) (buffer z):=by
 have q : buffer z=z.chunk (coord z 7024) 95:=by cases z <;> rfl
 have e : setupPC z 7024=z.addr (coord z 7024):=by cases z <;> rfl
 rw [q,e]
 exact z.loc _ _ (by cases z <;> decide) (by cases z <;> decide) (by cases z <;> decide)
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
def atBody (z : Site) (p : Nat):=(buffer z).drop ((p-7024)/4)
def InBody (p : Nat):=7024 ≤ p∧p < 7404∧p%4=0
theorem codeAt (z : Site) (p : Nat) (hp : InBody p) :
  CodeAt z.image (setupPC z p) (atBody z p):=by
 have t:=locate z
 have len:=buffer_size z
 have n : (atBody z p).length ≤ 95:=by unfold atBody;rw [List.length_drop];omega
 unfold InBody at hp
 have f : 4096 ≤ (setupPC z p).toNat∧(setupPC z p).toNat%4=0 ∧
   (setupPC z p).toNat + 4*(atBody z p).length < 2^64 ∧
   ((setupPC z p).toNat-4096)/4=((setupPC z 7024).toNat-4096)/4 + (p-7024)/4:=by
  cases z <;> simp only [setupPC,BitVec.toNat_ofNat] <;> omega
 refine ⟨f.1,f.2.1,f.2.2.1,?_⟩
 rw [f.2.2.2,← List.drop_drop]
 obtain ⟨l,e⟩:=t.2.2.2
 rw [← e,List.drop_append]
 exact List.prefix_append _ _
def direct (z : Site) (p : Nat) :=
 (atBody z p).head?.bind fun w =>
  (decodeInstruction w).bind fun i=>(classify i).map fun m=>(m,instructionCycles i)
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
variable {p n c : Nat} {r : Result} {op : Micro}
theorem one_step (ok : InBody p) (e : direct z p=some (op,c))
  (pc : s.pc=setupPC z p) (r : op.exec s=some t) : Steps z.image s 1 c t:=by
 have site:=codeAt z p ok
 unfold direct at e
 cases shape : atBody z p with
 | nil=>rw [shape] at e; contradiction
 | cons w l =>
  rw [shape] at site e
  have read:=site.fetch s pc
  simp only [List.head?_cons,Option.bind_some] at e
  cases h : decodeInstruction w with
  | none=>rw [h] at e; contradiction
  | some ins =>
   rw [h] at read e
   cases hc : classify ins with
   | none=>simp [hc] at e
   | some m =>
    simp only [Option.bind_some,hc,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩:=e
    exact (Steps.step read ((classify_sound hc s).trans r) (.refl _)).of_eq rfl (Nat.add_zero _)
def calculation (z : Site) (p n : Nat):=symRun {} (atBody z p) (setupPC z p) n
theorem run (hp : InBody p) (raw : calculation z p n=some r)
  (pc : s.pc=setupPC z p) (ok : r.obligs s) :
  Steps z.image s r.steps r.cycles (r.toState s):=symRun_sound raw (codeAt z p hp) s pc ok
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
def temp : List Reg:=[.x5,.x6,.x11,.x12,.x13,.x14,.x15,.x16,.x17]
structure Move (z : Site) (s t : MachineState) (writes : Journal) (n c : Nat) : Prop where
 steps : Steps z.image s n c t
 regs : RegsPreserved temp s t
 effects : Effects z s t writes
structure HeldAt (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Level z s b d where
 id : s.getReg .x10=word (heap d i)
 twice : s.getReg .x19=word (2*i)
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
variable {n q c g p : Nat} {x y : Journal} {r : Result} {rd rs : Reg}
theorem Move.trans (a : Move z s t x n c) (e : Move z t u y q g) :
  Move z s u (y++x) (n+q) (c+g) :=
 ⟨a.steps.trans e.steps,fun r hr=>(e.regs r hr).trans (a.regs r hr),
  a.effects.trans e.effects⟩
theorem Move.level (a : Move z s t x n c) (room : Room z b) (l : Level z s b d) :
   Level z t b d :=
 ⟨⟨(a.regs .x2 (by decide)).trans l.sp,
   (a.regs .x8 (by decide)).trans l.off,
   (a.regs .x9 (by decide)).trans l.base,
   (a.regs .x21 (by decide)).trans l.cap,
   (a.regs .x23 (by decide)).trans l.v23,
   (a.regs .x24 (by decide)).trans l.v24,
   (a.regs .x25 (by decide)).trans l.test,
   (a.regs .x26 (by decide)).trans l.stride,
   (a.regs .x27 (by decide)).trans l.one,
   (a.effects.bitptr room).trans l.bits⟩,(a.regs .x18 (by decide)).trans l.depth,
   (a.regs .x22 (by decide)).trans l.remain⟩
theorem Move.keep (a : Move z s t x n c) (room : Room z b) (l : HeldAt z s b d i) :
   HeldAt z t b d i :=
 ⟨a.level room l.toLevel,(a.regs .x10 (by decide)).trans l.id,
   (a.regs .x19 (by decide)).trans l.twice⟩
theorem Move.env (a : Move z s t x n c) (k : Environment z s) : Environment z t :=
 (a.effects.stay (stack z).toNat).env le_rfl k
theorem pure_move (loc : InBody p) (e : calculation z p n=some r) (pc : s.pc=setupPC z p)
  (ok : r.obligs s) (k : r.steps=n) (price : r.cycles=c)
  (pres : regFilePreserved temp r.st.regs=true) (mem : r.st.mem=[]) :
  Move z s (r.toState s) [] n c :=
 ⟨(run loc e pc ok).of_eq k price,SymState.regsPreserved pres s _,
  Effects.plain z (fun x=>by rw [Result.toState_getMem,mem];rfl)⟩
def push (z : Site) (s : MachineState) (p : Nat) (a : Port) (v : U32) :=
 put z s a v (setupPC z (p+4))
theorem store {addr val : Reg} {δ : Word} (a : Port) (v : U32) (loc : InBody p)
    (code : direct z p=some (.store .w addr val δ,1)) (pc : s.pc=setupPC z p)
    (atAddr : s.getReg addr + δ = a.atSite z) (out : (s.getReg val).truncate 32=v) :
    Move z s (push z s p a v) [(a,v)] 1 1:=by
  refine ⟨one_step loc code pc ?_,fun j _=>by cases j <;> rfl,put_effect _ _ _ _ _⟩
  have add : setupPC z p + 4=setupPC z (p+4):=by
    unfold setupPC
    change BitVec.ofNat 64 _ + BitVec.ofNat 64 4=_
    rw [← BitVec.ofNat_add,Nat.add_right_comm]
  rw [Micro.exec,atAddr,show StoreKind.w.width=4 by rfl,Port.safe,if_pos rfl,pc,add]
  unfold StoreKind.write
  rw [out];rfl
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
def pull (z : Site) (s : MachineState) (p : Nat) (r : Reg) (v : Word) :=
 (s.setReg r v).setPC (setupPC z (p+4))
def read32 (a : U32) : Word:=a.signExtend 64
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
variable {p : Nat} {rd rs : Reg} {δ v addr : Word} {l : LoadKind}
theorem ptr_add (z : Site) (p : Nat) : setupPC z p + 4=setupPC z (p+4):=by
 unfold setupPC
 change BitVec.ofNat 64 _ + BitVec.ofNat 64 4=_
 rw [← BitVec.ofNat_add,Nat.add_right_comm]
theorem load (loc : InBody p) (code : direct z p=some (.load l rd rs δ,1))
   (valid : rd ∈ temp) (pc : s.pc=setupPC z p)
   (atAddr : s.getReg rs + δ = addr) (ok : accessValid addr l.width=true)
   (out : l.read s addr=v) :
   Move z s (pull z s p rd v) [] 1 1:=by
 refine ⟨one_step loc code pc ?_,?_,Effects.plain _ ?_⟩
 · rw [Micro.exec,atAddr,ok,if_pos rfl,out,pc,ptr_add];rfl
 · intro j hj
   rw [pull,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]
   intro eq;subst j;contradiction
 · intro x;rw [pull,MachineState.getMem_setPC,MachineState.getMem_setReg]
theorem load_port (a : Port) (loc : InBody p)
  (code : direct z p=some (.load .w rd rs δ,1))
  (valid : rd ∈ temp) (pc : s.pc=setupPC z p)
  (atAddr : s.getReg rs + δ = a.atSite z) :
  Move z s (pull z s p rd (read32 (a.read (tape z s)))) [] 1 1:=by
 apply load loc code valid pc atAddr (a.safe z)
 rw [Port.mem];rfl
theorem read32_low (x : U32) : (read32 x).truncate 32=x:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 simp only [read32,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,
  hi,show i<64 by omega,decide_true,Bool.true_and,if_true]
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
structure Valid (d i : Nat) : Prop where
 depth : d ≤ 8
 index : i < 2^d
def pointer (z : Site) (d i : Nat):=cursorBase z + word (44*heap d i)
def slotId (d i : Nat) (j : Fin 11) : Port :=
 .grid ⟨heap d i % 512,Nat.mod_lt _ (by decide)⟩ j
def fieldAddr (z : Site) (d i k : Nat):=pointer z d i + word k
def sel (z : Site) (a b : Reg):=match z with | .key=>a | .scan=>b
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem Valid.bound (a : Valid d i) : heap d i < 512∧i < 256:=by
 have v:=a.depth
 have cap : 2^d ≤ 256:=by interval_cases d <;> decide
 have low:=a.index
 unfold heap;omega
theorem Valid.addr (a : Valid d i) (z : Site) (j : Fin 11) :
  fieldAddr z d i (4*j.val)=(slotId d i j).atSite z:=by
 unfold fieldAddr pointer slotId
 simp only [Port.atSite,cellAt,Nat.mod_eq_of_lt a.bound.1]
 unfold word
 rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_toNat]; simp
theorem Valid.twice (a : Valid d i) :
  (BinOp.w .sll).eval (word i) 1=word (2*i):=(wordDouble i a.bound.2).1
theorem Valid.scaled (a : Valid d i) :
   rv64_mulhu (word (heap d i) <<< (32:Nat)) 188978561024#64=word (44*heap d i):=by
 have h:=a.bound
 apply BitVec.eq_of_toNat_eq
 rw [mulhu_toNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
 simp only [word,BitVec.toNat_ofNat]
 rw [Nat.mod_eq_of_lt (show heap d i < 2^64 by omega),
   Nat.mod_eq_of_lt (show heap d i * 2^32 < 2^64 by omega),
   Nat.mod_eq_of_lt (show 44*heap d i < 2^64 by omega)]
 omega
theorem Valid.literal (a : Valid d i) :
  ((word (heap d i) <<< (32:Nat)) >>> (32:Nat))=word (heap d i):=by
 have h:=a.bound
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
 simp only [word,BitVec.toNat_ofNat]
 omega
theorem Valid.mul (_a : Valid d i) :
  word (heap d i) * 44#64=word (44*heap d i):=by
 rw [BitVec.mul_comm]
 change word 44 * _=_
 unfold word
 rw [BitVec.ofNat_mul]
theorem truncate (n : Nat) : (word n).truncate 32=small n:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
 simp only [word,small,BitVec.toNat_ofNat]
 omega
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
shrincs_block key7028:=calculation .key 7028 4
shrincs_block scn7028:=calculation .scan 7028 4
def res7028 : Site→ Result | .key=>key7028.res | .scan=>scn7028.res
def st7028 (z : Site) (s : MachineState):=(res7028 z).toState s
theorem run7028 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7028) :
    Move z s (st7028 z s) [] 4 7:=by
  have raw : calculation z 7028 4=some (res7028 z):=by cases z;exact key7028;exact scn7028
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7052:=calculation .key 7052 3
shrincs_block scn7052:=calculation .scan 7052 3
def res7052 : Site→ Result | .key=>key7052.res | .scan=>scn7052.res
def st7052 (z : Site) (s : MachineState):=(res7052 z).toState s
theorem run7052 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7052) :
    Steps z.image s 3 6 (st7052 z s) ∧ ∀ x : Word,(st7052 z s).getMem x=s.getMem x:=by
  have raw : calculation z 7052 3=some (res7052 z):=by cases z;exact key7052;exact scn7052
  exact ⟨(run (by unfold InBody;decide) raw pc (by cases z <;> trivial)).of_eq
    (by cases z <;> rfl) (by cases z <;> rfl),by intro x;cases z <;> rfl⟩
shrincs_block key7064:=calculation .key 7064 2
shrincs_block scn7064:=calculation .scan 7064 2
def res7064 : Site→ Result | .key=>key7064.res | .scan=>scn7064.res
def st7064 (z : Site) (s : MachineState):=(res7064 z).toState s
theorem run7064 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7064) :
    Move z s (st7064 z s) [] 2 2:=by
  have raw : calculation z 7064 2=some (res7064 z):=by cases z;exact key7064;exact scn7064
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7076:=calculation .key 7076 1
shrincs_block scn7076:=calculation .scan 7076 1
def res7076 : Site→ Result | .key=>key7076.res | .scan=>scn7076.res
def st7076 (z : Site) (s : MachineState):=(res7076 z).toState s
theorem run7076 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7076) :
    Move z s (st7076 z s) [] 1 1:=by
  have raw : calculation z 7076 1=some (res7076 z):=by cases z;exact key7076;exact scn7076
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7080:=calculation .key 7080 7
shrincs_block scn7080:=calculation .scan 7080 7
def res7080 : Site→ Result | .key=>key7080.res | .scan=>scn7080.res
def st7080 (z : Site) (s : MachineState):=(res7080 z).toState s
theorem run7080 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7080) :
    Move z s (st7080 z s) [] 7 7:=by
  have raw : calculation z 7080 7=some (res7080 z):=by cases z;exact key7080;exact scn7080
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7112:=calculation .key 7112 1
shrincs_block scn7112:=calculation .scan 7112 1
def res7112 : Site→ Result | .key=>key7112.res | .scan=>scn7112.res
def st7112 (z : Site) (s : MachineState):=(res7112 z).toState s
theorem run7112 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7112) :
    Move z s (st7112 z s) [] 1 1:=by
  have raw : calculation z 7112 1=some (res7112 z):=by cases z;exact key7112;exact scn7112
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7116:=calculation .key 7116 5
shrincs_block scn7116:=calculation .scan 7116 5
def res7116 : Site→ Result | .key=>key7116.res | .scan=>scn7116.res
def st7116 (z : Site) (s : MachineState):=(res7116 z).toState s
theorem run7116 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7116) :
    Move z s (st7116 z s) [] 5 5:=by
  have raw : calculation z 7116 5=some (res7116 z):=by cases z;exact key7116;exact scn7116
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s : MachineState} {d i : Nat} {v : U32}
theorem sw7044 (a : Valid d i) (pc : s.pc=setupPC z 7044)
  (ptr : s.getReg .x11=pointer z d i) (value : (s.getReg .x22).truncate 32=v) :
  Move z s (push z s 7044 (slotId d i 0) v) [((slotId d i 0),v)] 1 1:=by
 refine store _ _ (addr:=.x11) (val:=.x22) (δ:=word 0)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 0
theorem sw7048 (a : Valid d i) (pc : s.pc=setupPC z 7048)
  (ptr : s.getReg .x11=pointer z d i) (value : (s.getReg .x12).truncate 32=v) :
  Move z s (push z s 7048 (slotId d i 1) v) [((slotId d i 1),v)] 1 1:=by
 refine store _ _ (addr:=.x11) (val:=.x12) (δ:=word 4)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 1
theorem sw7072 (a : Valid d i) (pc : s.pc=setupPC z 7072)
  (ptr : s.getReg .x12=pointer z d i) (value : (s.getReg .x27).truncate 32=v) :
  Move z s (push z s 7072 (slotId d i 2) v) [((slotId d i 2),v)] 1 1:=by
 refine store _ _ (addr:=.x12) (val:=.x27) (δ:=word 8)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 2
theorem sw7108 (a : Valid d i) (pc : s.pc=setupPC z 7108)
  (ptr : s.getReg (sel z .x16 .x17)=pointer z d i) (value : (s.getReg (sel z .x14 .x15)).truncate 32=v) :
  Move z s (push z s 7108 (slotId d i 2) v) [((slotId d i 2),v)] 1 1:=by
 refine store _ _ (addr:=(sel z .x16 .x17)) (val:=(sel z .x14 .x15)) (δ:=word 8)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 2
theorem sw7136 (a : Valid d i) (pc : s.pc=setupPC z 7136)
  (ptr : s.getReg .x12=pointer z d i) (value : (s.getReg (sel z .x15 .x16)).truncate 32=v) :
  Move z s (push z s 7136 (slotId d i 4) v) [((slotId d i 4),v)] 1 1:=by
 refine store _ _ (addr:=.x12) (val:=(sel z .x15 .x16)) (δ:=word 16)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 4
theorem sw7316 (a : Valid d i) (pc : s.pc=setupPC z 7316)
  (ptr : s.getReg (sel z .x16 .x17)=pointer z d i) (value : (s.getReg (sel z .x15 .x16)).truncate 32=v) :
  Move z s (push z s 7316 (slotId d i 4) v) [((slotId d i 4),v)] 1 1:=by
 refine store _ _ (addr:=(sel z .x16 .x17)) (val:=(sel z .x15 .x16)) (δ:=word 16)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 4
theorem sw7148 (a : Valid d i) (pc : s.pc=setupPC z 7148)
  (ptr : s.getReg .x13=pointer z d i) (value : (s.getReg (sel z .x17 .x5)).truncate 32=v) :
  Move z s (push z s 7148 (slotId d i 3) v) [((slotId d i 3),v)] 1 1:=by
 refine store _ _ (addr:=.x13) (val:=(sel z .x17 .x5)) (δ:=word 12)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 3
theorem sw7156 (a : Valid d i) (pc : s.pc=setupPC z 7156)
  (ptr : s.getReg .x13=pointer z d i) (value : (s.getReg (sel z .x17 .x14)).truncate 32=v) :
  Move z s (push z s 7156 (slotId d i 5) v) [((slotId d i 5),v)] 1 1:=by
 refine store _ _ (addr:=.x13) (val:=(sel z .x17 .x14)) (δ:=word 20)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 5
theorem sw7164 (a : Valid d i) (pc : s.pc=setupPC z 7164)
  (ptr : s.getReg .x13=pointer z d i) (value : (s.getReg (sel z .x17 .x14)).truncate 32=v) :
  Move z s (push z s 7164 (slotId d i 6) v) [((slotId d i 6),v)] 1 1:=by
 refine store _ _ (addr:=.x13) (val:=(sel z .x17 .x14)) (δ:=word 24)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 6
theorem sw7168 (a : Valid d i) (pc : s.pc=setupPC z 7168)
  (ptr : s.getReg .x13=pointer z d i) (value : (s.getReg .x0).truncate 32=v) :
  Move z s (push z s 7168 (slotId d i 10) v) [((slotId d i 10),v)] 1 1:=by
 refine store _ _ (addr:=.x13) (val:=.x0) (δ:=word 40)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 10
theorem sw7172 (a : Valid d i) (pc : s.pc=setupPC z 7172)
  (ptr : s.getReg .x13=pointer z d i) (value : (s.getReg .x0).truncate 32=v) :
  Move z s (push z s 7172 (slotId d i 9) v) [((slotId d i 9),v)] 1 1:=by
 refine store _ _ (addr:=.x13) (val:=.x0) (δ:=word 36)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 9
theorem sw7176 (a : Valid d i) (pc : s.pc=setupPC z 7176)
  (ptr : s.getReg .x13=pointer z d i) (value : (s.getReg .x0).truncate 32=v) :
  Move z s (push z s 7176 (slotId d i 8) v) [((slotId d i 8),v)] 1 1:=by
 refine store _ _ (addr:=.x13) (val:=.x0) (δ:=word 32)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 8
theorem sw7180 (a : Valid d i) (pc : s.pc=setupPC z 7180)
  (ptr : s.getReg .x13=pointer z d i) (value : (s.getReg .x0).truncate 32=v) :
  Move z s (push z s 7180 (slotId d i 7) v) [((slotId d i 7),v)] 1 1:=by
 refine store _ _ (addr:=.x13) (val:=.x0) (δ:=word 28)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; exact a.addr z 7
theorem sw7212 (pc : s.pc=setupPC z 7212)
  (ptr : s.getReg .x9=rowBank z) (value : (s.getReg .x12).truncate 32=v) :
  Move z s (push z s 7212 .base v) [(.base,v)] 1 1:=by
 refine store _ _ (addr:=.x9) (val:=.x12) (δ:=word 0)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; cases z <;> rfl
theorem sw7228 (pc : s.pc=setupPC z 7228)
  (ptr : s.getReg .x8=srcBuf z) (value : (s.getReg .x12).truncate 32=v) :
  Move z s (push z s 7228 .off v) [(.off,v)] 1 1:=by
 refine store _ _ (addr:=.x8) (val:=.x12) (δ:=word 0)
  (by unfold InBody;decide) (by cases z <;> rfl) pc ?_ value
 rw [ptr]; cases z <;> rfl
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
def baseR (z : Site):=sel z .x24 .x13
def offsetR (z : Site):=sel z .x13 .x14
def magicR (z : Site):=sel z .x23 .x24
def nodeR (z : Site):=sel z .x16 .x17
def flgR (z : Site):=sel z .x14 .x15
def capR (z : Site):=sel z .x15 .x16
def maskR (z : Site):=sel z .x17 .x5
structure Access (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Level z s b d where
 pc : s.pc=setupPC z 7028
 id : s.getReg .x10=word (heap d i)
 index : s.getReg .x12=word i
 addr : s.getReg (baseR z)=cursorBase z
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem zero_move (z : Site) (s : MachineState) : Move z s s [] 0 0 :=
 ⟨.refl _,.refl _ _,Effects.plain _ (fun _=>rfl)⟩
theorem enter (h : Head z s b d i) (g : Global z s) (r : Room z b) :
  ∃ t m,Move z s t [] m m∧m ≤ 1∧Access z t b d i:=by
 cases z with
 | key =>
  exact ⟨_,_,zero_move _ _,by decide,⟨h.toLevel,h.pc,h.id,h.index,h.v24⟩⟩
 | scan =>
  have j:=load (z:=.scan) (p:=7024) (l:=.d) (rd:=.x13) (rs:=.x23) (δ:=816#64)
   (addr:=Group.global) (v:=cursorBase .scan) (by unfold InBody;decide) rfl (by decide)
   (show s.pc=setupPC .scan 7024 from h.pc) (by rw [h.v23];rfl) (by decide) (g rfl)
  exact ⟨_,_,j,by decide,⟨j.level r h.toLevel,rfl,h.id,h.index,rfl⟩⟩
def header (d i : Nat) : Journal :=
 [(slotId d i 1,small i),(slotId d i 0,small (8-d))]
structure BeforeMul (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Level z s b d where
 pc : s.pc=setupPC z 7052
 id : s.getReg .x10=word (heap d i)
 index : s.getReg .x12=word i
 addr : s.getReg (baseR z)=cursorBase z
 offR : s.getReg (offsetR z)=word (heap d i)
theorem first_two (h : Access z s b d i) (r : Room z b) (a : Valid d i) :
   ∃ t,Move z s t (header d i) 6 9∧BeforeMul z t b d i:=by
 let u:=st7028 z s
 have m : s.getReg (magicR z)=188978561024#64:=by
   cases z;exact h.v23;exact h.v24
 have ptr : u.getReg .x11=s.getReg (baseR z) +
     rv64_mulhu (s.getReg .x10 <<< (32:Nat)) (s.getReg (magicR z)):=by
   unfold u;cases z <;> rfl
 have off : u.getReg (offsetR z)=((s.getReg .x10 <<< (32:Nat)) >>> (32:Nat)) :=
   by unfold u;cases z <;> rfl
 rw [h.id,h.addr,m,a.scaled] at ptr
 rw [h.id,a.literal] at off
 have w:=run7028 h.pc
 have q := sw7044 a (s:=u) (v:=small (8-d)) (by unfold u;cases z <;> rfl) ptr
   (by rw [w.regs .x22 (by decide),h.remain,truncate])
 have e : (u.getReg .x12).truncate 32=small i:=by
   have ix : u.getReg .x12=word i:=by unfold u;cases z <;> exact h.index
   rw [ix,truncate]
 have y:=sw7048 a (s:=push z u 7044 (slotId d i 0) (small (8-d))) (v:=small i)
   rfl ptr e
 have total:=(w.trans q).trans y
 exact ⟨_,total,⟨total.level r h.toLevel,rfl,(total.regs .x10 (by decide)).trans h.id,
   by unfold u;cases z <;> exact h.index,by unfold u;cases z <;> exact h.addr,
   by cases z <;> exact off⟩⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
structure Indexed (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=if d=8 then setupPC z 7064 else setupPC z 7080
 index : s.getReg .x12=word i
 addr : s.getReg (baseR z)=cursorBase z
 offR : s.getReg (offsetR z)=word (44*heap d i)
theorem indexed (h : BeforeMul z s b d i) (a : Valid d i) :
   Indexed z (st7052 z s) b d i:=by
 let u:=st7052 z s
 have off : u.getReg (offsetR z)=s.getReg (offsetR z) * s.getReg .x26 :=
   by unfold u;cases z <;> rfl
 have double : u.getReg .x19=(BinOp.w .sll).eval (s.getReg .x12) 1 :=
   by unfold u;cases z <;> rfl
 have pc : u.pc=if (s.getReg .x18 != s.getReg .x25) then setupPC z 7080 else
     setupPC z 7064:=by unfold u;cases z <;> rfl
 rw [h.offR,h.stride,show (44:Word)=44#64 from rfl,a.mul] at off
 rw [h.index,a.twice] at double
 rw [h.depth,h.test] at pc
 have hd:=a.depth
 have test : (word (d+1) != (9:Word))=decide (d ≠ 8):=by interval_cases d <;> decide
 simp only [test,decide_eq_true_eq,ne_eq,ite_not] at pc
 refine ⟨⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,double⟩,pc,?_,?_,off⟩
 · cases z <;> exact h.sp
 · cases z <;> exact h.off
 · cases z <;> exact h.base
 · cases z <;> exact h.cap
 · cases z <;> exact h.v23
 · cases z <;> exact h.v24
 · cases z <;> exact h.test
 · cases z <;> exact h.stride
 · cases z <;> exact h.one
 · cases z <;> exact h.bits
 · cases z <;> exact h.depth
 · cases z <;> exact h.remain
 · cases z <;> exact h.id
 · cases z <;> exact h.index
 · cases z <;> exact h.addr
theorem start (h : Head z s b d i) (env : Environment z s) (r : Room z b) (a : Valid d i) :
  ∃ t n c,Steps z.image s n c t∧c ≤ 16∧Effects z s t (header d i) ∧
   Environment z t∧Indexed z t b d i:=by
 obtain ⟨u,m,w,j,v⟩:=Nodes.enter h env.2 r
 obtain ⟨t,l,g⟩:=first_two v r a
 obtain ⟨last,mem⟩:=run7052 g.pc
 have total:=w.trans l
 have write : Effects z s (st7052 z t) (header d i) :=
  total.effects.trans (Effects.plain z mem)
 exact ⟨_,_,_,total.steps.trans last,by omega,write,(write.stay (b+112)).env r.high env,indexed g a⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
def flag64 (d i : Nat) : Word:=if Install.leafAt d i then 1 else 0
def flag (d i : Nat) : U32:=if Install.leafAt d i then 1 else 0
def branch64 (d i : Nat) : Word:=if Install.leafAt d i then 0 else 1
def flagTest (x y : Word) : Word :=
 (BinOp.sltu.eval (x + 0xfffffffffffffff8#64) 1) &&&
   ((BinOp.sltu.eval y 156) ^^^ 1)
theorem Valid.flagTest (a : Valid d i) (nd : d≠8) :
  Nodes.flagTest (word (d+1)) (word (2*i))=flag64 d i:=by
 have hd:=a.depth
 have first : BinOp.sltu.eval (word (d+1) + 0xfffffffffffffff8#64) 1 =
   if d=7 then 1 else 0:=by interval_cases d <;> decide
 have n : (word (2*i)).toNat=2*i:=by
  have:=a.bound.2
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 unfold Nodes.flagTest
 rw [first,BinOp.eval,BitVec.ult_eq_decide,n,show (156:Word).toNat=156 by rfl]
 simp only [decide_eq_true_eq]
 have e : 2*i<156 ↔ ¬156≤2*i:=by omega
 simp only [flag64,Install.leafAt,nd,decide_eq_true_eq,e,false_or]
 by_cases d7 : d=7 <;> by_cases c : 156≤2*i <;> simp [d7,c]
theorem truncFlag (d i : Nat) : (flag64 d i).truncate 32=flag d i:=by
 unfold flag64 flag;split <;> rfl
def marked (d i : Nat) : Journal:=[(slotId d i 2,flag d i)]
structure Routed (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=if Install.leafAt d i then setupPC z 7116 else setupPC z 7292
 addr : s.getReg (baseR z)=cursorBase z
 offR : s.getReg (offsetR z)=word (44*heap d i)
 mark : s.getReg .x11=fieldAddr z d i 8
 index : Install.leafAt d i ≠ true→ s.getReg .x12=word i
 ptr : Install.leafAt d i ≠ true→ s.getReg (nodeR z)=pointer z d i
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem bottom (h : Indexed z s b d i) (r : Room z b) (a : Valid d i) (last : d=8) :
   ∃ t,Move z s t (marked d i) 4 4∧Routed z t b d i:=by
 have leaf : Install.leafAt d i=true:=by simp [Install.leafAt,last]
 have pc:=h.pc
 rw [if_pos last] at pc
 have w:=run7064 pc
 let u:=st7064 z s
 have ptr : u.getReg .x12=s.getReg (baseR z) + s.getReg (offsetR z) :=
   by unfold u;cases z <;> rfl
 have mark : u.getReg .x11=u.getReg .x12 + word 8:=by unfold u;cases z <;> rfl
 rw [h.addr,h.offR] at ptr
 rw [ptr] at mark
 have e := sw7072 a (s:=u) (v:=flag d i) (by unfold u;cases z <;> rfl) ptr
   (by rw [w.regs .x27 (by decide),h.one,flag,if_pos leaf];rfl)
 let v:=push z u 7072 (slotId d i 2) (flag d i)
 have y:=run7076 (s:=v) (z:=z) rfl
 have total:=(w.trans e).trans y
 have entry : (st7076 z v).pc=setupPC z 7116:=by cases z <;> rfl
 exact ⟨_,total,⟨total.keep r h.toHeldAt,by rw [if_pos leaf];exact entry,
   by cases z <;> exact h.addr,by cases z <;> exact h.offR,by cases z <;> exact mark,
   fun k=>(k leaf).elim,fun k=>(k leaf).elim⟩⟩
structure MarkedAt (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z 7112
 addr : s.getReg (baseR z)=cursorBase z
 offR : s.getReg (offsetR z)=word (44*heap d i)
 mark : s.getReg .x11=fieldAddr z d i 8
 index : s.getReg .x12=word i
 ptr : s.getReg (nodeR z)=pointer z d i
 value : s.getReg (flgR z)=flag64 d i
theorem prep (h : Indexed z s b d i) (r : Room z b) (a : Valid d i) (nd : d≠8) :
   ∃ t,Move z s t (marked d i) 8 8∧MarkedAt z t b d i:=by
 have pc:=h.pc
 rw [if_neg nd] at pc
 have w:=run7080 pc
 let u:=st7080 z s
 have ptr : u.getReg (nodeR z)=s.getReg (baseR z) + s.getReg (offsetR z) :=
   by unfold u;cases z <;> rfl
 have mark : u.getReg .x11=u.getReg (nodeR z) + word 8 :=
   by unfold u;cases z <;> rfl
 have flagVal : u.getReg (flgR z)=flagTest (s.getReg .x18) (s.getReg .x19) :=
   by unfold u;cases z <;> rfl
 rw [h.addr,h.offR] at ptr
 rw [ptr] at mark
 rw [h.depth,h.twice,a.flagTest nd] at flagVal
 have e := sw7108 a (s:=u) (v:=flag d i) (by unfold u;cases z <;> rfl) ptr
   ((congrArg (fun x : Word=>x.truncate 32) flagVal).trans (truncFlag _ _))
 have total:=w.trans e
 exact ⟨_,total,⟨total.keep r h.toHeldAt,rfl,by cases z <;> exact h.addr,
   by cases z <;> exact h.offR,by cases z <;> exact mark,
   by cases z <;> exact h.index,by cases z <;> exact ptr,by cases z <;> exact flagVal⟩⟩
theorem split_at (h : MarkedAt z s b d i) (r : Room z b) :
   Routed z (st7112 z s) b d i:=by
 have w:=run7112 h.pc
 have entry : (st7112 z s).pc=if (s.getReg (flgR z) == 0) then setupPC z 7292 else
     setupPC z 7116:=by cases z <;> rfl
 rw [h.value,flag64] at entry
 have all : (st7112 z s).pc=if Install.leafAt d i then setupPC z 7116 else setupPC z 7292:=by
   by_cases l : Install.leafAt d i=true
   · rw [if_pos l] at entry ⊢;exact entry
   · rw [if_neg l] at entry ⊢;exact entry
 exact ⟨w.keep r h.toHeldAt,all,by cases z <;> exact h.addr,
   by cases z <;> exact h.offR,by cases z <;> exact h.mark,
   by intro _;cases z <;> exact h.index,by intro _;cases z <;> exact h.ptr⟩
theorem interior (h : Indexed z s b d i) (r : Room z b) (a : Valid d i) (nd : d≠8) :
  ∃ t,Move z s t (marked d i) 9 9∧Routed z t b d i:=by
 obtain ⟨t,w,y⟩:=prep h r a nd
 exact ⟨_,w.trans (run7112 y.pc),split_at y r⟩
theorem route (h : Indexed z s b d i) (r : Room z b) (a : Valid d i) :
   ∃ t n,Move z s t (marked d i) n n∧n ≤ 9∧Routed z t b d i:=by
 by_cases last : d=8
 · obtain ⟨_,w,g⟩:=bottom h r a last
   exact ⟨_,_,w,by decide,g⟩
 obtain ⟨_,w,g⟩:=interior h r a last
 exact ⟨_,_,w,by decide,g⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
shrincs_block key7140:=calculation .key 7140 2
shrincs_block scn7140:=calculation .scan 7140 2
def res7140 : Site→ Result | .key=>key7140.res | .scan=>scn7140.res
def st7140 (z : Site) (s : MachineState):=(res7140 z).toState s
theorem run7140 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7140) :
    Move z s (st7140 z s) [] 2 2:=by
  have raw : calculation z 7140 2=some (res7140 z):=by cases z;exact key7140;exact scn7140
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7144:=calculation .key 7144 1
shrincs_block scn7144:=calculation .scan 7144 1
def res7144 : Site→ Result | .key=>key7144.res | .scan=>scn7144.res
def st7144 (z : Site) (s : MachineState):=(res7144 z).toState s
theorem run7144 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7144) :
    Move z s (st7144 z s) [] 1 1:=by
  have raw : calculation z 7144 1=some (res7144 z):=by cases z;exact key7144;exact scn7144
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7184:=calculation .key 7184 1
shrincs_block scn7184:=calculation .scan 7184 1
def res7184 : Site→ Result | .key=>key7184.res | .scan=>scn7184.res
def st7184 (z : Site) (s : MachineState):=(res7184 z).toState s
theorem run7184 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7184) :
    Move z s (st7184 z s) [] 1 1:=by
  have raw : calculation z 7184 1=some (res7184 z):=by cases z;exact key7184;exact scn7184
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7188:=calculation .key 7188 1
shrincs_block scn7188:=calculation .scan 7188 1
def res7188 : Site→ Result | .key=>key7188.res | .scan=>scn7188.res
def st7188 (z : Site) (s : MachineState):=(res7188 z).toState s
theorem run7188 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7188) :
    Move z s (st7188 z s) [] 1 1:=by
  have raw : calculation z 7188 1=some (res7188 z):=by cases z;exact key7188;exact scn7188
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7196:=calculation .key 7196 4
shrincs_block scn7196:=calculation .scan 7196 4
def res7196 : Site→ Result | .key=>key7196.res | .scan=>scn7196.res
def st7196 (z : Site) (s : MachineState):=(res7196 z).toState s
theorem run7196 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7196) :
    Move z s (st7196 z s) [] 4 4:=by
  have raw : calculation z 7196 4=some (res7196 z):=by cases z;exact key7196;exact scn7196
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7224:=calculation .key 7224 1
shrincs_block scn7224:=calculation .scan 7224 1
def res7224 : Site→ Result | .key=>key7224.res | .scan=>scn7224.res
def st7224 (z : Site) (s : MachineState):=(res7224 z).toState s
theorem run7224 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7224) :
    Move z s (st7224 z s) [] 1 1:=by
  have raw : calculation z 7224 1=some (res7224 z):=by cases z;exact key7224;exact scn7224
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7236:=calculation .key 7236 1
shrincs_block scn7236:=calculation .scan 7236 1
def res7236 : Site→ Result | .key=>key7236.res | .scan=>scn7236.res
def st7236 (z : Site) (s : MachineState):=(res7236 z).toState s
theorem run7236 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7236) :
    Move z s (st7236 z s) [] 1 1:=by
  have raw : calculation z 7236 1=some (res7236 z):=by cases z;exact key7236;exact scn7236
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
def capLog (d i : Nat) : Journal:=[(slotId d i 4,small (limitAt d i))]
structure Chosen (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z 7148
 mark : s.getReg .x11=fieldAddr z d i 8
 value : s.getReg .x12=flag64 d i
 ptr : s.getReg .x13=pointer z d i
 capPtr : s.getReg (flgR z)=fieldAddr z d i 16
 capVal : s.getReg (capR z)=word (limitAt d i)
 mask : s.getReg (maskR z)=word (Install.maskAt d i)
 kind : s.getReg (nodeR z)=branch64 d i
theorem tip (h : Routed z s b d i) (a : Valid d i) (r : Room z b)
   (l : Install.leafAt d i=true) :
   ∃ t,Move z s t (capLog d i) 8 8∧Chosen z t b d i:=by
 have pc:=h.pc
 rw [if_pos l] at pc
 let u:=st7116 z s
 have j:=run7116 pc
 have ptr : u.getReg .x12=s.getReg (baseR z) + s.getReg (offsetR z):=by
   unfold u;cases z <;> rfl
 have cp : u.getReg (flgR z)=u.getReg .x12 + word 16:=by unfold u;cases z <;> rfl
 rw [h.addr,h.offR] at ptr
 rw [ptr] at cp
 have cap : limitAt d i=12:=if_pos l
 have zero : Install.maskAt d i=0:=by simp [Install.maskAt,bitCount,l]
 have w := sw7136 a (s:=u) (v:=small (limitAt d i)) (by unfold u;cases z <;> rfl) ptr
   (by rw [cap];unfold u;cases z <;> rfl)
 let v:=push z u 7136 (slotId d i 4) (small (limitAt d i))
 have y:=run7140 (s:=v) (z:=z) rfl
 have total:=(j.trans w).trans y
 exact ⟨_,total,⟨total.keep r h.toHeldAt,by cases z <;> rfl,
   by cases z <;> exact h.mark,by rw [flag64,if_pos l];cases z <;> rfl,
   by cases z <;> exact ptr,by cases z <;> exact cp,by rw [cap];cases z <;> rfl,
   by rw [zero];cases z <;> rfl,by rw [branch64,if_pos l];cases z <;> rfl⟩⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
shrincs_block key7292:=calculation .key 7292 4
shrincs_block scn7292:=calculation .scan 7292 4
def res7292 : Site→ Result | .key=>key7292.res | .scan=>scn7292.res
def st7292 (z : Site) (s : MachineState):=(res7292 z).toState s
theorem run7292 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7292) :
    Move z s (st7292 z s) [] 4 4:=by
  have raw : calculation z 7292 4=some (res7292 z):=by cases z;exact key7292;exact scn7292
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7312:=calculation .key 7312 1
shrincs_block scn7312:=calculation .scan 7312 1
def res7312 : Site→ Result | .key=>key7312.res | .scan=>scn7312.res
def st7312 (z : Site) (s : MachineState):=(res7312 z).toState s
theorem run7312 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7312) :
    Move z s (st7312 z s) [] 1 1:=by
  have raw : calculation z 7312 1=some (res7312 z):=by cases z;exact key7312;exact scn7312
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7320:=calculation .key 7320 3
shrincs_block scn7320:=calculation .scan 7320 3
def res7320 : Site→ Result | .key=>key7320.res | .scan=>scn7320.res
def st7320 (z : Site) (s : MachineState):=(res7320 z).toState s
theorem run7320 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7320) :
    Move z s (st7320 z s) [] 3 3:=by
  have raw : calculation z 7320 3=some (res7320 z):=by cases z;exact key7320;exact scn7320
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7332:=calculation .key 7332 2
shrincs_block scn7332:=calculation .scan 7332 2
def res7332 : Site→ Result | .key=>key7332.res | .scan=>scn7332.res
def st7332 (z : Site) (s : MachineState):=(res7332 z).toState s
theorem run7332 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7332) :
    Move z s (st7332 z s) [] 2 2:=by
  have raw : calculation z 7332 2=some (res7332 z):=by cases z;exact key7332;exact scn7332
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7340:=calculation .key 7340 3
shrincs_block scn7340:=calculation .scan 7340 3
def res7340 : Site→ Result | .key=>key7340.res | .scan=>scn7340.res
def st7340 (z : Site) (s : MachineState):=(res7340 z).toState s
theorem run7340 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7340) :
    Move z s (st7340 z s) [] 3 3:=by
  have raw : calculation z 7340 3=some (res7340 z):=by cases z;exact key7340;exact scn7340
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7352:=calculation .key 7352 3
shrincs_block scn7352:=calculation .scan 7352 3
def res7352 : Site→ Result | .key=>key7352.res | .scan=>scn7352.res
def st7352 (z : Site) (s : MachineState):=(res7352 z).toState s
theorem run7352 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7352) :
    Move z s (st7352 z s) [] 3 3:=by
  have raw : calculation z 7352 3=some (res7352 z):=by cases z;exact key7352;exact scn7352
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7364:=calculation .key 7364 2
shrincs_block scn7364:=calculation .scan 7364 2
def res7364 : Site→ Result | .key=>key7364.res | .scan=>scn7364.res
def st7364 (z : Site) (s : MachineState):=(res7364 z).toState s
theorem run7364 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7364) :
    Move z s (st7364 z s) [] 2 2:=by
  have raw : calculation z 7364 2=some (res7364 z):=by cases z;exact key7364;exact scn7364
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7376:=calculation .key 7376 1
shrincs_block scn7376:=calculation .scan 7376 1
def res7376 : Site→ Result | .key=>key7376.res | .scan=>scn7376.res
def st7376 (z : Site) (s : MachineState):=(res7376 z).toState s
theorem run7376 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7376) :
    Move z s (st7376 z s) [] 1 1:=by
  have raw : calculation z 7376 1=some (res7376 z):=by cases z;exact key7376;exact scn7376
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
shrincs_block key7384:=calculation .key 7384 5
shrincs_block scn7384:=calculation .scan 7384 5
def res7384 : Site→ Result | .key=>key7384.res | .scan=>scn7384.res
def st7384 (z : Site) (s : MachineState):=(res7384 z).toState s
theorem run7384 {z : Site} {s : MachineState} (pc : s.pc=setupPC z 7384) :
    Move z s (st7384 z s) [] 5 5:=by
  have raw : calculation z 7384 5=some (res7384 z):=by cases z;exact key7384;exact scn7384
  exact pure_move (by unfold InBody;decide) raw pc (by cases z <;> trivial)
    (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem lw7308 (hd : d<8) (cfg : Configured z s) (pc : s.pc=setupPC z 7308)
  (ptr : s.getReg (flgR z)=tablePtr z true + word (4*d)) :
  Move z s (pull z s 7308 (capR z) (word (param true d))) [] 1 1:=by
 refine load (l:=.w) (rs:=flgR z) (δ:=0#64) (addr:=tablePtr z true + word (4*d))
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc
  (by rw [ptr,BitVec.add_zero]) (by cases z <;> interval_cases d <;> decide) ?_
 rw [LoadKind.read,cfg.read true hd]
 interval_cases d <;> decide +kernel
theorem ld7372 (h : Held z s b) (r : Room z b) (pc : s.pc=setupPC z 7372) :
  Move z s (pull z s 7372 (maskR z) (tablePtr z false)) [] 1 1:=by
 refine load (l:=.d) (rs:=.x2) (δ:=0#64) (addr:=word b)
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc
  (by rw [h.sp,BitVec.add_zero]) (r.valid (j:=0) (by decide)) h.bits
theorem lwu7380 (hd : d<8) (cfg : Configured z s) (pc : s.pc=setupPC z 7380)
  (ptr : s.getReg .x12=tablePtr z false + word (4*d)) :
  Move z s (pull z s 7380 (maskR z) (word (param false d))) [] 1 1:=by
 refine load (l:=.wu) (rs:=.x12) (δ:=0#64) (addr:=tablePtr z false + word (4*d))
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc
  (by rw [ptr,BitVec.add_zero]) (by cases z <;> interval_cases d <;> decide) ?_
 rw [LoadKind.read,cfg.read false hd]
 interval_cases d <;> decide +kernel
def expandD (x : Word):=(x + 0xffffffffffffffff#64) <<< (32:Nat)
theorem scale_D (hd : d<8) :
  (expandD (word (d+1)) >>> (30:Nat))=word (4*d) ∧
  ((expandD (word (d+1)) >>> (32:Nat)) <<< (2:Nat))=word (4*d):=by
 interval_cases d <;> decide
def bitMask (x : Word):=(BinOp.w .sll).eval 0xffffffffffffffff#64 x ^^^ 0xffffffffffffffff#64
theorem lowMask (hd : d<8) :
  bitMask (word (param false d))=word (2^param false d-1):=by
 interval_cases d <;> decide +kernel
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
structure ReadCap (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z 7312
 addr : s.getReg (baseR z)=cursorBase z
 offR : s.getReg (offsetR z)=word (44*heap d i)
 mark : s.getReg .x11=fieldAddr z d i 8
 index : s.getReg .x12=word i
 ptr : s.getReg (nodeR z)=pointer z d i
 capVal : s.getReg (capR z)=word (limitAt d i)
 shift : s.getReg (maskR z)=expandD (word (d+1))
theorem before_bottom (a : Valid d i) (l : Install.leafAt d i ≠ true) : d<8:=by
 exact Nat.lt_of_le_of_ne a.depth (fun e=>l (by simp [Install.leafAt,e]))
theorem look (h : Routed z s b d i) (a : Valid d i) (r : Room z b)
   (l : Install.leafAt d i ≠ true) (env : Environment z s) :
   ∃ t,Move z s t [] 5 5∧ReadCap z t b d i:=by
 have hd:=before_bottom a l
 have pc:=h.pc
 rw [if_neg l] at pc
 have w:=run7292 pc
 let u:=st7292 z s
 have shift : u.getReg (maskR z)=expandD (s.getReg .x18):=by unfold u;cases z <;> rfl
 have atCap : u.getReg (flgR z)=s.getReg .x21 + (u.getReg (maskR z) >>> (30:Nat)) :=
   by unfold u;cases z <;> rfl
 rw [h.depth] at shift
 rw [h.cap,shift,(scale_D hd).1] at atCap
 have y:=lw7308 hd (w.env env).1 (by cases z <;> rfl) atCap
 have total:=w.trans y
 exact ⟨_,total,⟨total.keep r h.toHeldAt,rfl,by cases z <;> exact h.addr,
   by cases z <;> exact h.offR,by cases z <;> exact h.mark,
   by cases z <;> exact h.index l,by cases z <;> exact h.ptr l,
   by rw [limitAt,if_neg l];cases z <;> rfl,by cases z <;> exact shift⟩⟩
structure Station (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 mark : s.getReg .x11=fieldAddr z d i 8
 addr : s.getReg (baseR z)=cursorBase z
 offR : s.getReg (offsetR z)=word (44*heap d i)
 capPtr : s.getReg (flgR z)=fieldAddr z d i 16
 capVal : s.getReg (capR z)=word (limitAt d i)
 kind : s.getReg (nodeR z)=1
structure Seeking (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Station z s b d i where
 pc : s.pc=if d=7 then setupPC z 7352 else setupPC z 7332
 index : s.getReg .x12=word i
 shift : s.getReg (maskR z)=expandD (word (d+1))
theorem assign (h : ReadCap z s b d i) (a : Valid d i) (r : Room z b) :
   ∃ t,Move z s t (capLog d i) 5 5∧Seeking z t b d i:=by
 have w:=run7312 h.pc
 let u:=st7312 z s
 have ptr : u.getReg (flgR z)=s.getReg (nodeR z) + word 16:=by unfold u;cases z <;> rfl
 rw [h.ptr] at ptr
 have v : u.getReg (capR z)=word (limitAt d i):=by unfold u;cases z <;> exact h.capVal
 have e := sw7316 a (z:=z) (s:=u) (v:=small (limitAt d i)) (by unfold u;cases z <;> rfl)
   (by unfold u;cases z <;> exact h.ptr)
   (by change (u.getReg (capR z)).truncate 32=_;rw [v,truncate])
 let q:=push z u 7316 (slotId d i 4) (small (limitAt d i))
 have y:=run7320 (s:=q) (z:=z) rfl
 have total:=(w.trans e).trans y
 have pc : (st7320 z q).pc=if (s.getReg .x18 == 8) then setupPC z 7352 else
     setupPC z 7332:=by cases z <;> rfl
 have hd:=a.depth
 have test : (word (d+1) == (8:Word))=decide (d=7):=by interval_cases d <;> decide
 rw [h.depth,test] at pc
 simp only [decide_eq_true_eq] at pc
 exact ⟨_,total,⟨⟨total.keep r h.toHeldAt,by cases z <;> exact h.mark,
   by cases z <;> exact h.addr,by cases z <;> exact h.offR,by cases z <;> exact ptr,
   by cases z <;> exact v,by cases z <;> rfl⟩,pc,by cases z <;> exact h.index,
   by cases z <;> exact h.shift⟩⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
structure Decision (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Station z s b d i where
 pc : s.pc=if d=7∨d=6∧156≤4*i then setupPC z 7352 else setupPC z 7364
 shift : s.getReg (maskR z)=expandD (word (d+1))
theorem cmp4 (a : Valid d i) :
  (!BitVec.ult 155 ((BinOp.w .sll).eval (word i) 2))=decide (¬156≤4*i):=by
 have all : ∀ x : Fin 256,(!BitVec.ult 155 ((BinOp.w .sll).eval (word x.val) 2)) =
   decide (¬156≤4*x.val):=by decide +kernel
 exact all ⟨i,a.bound.2⟩
theorem decide6 (h : Station z s b d i) (a : Valid d i) (r : Room z b) (d6 : d=6)
   (pc : s.pc=setupPC z 7340) (ix : s.getReg .x12=word i)
   (sf : s.getReg (maskR z)=expandD (word (d+1))) :
   Decision z (st7340 z s) b d i:=by
 have w:=run7340 pc
 have endpc : (st7340 z s).pc =
     if (!BitVec.ult 155 ((BinOp.w .sll).eval (s.getReg .x12) 2)) then
       setupPC z 7364 else setupPC z 7352:=by cases z <;> rfl
 rw [ix,cmp4 a] at endpc
 simp only [decide_eq_true_eq,ite_not] at endpc
 refine ⟨⟨w.keep r h.toHeldAt,by cases z <;> exact h.mark,by cases z <;> exact h.addr,by cases z <;> exact h.offR,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩,?_,by cases z <;> exact sf⟩
 simpa only [d6,show ¬(6:Nat)=7 by decide,false_or,true_and] using endpc
theorem decideDepth (h : Seeking z s b d i) (a : Valid d i) (r : Room z b) (d7 : d≠7) :
   ∃ t n,Move z s t [] n n∧n ≤ 5∧Decision z t b d i:=by
 have pc:=h.pc
 rw [if_neg d7] at pc
 have w:=run7332 pc
 have hd:=a.depth
 have test : (word (d+1) != (7:Word))=decide (d≠6):=by interval_cases d <;> decide
 have endpc : (st7332 z s).pc=if (s.getReg .x18 != 7) then setupPC z 7364 else
     setupPC z 7340:=by cases z <;> rfl
 rw [h.depth,test] at endpc
 simp only [decide_eq_true_eq,ne_eq,ite_not] at endpc
 have g : Station z (st7332 z s) b d i := ⟨w.keep r h.toHeldAt,by cases z <;> exact h.mark,by cases z <;> exact h.addr,by cases z <;> exact h.offR,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩
 have sf : (st7332 z s).getReg (maskR z)=expandD (word (d+1)):=by
   cases z <;> exact h.shift
 by_cases d6 : d=6
 · rw [if_pos d6] at endpc
   have ix : (st7332 z s).getReg .x12=word i:=by cases z <;> exact h.index
   exact ⟨_,_,w.trans (run7340 endpc),by decide,decide6 g a r d6 endpc ix sf⟩
 rw [if_neg d6] at endpc
 exact ⟨_,_,w,by decide,⟨g,by rw [if_neg (by omega)];exact endpc,sf⟩⟩
theorem resolve (h : Seeking z s b d i) (a : Valid d i) (r : Room z b) :
   ∃ t n,Move z s t [] n n∧n ≤ 5∧Decision z t b d i:=by
 by_cases d7 : d=7
 · have pc:=h.pc
   rw [if_pos d7] at pc
   exact ⟨_,_,zero_move _ _,by decide,⟨h.toStation,by rw [if_pos (Or.inl d7)];exact pc,h.shift⟩⟩
 exact decideDepth h a r d7
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
structure Armed (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Station z s b d i where
 pc : s.pc=setupPC z 7144
 zero : s.getReg .x12=0
 mask : s.getReg (maskR z)=word (Install.maskAt d i)
structure TableAt (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Station z s b d i where
 pc : s.pc=setupPC z 7376
 scale : s.getReg .x12=word (4*d)
 table : s.getReg (maskR z)=tablePtr z false
theorem bitsHead (h : Decision z s b d i) (hd : d<8) (r : Room z b)
   (pc : s.pc=setupPC z 7364) :
   ∃ t,Move z s t [] 3 3∧TableAt z t b d i:=by
 have x:=run7364 pc
 have y:=ld7372 (x.level r h.toLevel).toHeld r (by cases z <;> rfl)
 have w:=x.trans y
 have k : (st7364 z s).getReg .x12 =
     ((s.getReg (maskR z) >>> (32:Nat)) <<< (2:Nat)):=by cases z <;> rfl
 rw [h.shift,(scale_D hd).2] at k
 exact ⟨_,w,⟨⟨w.keep r h.toHeldAt,by cases z <;> exact h.mark,by cases z <;> exact h.addr,by cases z <;> exact h.offR,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩,
   rfl,by cases z <;> exact k,by cases z <;> rfl⟩⟩
theorem bitsTail (h : TableAt z s b d i) (r : Room z b) (hd : d<8)
   (cfg : Environment z s) (val : bitCount d i=param false d) :
   ∃ t,Move z s t [] 7 7∧Armed z t b d i:=by
 let u:=st7376 z s
 have x:=run7376 h.pc
 have ptr : u.getReg .x12=s.getReg (maskR z) + s.getReg .x12:=by
   unfold u;cases z <;> rfl
 rw [h.table,h.scale] at ptr
 have y:=lwu7380 hd (x.env cfg).1 (by cases z <;> rfl) ptr
 let v:=pull z u 7380 (maskR z) (word (param false d))
 have q:=run7384 (s:=v) (z:=z) rfl
 have w:=(x.trans y).trans q
 have mask : (st7384 z v).getReg (maskR z)=bitMask (word (param false d)) :=
   by unfold v;cases z <;> rfl
 rw [lowMask hd,← val] at mask
 exact ⟨_,w,⟨⟨w.keep r h.toHeldAt,by cases z <;> exact h.mark,by cases z <;> exact h.addr,by cases z <;> exact h.offR,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩,
   by cases z <;> rfl,by cases z <;> rfl,mask⟩⟩
theorem arm (h : Decision z s b d i) (a : Valid d i) (r : Room z b)
   (l : Install.leafAt d i ≠ true) (cfg : Environment z s) :
   ∃ t n,Move z s t [] n n∧n ≤ 10∧Armed z t b d i:=by
 have pc:=h.pc
 by_cases top : d=7∨d=6∧156≤4*i
 · rw [if_pos top] at pc
   have w:=run7352 pc
   have zero : Install.maskAt d i=0:=by simp [Install.maskAt,bitCount,top]
   exact ⟨_,_,w,by decide,⟨⟨w.keep r h.toHeldAt,by cases z <;> exact h.mark,by cases z <;> exact h.addr,by cases z <;> exact h.offR,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩,
     by cases z <;> rfl,by cases z <;> rfl,by rw [zero];cases z <;> rfl⟩⟩
 rw [if_neg top] at pc
 have bit : bitCount d i=param false d:=by
   unfold bitCount
   simp only [Bool.or_eq_true,decide_eq_true_eq]
   rw [if_neg (fun q=>q.elim l top)]
 have hd:=before_bottom a l
 obtain ⟨u,x,v⟩:=bitsHead h hd r pc
 obtain ⟨_,y,k⟩:=bitsTail v r hd (x.env cfg) bit
 exact ⟨_,_,x.trans y,by decide,k⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem sealArm (h : Armed z s b d i) (r : Room z b) (l : Install.leafAt d i ≠ true) :
   Chosen z (st7144 z s) b d i:=by
 have w:=run7144 h.pc
 have ptr : (st7144 z s).getReg .x13=s.getReg (baseR z) + s.getReg (offsetR z):=by
   cases z <;> rfl
 rw [h.addr,h.offR] at ptr
 exact ⟨w.keep r h.toHeldAt,by cases z <;> rfl,by cases z <;> exact h.mark,
   by rw [flag64,if_neg l];cases z <;> exact h.zero,ptr,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.mask,
   by rw [branch64,if_neg l];cases z <;> exact h.kind⟩
theorem choose (h : Routed z s b d i) (a : Valid d i) (r : Room z b) (env : Environment z s) :
   ∃ t n,Move z s t (capLog d i) n n∧n ≤ 26∧Chosen z t b d i:=by
 by_cases l : Install.leafAt d i=true
 · obtain ⟨_,w,k⟩:=tip h a r l
   exact ⟨_,_,w,by decide,k⟩
 obtain ⟨_,w,x⟩:=look h a r l env
 obtain ⟨_,u,y⟩:=assign x a r
 obtain ⟨_,j,v,hv,dec⟩:=resolve y a r
 have total:=(w.trans u).trans v
 obtain ⟨_,m,e,k,t⟩:=arm dec a r l (total.env env)
 exact ⟨_,_,(total.trans e).trans (run7144 t.pc),by omega,sealArm t r l⟩
def early (d i : Nat) : Journal:=capLog d i ++ marked d i ++ header d i
theorem classify (h : Head z s b d i) (env : Environment z s) (r : Room z b) (a : Valid d i) :
  ∃ t n c,Steps z.image s n c t∧c ≤ 51∧Effects z s t (early d i)∧Chosen z t b d i:=by
 obtain ⟨_,n,g,w,hw,l,cfg,x⟩:=start h env r a
 obtain ⟨_,_,j,hj,y⟩:=route x r a
 obtain ⟨_,_,k,hk,q⟩:=choose y a r (j.env cfg)
 exact ⟨_,_,_,w.trans (j.trans k).steps,by omega,l.trans (j.trans k).effects,q⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s : MachineState} {d i : Nat} {v : U32}
theorem lw7152 (pc : s.pc=setupPC z 7152)
  (ptr : s.getReg .x9=rowBank z) :
  Move z s (pull z s 7152 (sel z .x17 .x14) (read32 ((tape z s).base))) [] 1 1:=by
 refine load_port .base (rd:=(sel z .x17 .x14)) (rs:=.x9) (δ:=0#64)
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc ?_
 rw [ptr,BitVec.add_zero]; cases z <;> rfl
theorem lw7160 (pc : s.pc=setupPC z 7160)
  (ptr : s.getReg .x8=srcBuf z) :
  Move z s (pull z s 7160 (sel z .x17 .x14) (read32 ((tape z s).off))) [] 1 1:=by
 refine load_port .off (rd:=(sel z .x17 .x14)) (rs:=.x8) (δ:=0#64)
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc ?_
 rw [ptr,BitVec.add_zero]; cases z <;> rfl
theorem lw7192 (pc : s.pc=setupPC z 7192)
  (ptr : s.getReg .x9=rowBank z) :
  Move z s (pull z s 7192 .x13 (read32 ((tape z s).base))) [] 1 1:=by
 refine load_port .base (rd:=.x13) (rs:=.x9) (δ:=0#64)
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc ?_
 rw [ptr,BitVec.add_zero]; cases z <;> rfl
theorem lw7216 (a : Valid d i) (pc : s.pc=setupPC z 7216)
  (ptr : s.getReg (sel z .x14 .x15)=fieldAddr z d i 16) :
  Move z s (pull z s 7216 .x12 (read32 (Port.read (tape z s) (slotId d i 4)))) [] 1 1:=by
 refine load_port (slotId d i 4) (rd:=.x12) (rs:=(sel z .x14 .x15)) (δ:=0#64)
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc ?_
 rw [ptr,BitVec.add_zero]; exact a.addr z 4
theorem lw7220 (pc : s.pc=setupPC z 7220)
  (ptr : s.getReg .x8=srcBuf z) :
  Move z s (pull z s 7220 .x13 (read32 ((tape z s).off))) [] 1 1:=by
 refine load_port .off (rd:=.x13) (rs:=.x8) (δ:=0#64)
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc ?_
 rw [ptr,BitVec.add_zero]; cases z <;> rfl
theorem lw7232 (a : Valid d i) (pc : s.pc=setupPC z 7232)
  (ptr : s.getReg .x11=fieldAddr z d i 8) :
  Move z s (pull z s 7232 .x12 (read32 (Port.read (tape z s) (slotId d i 2)))) [] 1 1:=by
 refine load_port (slotId d i 2) (rd:=.x12) (rs:=.x11) (δ:=0#64)
  (by unfold InBody;decide) (by cases z <;> rfl) (by cases z <;> decide) pc ?_
 rw [ptr,BitVec.add_zero]; exact a.addr z 2
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
structure Deposit (z : Site) (s : MachineState) (b d i p : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z p
 mark : s.getReg .x11=fieldAddr z d i 8
 value : s.getReg .x12=flag64 d i
 ptr : s.getReg .x13=pointer z d i
 capPtr : s.getReg (flgR z)=fieldAddr z d i 16
 capVal : s.getReg (capR z)=word (limitAt d i)
 kind : s.getReg (nodeR z)=branch64 d i
def midLog (g : Tape) (d i : Nat) : Journal :=
 [(slotId d i 5,g.base),(slotId d i 3,small (Install.maskAt d i))]
theorem mid (h : Chosen z s b d i) (a : Valid d i) (r : Room z b) :
   ∃ t,Move z s t (midLog (tape z s) d i) 3 3∧Deposit z t b d i 7160:=by
 have x:=sw7148 a (v:=small (Install.maskAt d i)) h.pc h.ptr
   (by change (s.getReg (maskR z)).truncate 32=_;rw [h.mask,truncate])
 let u:=push z s 7148 (slotId d i 3) (small (Install.maskAt d i))
 have y:=lw7152 (s:=u) (z:=z) rfl h.base
 let t:=pull z u 7152 (sel z .x17 .x14) (read32 (tape z u).base)
 have same : (tape z u).base=(tape z s).base:=x.effects.view .base
 have e : t.getReg (sel z .x17 .x14)=read32 (tape z u).base:=by unfold t;cases z <;> rfl
 have q:=sw7156 a (s:=t) (z:=z) (v:=(tape z s).base) rfl
   (by unfold t;cases z <;> exact h.ptr) (by rw [e,read32_low,same])
 have w:=(x.trans y).trans q
 exact ⟨_,w,⟨w.keep r h.toHeldAt,rfl,by cases z <;> exact h.mark,by cases z <;> exact h.value,by cases z <;> exact h.ptr,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩⟩
theorem nextOffset (h : Deposit z s b d i 7160) (a : Valid d i) (r : Room z b) :
   ∃ t,Move z s t [(slotId d i 6,(tape z s).off)] 2 2∧Deposit z t b d i 7168:=by
 have y:=lw7160 h.pc h.off
 let t:=pull z s 7160 (sel z .x17 .x14) (read32 (tape z s).off)
 have e : t.getReg (sel z .x17 .x14)=read32 (tape z s).off:=by unfold t;cases z <;> rfl
 have q:=sw7164 a (s:=t) (z:=z) (v:=(tape z s).off) rfl
   (by unfold t;cases z <;> exact h.ptr) (by rw [e,read32_low])
 have w:=y.trans q
 exact ⟨_,w,⟨w.keep r h.toHeldAt,rfl,by cases z <;> exact h.mark,by cases z <;> exact h.value,by cases z <;> exact h.ptr,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩⟩
def resetLog (d i : Nat) : Journal :=
 [(slotId d i 7,0),(slotId d i 8,0),(slotId d i 9,0),(slotId d i 10,0)]
theorem reset (h : Deposit z s b d i 7168) (a : Valid d i) (r : Room z b) :
  ∃ t,Move z s t (resetLog d i) 4 4∧Deposit z t b d i 7184:=by
 have u:=sw7168 a (v:=0) h.pc h.ptr rfl
 let s1:=push z s 7168 (slotId d i 10) 0
 have v:=sw7172 a (v:=0) (s:=s1) (z:=z) rfl h.ptr rfl
 let s2:=push z s1 7172 (slotId d i 9) 0
 have q:=sw7176 a (v:=0) (s:=s2) (z:=z) rfl h.ptr rfl
 let s3:=push z s2 7176 (slotId d i 8) 0
 have y:=sw7180 a (v:=0) (s:=s3) (z:=z) rfl h.ptr rfl
 have w:=((u.trans v).trans q).trans y
 exact ⟨_,w,⟨w.keep r h.toHeldAt,rfl,h.mark,h.value,h.ptr,h.capPtr,h.capVal,h.kind⟩⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
def recordLog (g : Tape) (d i : Nat) : Journal :=
 resetLog d i ++ [(slotId d i 6,g.off)] ++ midLog g d i ++ early d i
theorem record (h : Head z s b d i) (env : Environment z s) (r : Room z b) (a : Valid d i) :
  ∃ t n c,Steps z.image s n c t∧c ≤ 60 ∧
   Effects z s t (recordLog (tape z s) d i)∧Deposit z t b d i 7184:=by
 obtain ⟨t,n,c,path,cap,eff,x⟩:=Nodes.classify h env r a
 obtain ⟨u,w,y⟩:=mid x a r
 obtain ⟨_,q,e⟩:=nextOffset y a r
 obtain ⟨_,j,k⟩:=reset e a r
 have same : (tape z t).base=(tape z s).base:=eff.view .base
 have off : (tape z u).off=(tape z s).off:=(eff.trans w.effects).view .off
 have total:=eff.trans ((w.trans q).trans j).effects
 unfold midLog at total
 rw [same,off] at total
 exact ⟨_,_,_,path.trans ((w.trans q).trans j).steps,by omega,total,k⟩
theorem recordAt (g : Tape) (d i : Nat) (j : Fin 11) :
  readBack g (slotId d i j) (recordLog g d i)=g.record d i j.val:=by
 simp only [recordLog,resetLog,midLog,early,header,marked,capLog,List.cons_append,List.nil_append,
  readBack,slotId,Port.grid.injEq,true_and]
 fin_cases j <;> rfl
theorem recordElse (g : Tape) (a : Valid d i) (k : Fin 512) (j : Fin 11) (ne : k.val ≠ heap d i) :
   readBack g (.grid k j) (recordLog g d i)=g.grid k j:=by
 have far : k ≠ (⟨heap d i % 512, Nat.mod_lt _ (by decide)⟩ : Fin 512) := by
   rw [Ne,Fin.ext_iff]
   simpa only [Nat.mod_eq_of_lt a.bound.1] using ne
 simp only [recordLog,resetLog,midLog,early,header,marked,capLog,List.cons_append,List.nil_append,
   readBack,slotId,Port.grid.injEq,far,false_and,if_false,Port.read]
theorem grid_ok (g : Tape) (a : Valid d i) (k : Fin 512) (j : Fin 11) :
   readBack g (.grid k j) (recordLog g d i)=(g.emit d i).grid k j:=by
 change _=if k.val=heap d i then g.record d i j.val else g.grid k j
 by_cases e : k.val=heap d i
 · have id : Port.grid k j=slotId d i j:=by
     rw [slotId,Port.grid.injEq]
     exact ⟨Fin.ext (e.trans (Nat.mod_eq_of_lt a.bound.1).symm),rfl⟩
   rw [id,recordAt,if_pos e]
 rw [recordElse g a k j e,if_neg e]
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem lowSum (x y : Word) :
  (x+y).truncate 32=x.truncate 32 + y.truncate 32 :=
 BitVec.setWidth_add x y (by decide : 32 ≤ 64)
def increment (kind cap twice : Word) : Word :=
 cap + ((BinOp.w .sub).eval 0 kind &&& twice)
theorem exact_increment (a : Valid d i) (nr : d≠0) :
   increment (branch64 d i) (word (limitAt d i)) (word (limitAt d i) <<< (1:Nat)) =
   word (reserve d i):=by
 unfold reserve increase branch64 limitAt
 rw [if_neg nr]
 split
 · decide +kernel
 · have hd:=a.depth
   interval_cases d <;> decide +kernel
theorem nonroot (a : Valid d i) :
   (word (heap d i) == (1:Word))=decide (d=0):=by
 have n : (word (heap d i)).toNat=heap d i:=by
   have h:=a.bound.1
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 by_cases zero : d=0
 · subst d
   have hi : i<1:=a.index
   rw [show i=0 by omega];rfl
 have pow : 2≤2^d:=by
   have hd:=a.depth
   interval_cases d <;> first | decide | omega
 have ne : word (heap d i) ≠ 1:=by
   intro e
   rw [e,show (1:Word).toNat=1 by rfl] at n
   unfold heap at n
   omega
 simp [zero]
 exact ne
def countLog (g : Tape) (d i : Nat) : Journal :=
 if d=0 then [] else
  [(.off,g.off + small (increase d i)),(.base,g.base + small (reserve d i))]
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
structure SumAt (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z 7196
 mark : s.getReg .x11=fieldAddr z d i 8
 capPtr : s.getReg (flgR z)=fieldAddr z d i 16
 capVal : s.getReg (capR z)=word (limitAt d i)
 kind : s.getReg (nodeR z)=branch64 d i
 scaled : s.getReg .x12=word (limitAt d i) <<< (1:Nat)
 old : s.getReg .x13=read32 (tape z s).base
structure AfterBase (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z 7216
 mark : s.getReg .x11=fieldAddr z d i 8
 capPtr : s.getReg (flgR z)=fieldAddr z d i 16
theorem toSum (h : Deposit z s b d i 7188) (r : Room z b) :
   ∃ t,Move z s t [] 2 2∧SumAt z t b d i:=by
 let u:=st7188 z s
 have w:=run7188 h.pc
 have val : u.getReg .x12=s.getReg (capR z) <<< (1:Nat):=by unfold u;cases z <;> rfl
 rw [h.capVal] at val
 have y:=lw7192 (z:=z) (s:=u) (by unfold u;cases z <;> rfl) (by unfold u;cases z <;> exact h.base)
 have total:=w.trans y
 exact ⟨_,total,⟨total.keep r h.toHeldAt,rfl,by cases z <;> exact h.mark,by cases z <;> exact h.capPtr,
   by cases z <;> exact h.capVal,by cases z <;> exact h.kind,by cases z <;> exact val,rfl⟩⟩
theorem writeBase (h : SumAt z s b d i) (a : Valid d i) (r : Room z b) (nr : d≠0) :
   ∃ t,Move z s t [(.base,(tape z s).base + small (reserve d i))] 5 5 ∧
     AfterBase z t b d i:=by
 let u:=st7196 z s
 have w:=run7196 h.pc
 have sum : u.getReg .x12=s.getReg .x13 + increment (s.getReg (nodeR z))
     (s.getReg (capR z)) (s.getReg .x12):=by unfold u;cases z <;> rfl
 rw [h.old,h.kind,h.capVal,h.scaled,exact_increment a nr] at sum
 have y:=sw7212 (z:=z) (s:=u) (v:=(tape z s).base + small (reserve d i))
   (by unfold u;cases z <;> rfl) (by unfold u;cases z <;> exact h.base)
   (by rw [sum,lowSum,read32_low,truncate])
 have total:=w.trans y
 exact ⟨_,total,⟨total.keep r h.toHeldAt,rfl,by cases z <;> exact h.mark,
   by cases z <;> exact h.capPtr⟩⟩
theorem reserveBase (h : Deposit z s b d i 7188) (a : Valid d i) (r : Room z b) (nr : d≠0) :
  ∃ t,Move z s t [(.base,(tape z s).base + small (reserve d i))] 7 7 ∧
   AfterBase z t b d i:=by
 obtain ⟨u,x,v⟩:=toSum h r
 obtain ⟨t,y,k⟩:=writeBase v a r nr
 have same : (tape z u).base=(tape z s).base:=x.effects.view .base
 rw [same] at y
 exact ⟨_,x.trans y,k⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
structure Ready (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z 7236
 value : s.getReg .x12=flag64 d i
structure AfterOffset (z : Site) (s : MachineState) (b d i : Nat) : Prop extends HeldAt z s b d i where
 pc : s.pc=setupPC z 7232
 mark : s.getReg .x11=fieldAddr z d i 8
theorem addOff (h : AfterBase z s b d i) (a : Valid d i) (r : Room z b) (nr : d≠0)
  (val : (slotId d i 4).read (tape z s)=small (limitAt d i)) :
  ∃ t,Move z s t [(.off,(tape z s).off + small (increase d i))] 4 4 ∧
   AfterOffset z t b d i:=by
 have x:=lw7216 a h.pc h.capPtr
 let u:=pull z s 7216 .x12 (read32 ((slotId d i 4).read (tape z s)))
 have y:=lw7220 (s:=u) (z:=z) rfl h.off
 let v:=pull z u 7220 .x13 (read32 (tape z u).off)
 have j:=run7224 (s:=v) (z:=z) rfl
 let q:=st7224 z v
 have sum : q.getReg .x12=read32 (tape z s).off + read32 ((slotId d i 4).read (tape z s)) :=
  by unfold q v u;cases z <;> rfl
 have p:=sw7228 (s:=q) (z:=z) (v:=(tape z s).off + small (increase d i))
  (by unfold q;cases z <;> rfl) (by unfold q v u;cases z <;> exact h.off)
  (by rw [sum,lowSum,read32_low,read32_low,val,increase,if_neg nr])
 have w:=((x.trans y).trans j).trans p
 exact ⟨_,w,⟨w.keep r h.toHeldAt,rfl,by cases z <;> exact h.mark⟩⟩
theorem reload (h : AfterOffset z s b d i) (a : Valid d i) (r : Room z b)
  (val : (slotId d i 2).read (tape z s)=flag d i) :
  ∃ t,Move z s t [] 1 1∧Ready z t b d i:=by
 have w:=lw7232 a h.pc h.mark
 refine ⟨_,w,⟨w.keep r h.toHeldAt,rfl,?_⟩⟩
 change read32 ((slotId d i 2).read (tape z s))=flag64 d i
 rw [val,flag,flag64];split <;> rfl
theorem counters (h : Deposit z s b d i 7188) (a : Valid d i) (r : Room z b) (nr : d≠0)
  (cap : (slotId d i 4).read (tape z s)=small (limitAt d i))
  (tip : (slotId d i 2).read (tape z s)=flag d i) :
  ∃ t,Move z s t (countLog (tape z s) d i) 12 12∧Ready z t b d i:=by
 obtain ⟨u,x,v⟩:=reserveBase h a r nr
 have cap' : (slotId d i 4).read (tape z u) = small (limitAt d i) :=
  (x.effects.view (slotId d i 4)).trans cap
 obtain ⟨s',y,k⟩:=addOff v a r nr cap'
 have tag : (slotId d i 2).read (tape z s')=flag d i :=
  ((x.trans y).effects.view (slotId d i 2)).trans tip
 obtain ⟨t,w,l⟩:=reload k a r tag
 have same : (tape z u).off=(tape z s).off:=x.effects.view .off
 rw [same] at y
 rw [countLog,if_neg nr]
 exact ⟨_,(x.trans y).trans w,l⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem count (h : Deposit z s b d i 7184) (a : Valid d i) (r : Room z b)
   (cap : (slotId d i 4).read (tape z s)=small (limitAt d i))
   (tip : (slotId d i 2).read (tape z s)=flag d i) :
   ∃ t n,Move z s t (countLog (tape z s) d i) n n∧n ≤ 13∧Ready z t b d i:=by
 have w:=run7184 h.pc
 have pc : (st7184 z s).pc=if (s.getReg .x10 == s.getReg .x27) then setupPC z 7236 else
     setupPC z 7188:=by cases z <;> rfl
 rw [h.id,h.one,nonroot a] at pc
 simp only [decide_eq_true_eq] at pc
 by_cases root : d=0
 · rw [if_pos root] at pc
   rw [countLog,if_pos root]
   exact ⟨_,_,w,by decide,⟨w.keep r h.toHeldAt,pc,by cases z <;> exact h.value⟩⟩
 rw [if_neg root] at pc
 have y : Deposit z (st7184 z s) b d i 7188 :=
   ⟨w.keep r h.toHeldAt,pc,by cases z <;> exact h.mark,by cases z <;> exact h.value,by cases z <;> exact h.ptr,
   by cases z <;> exact h.capPtr,by cases z <;> exact h.capVal,by cases z <;> exact h.kind⟩
 have mem : tape z (st7184 z s)=tape z s:=ext_tape w.effects.view
 obtain ⟨t,k,l⟩:=counters y a r root (by rw [mem,cap]) (by rw [mem,tip])
 rw [mem] at k
 have total:=w.trans k
 rw [List.append_nil] at total
 exact ⟨_,_,total,by decide,l⟩
theorem endPC (h : Ready z s b d i) (r : Room z b) :
   AtBranch z b d i (st7236 z s):=by
 have w:=run7236 h.pc
 have k:=w.keep r h.toHeldAt
 have pc : (st7236 z s).pc=if (s.getReg .x12 != 0) then setupPC z 7404 else
     setupPC z 7240:=by cases z <;> rfl
 rw [h.value,flag64] at pc
 unfold AtBranch
 by_cases leaf : Install.leafAt d i=true
 · rw [if_pos leaf] at pc ⊢
   exact ⟨pc,k.sp⟩
 rw [if_neg leaf] at pc ⊢
 exact ⟨k.toLevel,pc,k.id,k.twice⟩
theorem finish (h : Deposit z s b d i 7184) (a : Valid d i) (r : Room z b)
  (cap : (slotId d i 4).read (tape z s)=small (limitAt d i))
  (tip : (slotId d i 2).read (tape z s)=flag d i) :
  ∃ t n,Move z s t (countLog (tape z s) d i) n n∧n ≤ 14∧AtBranch z b d i t:=by
 obtain ⟨_,n,w,hw,k⟩:=count h a r cap tip
 exact ⟨_,_,w.trans (run7236 k.pc),by omega,endPC k r⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem emitted (a : Valid d i)
   (front : Effects z s t (recordLog (tape z s) d i))
   (back : Effects z t u (countLog (tape z t) d i)) :
   tape z u=(tape z s).emit d i:=by
 have sameB : (tape z t).base=(tape z s).base:=front.view .base
 have sameO : (tape z t).off=(tape z s).off:=front.view .off
 rw [countLog,sameB,sameO] at back
 apply ext_tape
 intro p
 apply (back.view p).trans
 cases p with
 | base =>
   change _=(tape z s).base + small (reserve d i)
   by_cases root : d=0
   · rw [if_pos root,reserve,increase,if_pos root,Nat.mul_zero,
       show small 0=0#32 by rfl,BitVec.add_zero]
     exact sameB
   rw [if_neg root];rfl
 | off =>
   change _=(tape z s).off + small (increase d i)
   by_cases root : d=0
   · rw [if_pos root,increase,if_pos root,show small 0 = 0#32 by rfl,BitVec.add_zero]
     exact sameO
   rw [if_neg root];rfl
 | grid k j =>
   have v:=(front.view (.grid k j)).trans (grid_ok _ a k j)
   split <;> exact v
theorem local_node (h : Head z s b d i) (env : Environment z s) (r : Room z b) (a : Valid d i) :
   ∃ t n c,Steps z.image s n c t∧c ≤ 74∧Stay z b s t ∧
     tape z t=(tape z s).emit d i∧AtBranch z b d i t:=by
 obtain ⟨t,n,c,w,hw,front,ready⟩:=record h env r a
 have cap : (slotId d i 4).read (tape z t)=small (limitAt d i) :=
   (front.view (slotId d i 4)).trans (recordAt _ d i 4)
 have bit : (slotId d i 2).read (tape z t)=flag d i :=
   (front.view (slotId d i 2)).trans (recordAt _ d i 2)
 obtain ⟨u,m,back,hb,endpoint⟩:=finish ready a r cap bit
 exact ⟨_,_,_,w.trans back.steps,by omega,(front.trans back.effects).stay b,
   emitted a front back.effects,endpoint⟩
theorem single (z : Site) : Single z:=by
 intro s b d i hd hi room env head
 obtain ⟨_,_,_,w,fee,mem,tapeEq,k⟩:=local_node head env room ⟨hd,hi⟩
 exact ⟨_,_,_,w,by omega,mem,tapeEq,k⟩
end A156.KG.Nodes
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
open A156.Frozen hiding small
def firstRight (b : Nat) (x : VT) (Y : List VT) : Option Pick :=
 ((Y.filter fun y=>agree b x.val y.val).map fun y=>(x,y)).head?
theorem first_cons (b : Nat) (x y : VT) (Y : List VT) :
  firstRight b x (y :: Y)=if agree b x.val y.val then some (x,y) else firstRight b x Y:=by
 unfold firstRight
 rw [List.filter_cons]
 split <;> rfl
theorem pairs_cons (b : Nat) (x : VT) (X Y : List VT) :
  (pairs b (x::X) Y).head? = (firstRight b x Y).or (pairs b X Y).head? := by
 unfold pairs
 rw [List.flatMap_cons,List.head?_append]
 rfl
def lowMatch (b : Nat) (x y : Word):=((y ^^^ x) &&& word (2^b-1)) == 0
theorem lowMatch_ok (b : Nat) (hb : b≤64) (x y : Node) :
  lowMatch b (splitNode x).x (splitNode y).x=agree b x y:=by
 have lt : 2^b-1 < 2^64:=by
  have le:=Nat.pow_le_pow_right (n:=2) (by decide) hb
  have pos : 0 < 2^64:=by decide
  omega
 have dvd : 2^b ∣ (2:Nat)^64:=Nat.pow_dvd_pow _ hb
 apply Bool.eq_iff_iff.mpr
 simp only [lowMatch,agree,beq_iff_eq]
 rw [BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_xor,word,BitVec.toNat_ofNat,
  Nat.mod_eq_of_lt lt,Nat.and_two_pow_sub_one_eq_mod,Nat.xor_mod_two_pow]
 change (y.extractLsb' 0 64).toNat % 2^b ^^^ (x.extractLsb' 0 64).toNat % 2^b = 0 ↔ _
 rw [Nat.xor_eq_zero_iff,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
  Nat.shiftRight_zero,Nat.shiftRight_zero,Nat.mod_mod_of_dvd _ dvd,Nat.mod_mod_of_dvd _ dvd,eq_comm]
end A156.KG.Root
end
