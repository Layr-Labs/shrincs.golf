import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.BootPack
import ShrincsGolfCandidate.Match.Machine.SignVmBoot
import ShrincsGolfCandidate.Match.Machine.SignVmPrep
import ShrincsGolfCandidate.Match.Machine.NttGen
import ShrincsGolfCandidate.Match.Machine.NttLoaded
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
structure Table (ro : Nat) : Prop where
  aligned : ro % 8 = 0
  above : 0x100000 ≤ ro
  bound : ro + 74616 ≤ MEMORY_BYTES
theorem Table.keep {ro : Nat} {s t : MachineState} (h : Table ro) (d : DataAt Ntt.data ro s)
    (f : ∀ a : Word, ro ≤ a.toNat → t.getMem a = s.getMem a) :
    DataAt Ntt.data ro t := by
  intro i hi
  refine (f _ ?_).trans (d i hi)
  rw [Ntt.data_length] at hi
  have b := h.bound
  unfold MEMORY_BYTES at b
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega
end ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
namespace ShrincsGolfCandidate.S2769.Machine.Ntt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open TreeField
open Pass (w)
open CosetNTT.Clip (D)
open CosetNTT (size)
open S2795.Red.Gen (digits)
theorem startNodeAt {l : Fin 4} {s : MachineState} {addr : Word}
    (X : Nat) (x : CosetNTT.Pos l)
    (h : cellLimbs s addr =
      packedWords (CosetNTT.Clip.start (digits CosetNTT.P (D l) X) x).val) :
    NodeAt s addr (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2) := by
  let v := CosetNTT.Clip.start (digits CosetNTT.P (D l) X) x
  rw [CosetNTT.Clip.startOf_eq, FieldRun.nodeAt_field v.isLt]
  simp only [cellLimbs,cell,packedWords,Prod.mk.injEq] at h
  refine ⟨BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat]; exact h.1
  · rw [BitVec.toNat_ofNat]; exact h.2.1
  · rw [BitVec.toNat_ofNat, ← h.2.2, Nat.mod_eq_of_lt (BitVec.isLt _)]
theorem transform_start_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    {l : Fin 4} (X : Nat) (j : Fin (CosetNTT.cosets l))
    {s : MachineState} {ro : Nat} (pc : s.pc = entry)
    (base : s.getReg .x8 = w ro) (load : Prep.Loaded ro s)
    (len : s.getReg .x10 = w (size l)) (count : s.getReg .x11 = w (D l))
    (coset : s.getReg .x12 = w j) (table : s.getReg .x13 = w (ro+twiddleOffset))
    (src : ∀ i, Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s) :
    ∃ t, Steps image s (transformSteps l j) (transformCycles l j) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved transformRegs s t ∧
      MemEqOutside (Prep.frame l) s t ∧
      (∀ i, Prep.Input (l := l) (digits CosetNTT.P (D l) X) (j.val+1) i t) ∧
      ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = j →
        NodeAt t (w (Pass.ptr (CosetNTT.place x).2))
          (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2) := by
  obtain ⟨t,run,ret,regs,mem,next,cells⟩ :=
    transform_run hc (digits CosetNTT.P (D l) X) j pc base load len count coset table src
  exact ⟨t,run,ret,regs,mem,next,fun x hx => startNodeAt X x (cells x hx)⟩
end ShrincsGolfCandidate.S2769.Machine.Ntt
namespace ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Scheme
open CosetNTT (Pos place ix chains size leaves cosets)
open Survive.Fold91
def StartsAt (l : Fin 4) (X count : Nat) (s : MachineState) : Prop :=
  ∀ x : Pos l, (place x).1.val < count →
    NodeAt s (BitVec.ofNat 64 (0x50000+24*ix x))
      (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2)
variable {l : Fin 4} {X : Nat} {s t : MachineState}
theorem StartsAt.empty : StartsAt l X 0 s := fun _ h => absurd h (Nat.not_lt_zero _)
theorem StartsAt.append (j : Fin (cosets l)) (prev : StartsAt l X j s)
    (keep : ∀ a, 0x50000 ≤ a → a < 0x50000+24*(size l*j.val) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (current : ∀ x : Pos l, (place x).1 = j →
      NodeAt s (Ntt.Pass.w (Ntt.Pass.ptr (place x).2))
        (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2))
    (copy : ∀ i < size l, Ntt.cell t (BitVec.ofNat 64 (0x50000+24*(size l*j.val+i))) =
      Ntt.cell s (Ntt.Pass.w (Ntt.Pass.ptr i))) :
    StartsAt l X (j.val+1) t := by
  intro x hx
  have pos : 0 < size l := by fin_cases l <;> decide
  by_cases eq : (place x).1.val = j.val
  · have index : size l*j.val+(place x).2.val = ix x := by
      rw [← eq, Nat.add_comm]
      exact Nat.mod_add_div _ _
    have copied := copy _ (place x).2.isLt
    rw [index] at copied
    simp only [Ntt.cell,Prod.mk.injEq] at copied
    rw [NodeAt,copied.1,copied.2.1,copied.2.2]
    exact current x (Fin.ext eq)
  · have before : (place x).1.val < j.val := by omega
    have low : ix x < size l*j.val := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp before
    have old := prev x before
    rw [NodeAt,← BitVec.ofNat_add,← BitVec.ofNat_add] at old ⊢
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact old
def leafSrc (l : Fin 4) (lf : Nat) := 0x50000+24*(lf*chains l)
def leafDst (lf : Nat) := 0xd4000+72*lf
theorem leafSpace (lf : Fin (leaves l)) : Space (leafSrc l lf) (leafDst lf) := by
  have hi := lf.isLt
  unfold leafSrc leafDst
  fin_cases l <;> norm_num [leaves,chains,htL,htN] at hi ⊢ <;> constructor <;> omega
theorem StartsAt.row (full : StartsAt l X (cosets l) s) (lf : Fin (leaves l)) :
    ∀ i < (row91 l).size, NodeAt s (BitVec.ofNat 64 (leafSrc l lf+24*i))
      (startOf l (coefsOf (CosetNTT.Clip.D l) X) lf i) := by
  intro i hi
  have n : (row91 l).size = chains l := by fin_cases l <;> rfl
  let x : Pos l := (lf,⟨i,n ▸ hi⟩)
  have addr : 0x50000+24*ix x = leafSrc l lf+24*i := by
    simp only [ix,x,leafSrc,Nat.mul_add,Nat.add_assoc]
  have atCell := full x (place x).1.isLt
  rwa [addr] at atCell
end ShrincsGolfCandidate.S2769.Machine.TreeT
namespace ShrincsGolfCandidate.S2769.Machine.TreeT.Scatter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Ntt (cell cell_preserved)
open Ntt.Pass (w ptr)
set_option maxRecDepth 24576
def code : List (BitVec 32) :=
  [0x00033e83#32,0x00833f03#32,0x01033f83#32,0x01de3023#32,0x01ee3423#32,
   0x01fe3823#32,0x01830313#32,0x018e0e13#32,0xfe5310e3#32]
abbrev regs : List Reg := [.x6,.x28,.x29,.x30,.x31]
shrincs_block copyBlock := symRun {} code 0x1000#64 9
variable {image : Image} {entry : Word} {s : MachineState}
private theorem readWord (st : SymState) (pc : Word) (off : Word) {v : E}
    (h : readMem {} ⟨some (.reg .x28), off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem (s.getReg .x28 + off) = v.eval s := by
  rw [SymState.toState_getMem]
  exact readMem_sound h s ((Oblig.all_iff s []).mp trivial)
theorem turn (hc : CodeAt image entry code) (pc : s.pc = entry)
    {src dst stop : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w stop) (sa : src%8 = 0) (da : dst%8 = 0)
    (sb : src+24 ≤ stop) (eb : stop ≤ dst) (db : dst+24 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = (if src+24 = stop then entry+36 else entry) ∧
      RegsPreserved regs s t ∧ MemEqOutside [(dst,dst+24)] s t ∧
      t.getReg .x6 = w (src+24) ∧ t.getReg .x28 = w (dst+24) ∧
      cell t (w dst) = cell s (w src) := by
  unfold MEMORY_BYTES at db
  have access {p i : Nat} (al : p%8 = 0) (ia : i%8 = 0) (bd : p+i+8 ≤ MEMORY_BYTES) :
      accessValid (w p + w i) 8 = true := by
    unfold MEMORY_BYTES at bd
    rw [w,w,bv_ofNat_add]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> first | exact bd | omega
  have run := symRun_reloc copyBlock rfl hc s pc (by
    simp only [Result.obligs,copyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,b]
    repeat' first | apply And.intro | apply access <;> first | assumption | decide | unfold MEMORY_BYTES; omega)
  let p := copyBlock.res.pc.eval s + (entry - 0x1000#64)
  let t := copyBlock.res.st.toState s p
  refine ⟨t,run,?_,SymState.regsPreserved rfl s p,?_,?_,?_,?_⟩
  · have eq : w src + 24#64 = w stop ↔ src+24 = stop := by
      change w src + w 24 = w stop ↔ _
      rw [w,w,w,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
    rw [SymState.toState_pc]
    simp only [p,copyBlock.res,E.eval,BinOp.eval,CmpOp.eval,a,e,bne_iff_ne,ne_eq,eq,ite_not]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off entry 0#64 4132#64 36 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off entry 0#64 4096#64 0#64 rfl
  · apply SymState.memEqOutside s p
    intro kv hk q hq
    have h := hq _ (List.mem_cons_self ..)
    simp only [copyBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval,E.eval,b,w,bv_ofNat_add] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at h <;> simp only at h <;> omega
  · change s.getReg .x6 + w 24 = _
    rw [a,w,w,bv_ofNat_add]
  · change s.getReg .x28 + w 24 = _
    rw [b,w,w,bv_ofNat_add]
  · have r0 := readWord (s := s) copyBlock.res.st p 0#64 (v := .ld (.reg .x6)) rfl
    have r8 := readWord (s := s) copyBlock.res.st p 8#64 (v := .ld (.bin .add (.reg .x6) (.c 8))) rfl
    have r16 := readWord (s := s) copyBlock.res.st p 16#64 (v := .ld (.bin .add (.reg .x6) (.c 16))) rfl
    rw [← a,← b]
    simp only [t,cell,E.eval,BinOp.eval,BitVec.add_zero] at r0 r8 r16 ⊢
    rw [r0,r8,r16]; rfl
theorem loop (hc : CodeAt image entry code) (n : Nat) (pc : s.pc = entry)
    {src dst : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w (src+24*(n+1))) (sa : src%8 = 0) (da : dst%8 = 0)
    (sep : src+24*(n+1) ≤ dst) (db : dst+24*(n+1) ≤ MEMORY_BYTES) :
    ∃ t, Steps image s (9*(n+1)) (9*(n+1)) t ∧ t.pc = entry+36 ∧
      RegsPreserved regs s t ∧ MemEqOutside [(dst,dst+24*(n+1))] s t ∧
      ∀ i < n+1, cell t (w (dst+24*i)) = cell s (w (src+24*i)) := by
  induction n generalizing s src dst with
  | zero =>
    obtain ⟨t,run,tp,r,m,_,_,out⟩ := turn hc pc a b e sa da (by omega) sep db
    refine ⟨t,run,by simpa using tp,r,m,?_⟩
    intro i hi
    rw [show i = 0 by omega]; exact out
  | succ n ih =>
    obtain ⟨u,su,up,ur,um,ua,ub,out⟩ := turn hc pc a b e sa da (by omega) sep (by omega)
    rw [if_neg (by omega)] at up
    have ue : u.getReg .x5 = w (src+24+24*(n+1)) := by
      rw [ur _ (by decide),e,show src+24+24*(n+1) = src+24*(n+1+1) by omega]
    obtain ⟨t,ut,tp,tr,tm,copy⟩ := ih up ua ub ue (by omega) (by omega) (by omega) (by omega)
    refine ⟨t,(su.trans ut).of_eq (by omega) (by omega),tp,
      ur.trans tr (fun _ h => h) (fun _ h => h),?_,?_⟩
    · intro p h
      simp only [List.forall_mem_singleton] at h
      rw [tm p,um p] <;> simp only [List.forall_mem_singleton] <;> omega
    · rintro (_|i) hi
      · exact (cell_preserved (a := dst) (by omega) tm (by simp)).trans out
      · rw [show dst+24*(i+1) = dst+24+24*i by omega,
            show src+24*(i+1) = src+24+24*i by omega,copy i (by omega)]
        apply cell_preserved (by omega) um
        simp only [List.forall_mem_singleton]; omega
end ShrincsGolfCandidate.S2769.Machine.TreeT.Scatter
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Starts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Red.Gen (digits)
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w ptr)
open CosetNTT.Clip (D)
open CosetNTT (size cosets)
open TreeT (StartsAt)
open Link
set_option maxRecDepth 24576
set_option maxHeartbeats 1200000
abbrev pc (l : Fin 4) (off : Nat := 0) := w (0x37ac + 132 * l.val + off)
abbrev dst (l : Fin 4) (j : Nat) := 0x50000 + 24 * (size l * j)
abbrev resume (l : Fin 4) (j : Nat) := if j = cosets l then pc l 128 else pc l 28
def resetCode : List (BitVec 32) := [0x00018413#32, 0x00000393#32]
shrincs_block resetBlock := symRun {} resetCode 0x1000#64 2
def launch (l : Fin 4) : List (BitVec 32) :=
  ![[0x00000437#32, 0x00140413#32, 0x09a00993#32, 0xc29fd0ef#32],
    [0x00001437#32, 0x00140413#32, 0x13b00993#32, 0xba5fd0ef#32],
    [0x00002437#32, 0x00140413#32, 0x08d00993#32, 0xb21fd0ef#32],
    [0x00003437#32, 0x00140413#32, 0x0a600993#32, 0xa9dfd0ef#32]] l
shrincs_block launch0 := symRun {} (launch 0) 0x000037ac#64 4
shrincs_block launch1 := symRun {} (launch 1) 0x00003830#64 4
shrincs_block launch2 := symRun {} (launch 2) 0x000038b4#64 4
shrincs_block launch3 := symRun {} (launch 3) 0x00003938#64 4
def convert (l : Fin 4) : List (BitVec 32) :=
  ![[0xc89fd0ef#32], [0xc15fd0ef#32], [0xba1fd0ef#32], [0xb2dfd0ef#32]] l
shrincs_block convert0 := symRun {} (convert 0) 0x000037bc#64 1
shrincs_block convert1 := symRun {} (convert 1) 0x00003840#64 1
shrincs_block convert2 := symRun {} (convert 2) 0x000038c4#64 1
shrincs_block convert3 := symRun {} (convert 3) 0x00003948#64 1
def args (l : Fin 4) : List (BitVec 32) :=
  ![[0x20000513#32, 0x13200593#32, 0x00038613#32, 0x000066b7#32, 0xe5868693#32, 0x00d406b3#32, 0x825fd0ef#32],
    [0x40000513#32, 0x27300593#32, 0x00038613#32, 0x000066b7#32, 0xe5868693#32, 0x00d406b3#32, 0xfa0fd0ef#32],
    [0x20000513#32, 0x11800593#32, 0x00038613#32, 0x000066b7#32, 0xe5868693#32, 0x00d406b3#32, 0xf1cfd0ef#32],
    [0x20000513#32, 0x14900593#32, 0x00038613#32, 0x000066b7#32, 0xe5868693#32, 0x00d406b3#32, 0xe98fd0ef#32]] l
shrincs_block args0 := symRun {} (args 0) 0x000037c8#64 7
shrincs_block args1 := symRun {} (args 1) 0x0000384c#64 7
shrincs_block args2 := symRun {} (args 2) 0x000038d0#64 7
shrincs_block args3 := symRun {} (args 3) 0x00003954#64 7
def cursors (l : Fin 4) : List (BitVec 32) :=
  ![[0x00048337#32, 0x0004b2b7#32, 0x00003e37#32, 0x03c38e33#32, 0x00050eb7#32, 0x01de0e33#32],
    [0x00048337#32, 0x0004e2b7#32, 0x00006e37#32, 0x03c38e33#32, 0x00050eb7#32, 0x01de0e33#32],
    [0x00048337#32, 0x0004b2b7#32, 0x00003e37#32, 0x03c38e33#32, 0x00050eb7#32, 0x01de0e33#32],
    [0x00048337#32, 0x0004b2b7#32, 0x00003e37#32, 0x03c38e33#32, 0x00050eb7#32, 0x01de0e33#32]] l
shrincs_block cursors0 := symRun {} (cursors 0) 0x000037e4#64 6
shrincs_block cursors1 := symRun {} (cursors 1) 0x00003868#64 6
shrincs_block cursors2 := symRun {} (cursors 2) 0x000038ec#64 6
shrincs_block cursors3 := symRun {} (cursors 3) 0x00003970#64 6
def advance (l : Fin 4) : List (BitVec 32) :=
  ![[0x00138393#32, 0x01500293#32, 0xfa5390e3#32],
    [0x00138393#32, 0x01600293#32, 0xfa5390e3#32],
    [0x00138393#32, 0x01500293#32, 0xfa5390e3#32],
    [0x00138393#32, 0x01200293#32, 0xfa5390e3#32]] l
shrincs_block advance0 := symRun {} (advance 0) 0x00003820#64 3
shrincs_block advance1 := symRun {} (advance 1) 0x000038a4#64 3
shrincs_block advance2 := symRun {} (advance 2) 0x00003928#64 3
shrincs_block advance3 := symRun {} (advance 3) 0x000039ac#64 3
abbrev frame : List (Nat × Nat) := [(0x1000, 0x1040), (0x40000, 0xd4000)]
structure State (l : Fin 4) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  idx : s.getReg .x7 = w j
  base : s.getReg .x8 = w ro
  data : DataAt Ntt.data ro s
  input : ∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s
  starts : StartsAt l X j s
theorem room {l : Fin 4} {j : Nat} (hj : j < cosets l) : dst l j + 24 * size l ≤ 0xd4000 := by
  have cap : size l * cosets l ≤ 22528 := by fin_cases l <;> decide
  have := Nat.mul_le_mul_left (size l) hj
  rw [Nat.mul_succ] at this
  unfold dst
  omega
def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24 * c)) (startOf l cs i c)
theorem matrix {l : Fin 4} {X : Nat} {s : MachineState} (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (CosetNTT.Clip.D l) X) s := by
  intro i hi c hc
  apply h.row ⟨i, hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]
theorem data_layout (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0) :
    Keygen.Table (dataBase (convertImage body extra)) ∧
    dataBase (convertImage body extra) + (convertImage body extra).data.length = MEMORY_BYTES := by
  have len : (convertImage body extra).data.length = 74624 + extra.length + 1728 + 32 + 50032 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append, List.length_replicate, Ntt.data_length, fTables_length,
      show offerBytes.length = 32 from rfl, verifyData_length]
    omega
  simp only [dataBase, len, MEMORY_BYTES]
  exact ⟨⟨by omega, by omega, by unfold MEMORY_BYTES; omega⟩, by omega⟩
theorem ntt_data {ro : Nat} {s : MachineState} (body : List (BitVec 32)) (extra : List Byte)
    (h : DataAt (convertImage body extra).data ro s) : DataAt Ntt.data ro s := by
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)) ro s at h
  intro i hi
  have len := Ntt.data_length
  have read := h i (by simp only [List.length_append]; omega)
  rw [List.append_assoc, List.append_assoc, Machine.drop_take_left (by omega)] at read
  exact read
open Sr.UO.Retry
open Sr.Packed
abbrev bootJump := 0x2ed0106f#32
structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  goSelect : BitVec 32
  stop : BitVec 32
  exit : Fin 3 → BitVec 32
  hostRest : List (BitVec 32)
  extra : List Byte
namespace Parts
variable (p : Parts)
def tail := Lower.routeVm p.goSelect p.stop p.hostRest
def runtime := Lower.image p.scan p.batch bootJump p.fail p.win p.tail p.extra
def suffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData))
def put {α : Type} (l : List α) (i : Nat) (vs : List α) : List α :=
  l.take i ++ (vs ++ l.drop (i + vs.length))
theorem put_get {α : Type} {l vs : List α} {i k : Nat} (hd : k < i ∨ i + vs.length ≤ k) (hk : k < l.length) :
    (put l i vs)[k]? = l[k]? := by
  unfold put
  rcases hd with hd | hd
  · rw [List.getElem?_append_left (by simp <;> omega)]; simp [hd]
  · rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
    simp [List.getElem?_drop]; congr 1; omega
theorem put_prefix {α : Type} {l ws vs : List α} {i j : Nat} (h : ws <+: l.drop j)
    (hd : j + ws.length ≤ i ∨ i + vs.length ≤ j) : ws <+: (put l i vs).drop j := by
  rw [List.prefix_iff_eq_take] at h ⊢
  have hl : ws.length ≤ l.length - j := by have := congrArg List.length h; simp at this; omega
  rw [h]; apply List.ext_getElem?; intro k
  simp only [List.getElem?_take, List.getElem?_drop, List.length_take, List.length_drop]
  by_cases hk : k < min ws.length (l.length - j)
  · have hk' : k < ws.length := by omega
    simp only [hk, hk', if_true]; rw [put_get (by omega) (by omega)]
  · simp only [hk, if_false]; rw [if_neg (by omega)]
theorem put_at {α : Type} {l vs : List α} {i : Nat} (hi : i ≤ l.length) : vs <+: (put l i vs).drop i := by
  unfold put
  rw [List.drop_append_of_le_length (by simp <;> omega), List.drop_eq_nil_of_le (by simp <;> omega), List.nil_append]
  exact List.prefix_append _ _
theorem put_length {α : Type} {l vs : List α} {i : Nat} (hi : i + vs.length ≤ l.length) :
    (put l i vs).length = l.length := by unfold put; simp; omega
def trampSelect  : List (BitVec 32) := [0x000032b7#32, 0x48828293#32, 0xf65ff06f#32] -- @ 0x17fc -> guest 0x3488
def trampRelease : List (BitVec 32) := [0x000042b7#32, 0x3ac28293#32, 0xf59ff06f#32] -- @ 0x1808 -> guest 0x43ac
def trampReread  : List (BitVec 32) := [0x000062b7#32, 0x69428293#32, 0xf4dff06f#32] -- @ 0x1814 -> guest 0x6694
def vmSlotCode : List (BitVec 32) :=
  SignVm.vmSignCode ++ (SignVmPrep.sEmitCode ++ (trampSelect ++ (trampRelease ++ (trampReread ++ [19#32]))))
def genExitJump : BitVec 32 := 0x49c0006f#32 -- JAL x0, +1180 from 0x1c28 -> 0x20c4
def searchHitCode : List (BitVec 32) :=
  [0x419a82b3#32, 0x01800313#32, 0x0262d2b3#32, 0xfff28293#32,
   0x080db303#32, 0x088db383#32, 0x020d8e13#32, 0x01c38863#32,
   0x00028393#32, 0x00030293#32, 0x00038313#32, 0x00128c93#32,
   0x00130c13#32]
def trampTwins : List (BitVec 32) :=
  [0x000022b7#32, 0x3f428293#32, 0xc69ff06f#32] -- @ 0x1af8 -> guest 0x23f4 (twinsVm)
def searchHitVm : List (BitVec 32) := searchHitCode ++ trampTwins
def hole1Vm : List (BitVec 32) :=
  SignCore.core ++ (searchHitVm ++ (List.replicate 15 19#32 ++ (NttGen.genPreSplit ++ [genExitJump])))
def bootTailVm : List (BitVec 32) :=
  [0x00010193#32, 0x00fa0137#32, 0x00000913#32, 0x000042b7#32, 0x93828293#32, 0xe90ff06f#32]
def hole2Vm : List (BitVec 32) := NttGen.genPost ++ bootTailVm
def hole3Vm : List (BitVec 32) :=
  SignCore.entry ++ (List.replicate 11 19#32 ++ SignCore.clipCode)
theorem vmSlotCode_len : vmSlotCode.length = 274 := by
  simp only [vmSlotCode, List.length_append, List.length_cons, List.length_nil,
    SignVm.vmSignCode_len, SignVmPrep.sEmitCode_length, trampSelect, trampRelease, trampReread] <;> rfl
theorem hole1Vm_len : hole1Vm.length = 148 := by
  simp only [hole1Vm, searchHitVm, searchHitCode, trampTwins, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil,
    SignCore.core_len, NttGen.genPreSplit_length] <;> decide
theorem hole2Vm_len : hole2Vm.length = 83 := by
  simp only [hole2Vm, List.length_append, bootTailVm] <;> decide
theorem hole3Vm_len : hole3Vm.length = 64 := by
  simp only [hole3Vm, List.length_append, List.length_replicate, SignCore.entry_len, SignCore.clip_len] <;> decide
def holeClearVm (a n : Nat) : Bool :=
  decide (0x1004 ≤ a) &&
    (decide (0x1824 ≤ a) || decide (a + 4 * n ≤ 0x13dc)) &&
    (decide (0x1c2c ≤ a) || decide (a + 4 * n ≤ 0x19dc)) &&
    (decide (0x20dc ≤ a) || decide (a + 4 * n ≤ 0x1f90)) &&
    (decide (0x25e0 ≤ a) || decide (a + 4 * n ≤ 0x24e0))
def patchCodeVm (code : List (BitVec 32)) : List (BitVec 32) :=
  put (put (put (put (SignVm.signBootEntry :: code.drop 1)
    247 vmSlotCode) 631 hole1Vm) 996 hole2Vm) 1336 hole3Vm
def image : Image := ⟨patchCodeVm p.runtime.code, SignVm.vmSignData⟩
def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x2980006f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail)))))))))
theorem image_eq : p.runtime = convertImage p.body (p.extra ++ Lower.books) := rfl
structure Fits : Prop where
  space : p.scan.length + p.batch.length = 53
  small : p.extra.length ≤ 60640
  align : p.extra.length % 16 = 0
  rest_len : p.hostRest.length = 305
  stored : p.extra.length = 36016
  concrete : p.extra = Mid.Pack.pool
theorem tail_len (h : p.Fits) : p.tail.length = 307 := by
  simp only [tail, Lower.routeVm, List.length_cons, h.rest_len]
theorem bound (h : p.Fits) :
    Lower.At p.runtime 0x2ed8 True ∧ p.runtime.byteSize = 176140 ∧ p.runtime.Valid ⟨2753⟩ layout69 := by
  have hl : p.tail.length < 10000 := by rw [p.tail_len h]; decide
  unfold runtime
  rw [h.concrete]
  obtain ⟨l, _, _, _, _, _, _, _, sz, ok⟩ :=
    Lower.installed p.scan p.batch bootJump p.fail p.win p.tail h.space hl
  rw [p.tail_len h] at sz
  exact ⟨l trivial, sz, ok⟩
theorem runtime_valid (h : p.Fits) : p.runtime.Valid ⟨2753⟩ layout69 := (p.bound h).2.2
theorem data_fit (h : p.Fits) :
    (p.extra ++ Lower.books).length ≤ 63776 ∧ (p.extra ++ Lower.books).length % 16 = 0 := by
  rw [List.length_append, Lower.books_length]
  have := h.small; have := h.align; omega
theorem lengths (h : p.Fits) :
    p.runtime.code.length = 2643 ∧ p.runtime.data.length = 165568 ∧ p.suffix.length = 90944 := by
  have ss : p.suffix.length = 90944 := by
    simp only [suffix, List.length_append, h.stored, Lower.books_length, fTables_length,
      show offerBytes.length = 32 from rfl, verifyData_length]
  have dd : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]; rfl
  have sz := (p.bound h).2.1
  have n : p.runtime.data.length = 165568 := by
    rw [dd, List.length_append, List.length_append, Ntt.data_length, List.length_replicate, ss]
  refine ⟨?_, n, ss⟩
  rw [Image.byteSize, n] at sz
  omega
theorem base_addr (h : p.Fits) : dataBase p.runtime = 0xfd7940 := by
  rw [dataBase, (p.lengths h).2.1]; rfl
private theorem patch_lens (h : p.Fits) :
    let c0 := SignVm.signBootEntry :: p.runtime.code.drop 1
    let c1 := put c0 247 vmSlotCode
    let c2 := put c1 631 hole1Vm
    let c3 := put c2 996 hole2Vm
    c0.length = 2643 ∧ c1.length = 2643 ∧ c2.length = 2643 ∧ c3.length = 2643 ∧
    (patchCodeVm p.runtime.code).length = 2643 := by
  have hr := (p.lengths h).1
  have h0 : (SignVm.signBootEntry :: p.runtime.code.drop 1).length = 2643 := by
    simp only [List.length_cons, List.length_drop, hr]
  have h1 : (put _ 247 vmSlotCode).length = 2643 := (put_length (by rw [h0, vmSlotCode_len]; decide)).trans h0
  have h2 : (put _ 631 hole1Vm).length = 2643 := (put_length (by rw [h1, hole1Vm_len]; decide)).trans h1
  have h3 : (put _ 996 hole2Vm).length = 2643 := (put_length (by rw [h2, hole2Vm_len]; decide)).trans h2
  have h4 : (patchCodeVm p.runtime.code).length = 2643 :=
    (put_length (by rw [h3, hole3Vm_len]; decide)).trans h3
  exact ⟨h0, h1, h2, h3, h4⟩
theorem image_lengths (h : p.Fits) :
    p.image.code.length = 2643 ∧ p.image.data.length = SignVm.vmSignData.length :=
  ⟨(p.patch_lens h).2.2.2.2, by unfold Parts.image; rfl⟩
theorem image_base (h : p.Fits) : dataBase p.image = SignVm.VM_DATA_BASE := by
  rw [dataBase, (p.image_lengths h).2, SignVm.vmSignData_len]; rfl
theorem byteSize (h : p.Fits) : p.image.byteSize = 10572 + SignVm.vmSignData.length := by
  rw [Image.byteSize, (p.image_lengths h).1, (p.image_lengths h).2]
theorem valid (h : p.Fits) : p.image.Valid ⟨2753⟩ layout69 := by
  have hbd := SignVm.vmData_bounds
  have hbase : dataBase p.image = 0xffdf00 := p.image_base h
  refine ⟨?_, ?_, by decide⟩
  · rw [p.byteSize h]; unfold MAX_PROGRAM_BYTES; omega
  · intro b mem
    simp only [layoutBuffers, layout69, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rw [hbase] <;> decide
theorem lift_at {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : holeClearVm a.toNat block.length = true) : CodeAt p.image a block := by
  simp only [holeClearVm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at lo
  obtain ⟨⟨⟨⟨hlo, h0⟩, hA⟩, hB⟩, hD⟩ := lo
  have halign : a.toNat % 4 = 0 := h.2.1
  set idx := (a.toNat - 0x1000) / 4
  have hidx : 1 ≤ idx := by omega
  obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
  have hp0 : block <+: (SignVm.signBootEntry :: p.runtime.code.drop 1).drop idx := by
    rw [hk, List.drop_succ_cons, List.drop_drop, Nat.add_comm 1 k, ← hk]; exact h.2.2.2
  have hl0 : vmSlotCode.length = 274 := vmSlotCode_len
  have hl1 : hole1Vm.length = 148 := hole1Vm_len
  have hl2 : hole2Vm.length = 83 := hole2Vm_len
  have hl3 : hole3Vm.length = 64 := hole3Vm_len
  have hp1 := put_prefix hp0 (i := 247) (vs := vmSlotCode)
    (by rw [hl0]; rcases h0 with h0 | h0 <;> [right; left] <;> omega)
  have hp2 := put_prefix hp1 (i := 631) (vs := hole1Vm)
    (by rw [hl1]; rcases hA with hA | hA <;> [right; left] <;> omega)
  have hp3 := put_prefix hp2 (i := 996) (vs := hole2Vm)
    (by rw [hl2]; rcases hB with hB | hB <;> [right; left] <;> omega)
  have hp4 : block <+: (patchCodeVm p.runtime.code).drop idx :=
    put_prefix hp3 (by rw [hl3]; rcases hD with hD | hD <;> [right; left] <;> omega)
  exact ⟨h.1, h.2.1, h.2.2.1, hp4⟩
theorem lift_hi {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (hi : 0x25e0 ≤ a.toNat) : CodeAt p.image a block :=
  p.lift_at h (by simp only [holeClearVm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
theorem lift_step1 {s t : MachineState} {c : Nat} (h : Steps p.runtime s 1 c t)
    (lo : holeClearVm s.pc.toNat 1 = true) : Steps p.image s 1 c t := by
  simp only [holeClearVm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at lo
  obtain ⟨⟨⟨⟨hlo, h0⟩, hA⟩, hB⟩, hD⟩ := lo
  generalize hm : (1 : Nat) = m at h
  cases h with
  | refl => cases hm
  | step hf hs tail =>
    rename_i instr u m' c'
    have hm0 : m' = 0 := by omega
    subst hm0
    cases tail with
    | refl =>
      refine Steps.step ?_ hs (Steps.refl _)
      unfold fetch at hf ⊢
      split at hf
      · rename_i hcond
        rw [if_pos hcond]
        set idx := (s.pc.toNat - 0x1000) / 4
        have halign : s.pc.toNat % 4 = 0 := hcond.2
        have hidx : 1 ≤ idx := by omega
        obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
        cases hget : p.runtime.code[idx]? with
        | none => rw [hget] at hf; cases hf
        | some w =>
          rw [hget] at hf
          have hlt : idx < p.runtime.code.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          let c0 := SignVm.signBootEntry :: p.runtime.code.drop 1
          let c1 := put c0 247 vmSlotCode
          let c2 := put c1 631 hole1Vm
          let c3 := put c2 996 hole2Vm
          have hl0 : c0.length = p.runtime.code.length := by
            simp only [c0, List.length_cons, List.length_drop]; omega
          have hd0 : vmSlotCode.length = 274 := vmSlotCode_len
          have hd1 : hole1Vm.length = 148 := hole1Vm_len
          have hd2 : hole2Vm.length = 83 := hole2Vm_len
          have hd3 : hole3Vm.length = 64 := hole3Vm_len
          have hg0 : c0[idx]? = some w := by
            simp only [c0]; rw [hk, List.getElem?_cons_succ, List.getElem?_drop, show 1 + k = k + 1 by omega, ← hk, hget]
          have hg1 : c1[idx]? = some w := (put_get (l := c0) (i := 247) (vs := vmSlotCode)
            (by rw [hd0]; rcases h0 with h0 | h0 <;> [right; left] <;> omega) (by omega)).trans hg0
          have hlen1 : idx < c1.length := by
            simp only [c1, put, List.length_append, List.length_take, List.length_drop, hl0, hd0]; omega
          have hg2 : c2[idx]? = some w := (put_get (l := c1) (i := 631) (vs := hole1Vm)
            (by rw [hd1]; rcases hA with hA | hA <;> [right; left] <;> omega) hlen1).trans hg1
          have hlen2 : idx < c2.length := by
            simp only [c2, c1, put, List.length_append, List.length_take, List.length_drop, hl0, hd0, hd1]; omega
          have hg3 : c3[idx]? = some w := (put_get (l := c2) (i := 996) (vs := hole2Vm)
            (by rw [hd2]; rcases hB with hB | hB <;> [right; left] <;> omega) hlen2).trans hg2
          have hlen3 : idx < c3.length := by
            simp only [c3, c2, c1, put, List.length_append, List.length_take, List.length_drop, hl0, hd0, hd1, hd2]; omega
          have hg4 : (patchCodeVm p.runtime.code)[idx]? = some w :=
            (put_get (l := c3) (i := 1336) (vs := hole3Vm)
              (by rw [hd3]; rcases hD with hD | hD <;> [right; left] <;> omega) hlen3).trans hg3
          change (match (patchCodeVm p.runtime.code)[idx]? with | some word => decodeInstruction word | none => none) = _
          rw [hg4]; exact hf
      · exact absurd hf (by simp)
theorem codeAt_entry (h : p.Fits) : CodeAt p.image 0x1000#64 [SignVm.signBootEntry] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [SignVm.signBootEntry] <+: (patchCodeVm p.runtime.code).drop 0
  have hp0 : [SignVm.signBootEntry] <+: (SignVm.signBootEntry :: p.runtime.code.drop 1).drop 0 :=
    ⟨p.runtime.code.drop 1, rfl⟩
  have hp1 := put_prefix hp0 (i := 247) (vs := vmSlotCode) (by decide)
  have hp2 := put_prefix hp1 (i := 631) (vs := hole1Vm) (by decide)
  have hp3 := put_prefix hp2 (i := 996) (vs := hole2Vm) (by decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Vm) (by decide)
theorem codeAt_vmSlot (h : p.Fits) : CodeAt p.image 0x13dc#64 vmSlotCode := by
  have hpl := p.patch_lens h
  refine ⟨by decide, by decide, by rw [vmSlotCode_len]; decide, ?_⟩
  change vmSlotCode <+: (patchCodeVm p.runtime.code).drop 247
  have hp1 := put_at (l := SignVm.signBootEntry :: p.runtime.code.drop 1) (i := 247) (vs := vmSlotCode) (by rw [hpl.1]; decide)
  have hp2 := put_prefix hp1 (i := 631) (vs := hole1Vm) (by rw [vmSlotCode_len]; decide)
  have hp3 := put_prefix hp2 (i := 996) (vs := hole2Vm) (by rw [vmSlotCode_len]; decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Vm) (by rw [vmSlotCode_len]; decide)
theorem codeAt_vmSignCode (h : p.Fits) : CodeAt p.image SignVm.VM_CODE_BASE SignVm.vmSignCode :=
  (Fold91.split_code (p.codeAt_vmSlot h)).1
theorem codeAt_sEmit (h : p.Fits) : CodeAt p.image 0x1774#64 SignVmPrep.sEmitCode := by
  have r := (Fold91.split_code (p.codeAt_vmSlot h)).2
  rw [Fold91.next, SignVm.vmSignCode_len] at r
  exact (Fold91.split_code r).1
theorem codeAt_trampSelect (h : p.Fits) : CodeAt p.image 0x17fc#64 trampSelect := by
  have r := (Fold91.split_code (p.codeAt_vmSlot h)).2
  rw [Fold91.next, SignVm.vmSignCode_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, SignVmPrep.sEmitCode_length] at r2
  exact (Fold91.split_code r2).1
theorem codeAt_trampRelease (h : p.Fits) : CodeAt p.image 0x1808#64 trampRelease := by
  have r := (Fold91.split_code (p.codeAt_vmSlot h)).2
  rw [Fold91.next, SignVm.vmSignCode_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, SignVmPrep.sEmitCode_length] at r2
  have r3 := (Fold91.split_code r2).2
  exact (Fold91.split_code r3).1
theorem codeAt_trampReread (h : p.Fits) : CodeAt p.image 0x1814#64 trampReread := by
  have r := (Fold91.split_code (p.codeAt_vmSlot h)).2
  rw [Fold91.next, SignVm.vmSignCode_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, SignVmPrep.sEmitCode_length] at r2
  have r3 := (Fold91.split_code r2).2
  have r4 := (Fold91.split_code r3).2
  exact (Fold91.split_code r4).1
theorem codeAt_hole1 (h : p.Fits) : CodeAt p.image 0x19dc#64 hole1Vm := by
  have hpl := p.patch_lens h
  refine ⟨by decide, by decide, by rw [hole1Vm_len]; decide, ?_⟩
  change hole1Vm <+: (patchCodeVm p.runtime.code).drop 631
  have hp2 := put_at (i := 631) (vs := hole1Vm) (by rw [hpl.2.1]; decide)
  have hp3 := put_prefix hp2 (i := 996) (vs := hole2Vm) (by rw [hole1Vm_len]; decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Vm) (by rw [hole1Vm_len]; decide)
theorem codeAt_core (h : p.Fits) : CodeAt p.image SignCore.corePC SignCore.core :=
  (Fold91.split_code (p.codeAt_hole1 h)).1
theorem codeAt_searchHitVm (h : p.Fits) : CodeAt p.image 0x1ac4#64 searchHitVm := by
  have r1 := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, SignCore.core_len] at r1
  exact (Fold91.split_code r1).1
theorem codeAt_searchHitCode (h : p.Fits) : CodeAt p.image 0x1ac4#64 searchHitCode :=
  (Fold91.split_code (p.codeAt_searchHitVm h)).1
theorem codeAt_trampTwins (h : p.Fits) : CodeAt p.image 0x1af8#64 trampTwins :=
  (Fold91.split_code (p.codeAt_searchHitVm h)).2
theorem codeAt_genPreSplit (h : p.Fits) :
    CodeAt p.image 0x1b40#64 (NttGen.genPreSplit ++ [genExitJump]) := by
  have r1 := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, SignCore.core_len] at r1
  have r2 := (Fold91.split_code r1).2
  have r3 := (Fold91.split_code r2).2
  simp only [Fold91.next, List.length_replicate] at r3
  have hpc : (6620#64 : Word) + BitVec.ofNat 64 (4 * 58) +
      BitVec.ofNat 64 (4 * searchHitVm.length) + BitVec.ofNat 64 (4 * 15) = 0x1b40#64 := by decide
  exact hpc ▸ r3
theorem codeAt_hole2 (h : p.Fits) : CodeAt p.image 0x1f90#64 hole2Vm := by
  have hpl := p.patch_lens h
  refine ⟨by decide, by decide, by rw [hole2Vm_len]; decide, ?_⟩
  change hole2Vm <+: (patchCodeVm p.runtime.code).drop 996
  have hp3 := put_at (i := 996) (vs := hole2Vm) (by rw [hpl.2.2.1]; decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Vm) (by rw [hole2Vm_len]; decide)
theorem codeAt_genPost (h : p.Fits) : CodeAt p.image 0x1f90#64 NttGen.genPost :=
  (Fold91.split_code (p.codeAt_hole2 h)).1
theorem codeAt_bootTailVm (h : p.Fits) : CodeAt p.image 0x20c4#64 bootTailVm :=
  (Fold91.split_code (p.codeAt_hole2 h)).2
theorem codeAt_hole3 (h : p.Fits) : CodeAt p.image 0x24e0#64 hole3Vm := by
  have hpl := p.patch_lens h
  refine ⟨by decide, by decide, by rw [hole3Vm_len]; decide, ?_⟩
  change hole3Vm <+: (patchCodeVm p.runtime.code).drop 1336
  exact put_at (i := 1336) (vs := hole3Vm) (by rw [hpl.2.2.2.1]; decide)
theorem codeAt_signEntry (h : p.Fits) : CodeAt p.image SignCore.entryPC SignCore.entry :=
  (Fold91.split_code (p.codeAt_hole3 h)).1
theorem codeAt_clip (h : p.Fits) : CodeAt p.image SignCore.clipPC SignCore.clipCode := by
  have r1 := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next, SignCore.entry_len] at r1
  have r2 := (Fold91.split_code r1).2
  simp only [Fold91.next, List.length_replicate] at r2
  have hpc : (9440#64 : Word) + BitVec.ofNat 64 (4 * 41) + BitVec.ofNat 64 (4 * 11) = SignCore.clipPC := by decide
  exact hpc ▸ r2
theorem codeAt_nttCore (h : p.Fits) : CodeAt p.image 0x1004#64 Ntt.code := by
  have hc : CodeAt p.runtime 0x1004#64 Ntt.code := by
    rw [p.image_eq]
    exact (Link.linked (conversions p.body) (p.extra ++ Lower.books) (p.data_fit h).1 (p.data_fit h).2).1
  exact p.lift_at hc (by decide)
theorem codeAt_batch (h : p.Fits) (hlen : p.batch.length = 52) : CodeAt p.image 0x1c48#64 p.batch := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq, convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap; omega
  have hm : (fallbackMid p.scan p.batch).length = 207 :=
    fallback_length p.scan p.batch h.space
  have hscan : p.scan.length = 1 := by have := h.space; omega
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x2980006f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hc : CodeAt p.runtime 0x1c48#64 p.batch := by
    rw [p.image_eq]
    have hfb := (Link.fallback_code Sr.UO.offerPre post (p.extra ++ Lower.books) p.scan p.batch h.space (by
      have hw := wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm
      change p.body.length = _ at hw; omega)).2.2.2.2.1
    have hpc : Link.fallbackRoot Sr.UO.offerPre p.scan + 268#64 = 0x1c48#64 := by
      simp only [Link.fallbackRoot, Link.fallbackScan, Link.fallbackSort, Link.wotsBase, hscan]; decide
    rwa [hpc] at hfb
  exact p.lift_at hc (by rw [hlen]; decide)
theorem lift_retry (h : p.Fits) (u : Sr.UO.Retry.Linked p.runtime True) :
    Sr.UO.Retry.Linked p.image :=
  ⟨⟨⟨p.lift_at u.offers.1.init (by decide), p.lift_at u.offers.1.offer (by decide),
     p.lift_at u.offers.1.word (by decide),
     ⟨p.codeAt_clip h, p.codeAt_core h, p.codeAt_signEntry h⟩,
     ⟨p.lift_at u.offers.1.unrank.divmod_128_64 (by decide),
      p.lift_at u.offers.1.unrank.unrank_wots (by decide),
      p.lift_at u.offers.1.unrank.unrank_half (by decide)⟩⟩,
    p.lift_at u.offers.2 (by decide)⟩,
   p.lift_at u.walk (by decide), p.lift_at u.start (by decide), p.lift_at u.stop (by decide),
   p.lift_at u.hit (by decide), p.lift_at u.again (by decide), p.lift_at u.won (by decide),
   p.lift_at u.lost (by decide),
   fun s => ⟨fun hp => p.lift_step1 ((u.jumps s).1 hp) (by rw [hp]; decide),
             fun hp => p.lift_step1 ((u.jumps s).2 hp) (by rw [hp]; decide)⟩⟩
theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime 0x2ed8 True) : Lower.At p.image :=
  ⟨⟨⟨fun l => p.lift_at (u.folds.fold l) (by fin_cases l <;> decide),
     fun l => p.lift_at (u.folds.ret l) (by fin_cases l <;> decide),
     p.lift_at u.folds.bank (by decide), p.lift_hi u.folds.hole (by decide)⟩,
    p.lift_hi u.folds.flush (by decide), p.lift_hi u.folds.done (by decide)⟩,
   ⟨⟨p.lift_at u.search.enter (by decide), p.lift_at u.search.body (by decide),
     p.lift_hi u.search.sort (by decide)⟩,
    p.lift_retry h u.search.retry,
    p.lift_at u.search.clear (by decide), p.lift_at u.search.setup (by decide)⟩,
   p.lift_hi u.init (by decide), p.lift_hi u.call (by decide), p.lift_hi u.cache (by decide),
   p.lift_hi u.args (by decide), p.lift_hi u.top (by decide), p.lift_hi u.walk (by decide),
   p.lift_hi u.miss (by decide)⟩
theorem lift_guard (u : Sr.UO.Guard.Blocks p.runtime) : Sr.UO.Guard.Blocks p.image :=
  ⟨⟨p.lift_at u.loop (by decide), p.lift_at u.reduce (by decide)⟩,
   p.lift_at u.merge (by decide), p.lift_at u.setup (by decide)⟩
structure LinkAt (im : Image) : Prop where
  lower : Lower.At im
  route : CodeAt im 0x3480 p.tail
  failAt : CodeAt im outPC [p.fail]
  winAt : CodeAt im 0x26d0 [p.win]
  guard : Sr.UO.Guard.Blocks im
  pick : CodeAt im 0x2414 Sr.UO.Guard.pickCode
theorem link (h : p.Fits) : p.LinkAt p.image := by
  have hl : p.tail.length < 10000 := by rw [p.tail_len h]; decide
  have hr : p.runtime = Lower.image p.scan p.batch bootJump p.fail p.win p.tail Mid.Pack.pool := by
    unfold runtime; rw [h.concrete]
  obtain ⟨l, _, g, pk, _, fl, wn, rt, _, _⟩ :=
    Lower.installed p.scan p.batch bootJump p.fail p.win p.tail h.space hl
  rw [← hr] at l g pk fl wn rt
  exact ⟨p.lift_lower h (l trivial), p.lift_hi rt (by decide),
    p.lift_at fl (by simp only [List.length_cons, List.length_nil]; decide),
    p.lift_hi wn (by decide), p.lift_guard g, p.lift_at pk (by decide)⟩
theorem guard_blocks (h : p.Fits) :
    Sr.UO.Guard.Blocks p.image ∧ CodeAt p.image 0x2414 Sr.UO.Guard.pickCode :=
  ⟨(p.link h).guard, (p.link h).pick⟩
theorem layout (h : p.Fits) : Keygen.Table (dataBase p.runtime) ∧
    dataBase p.runtime + p.runtime.data.length = MEMORY_BYTES := by
  rw [p.image_eq]
  exact data_layout _ _ (p.data_fit h).1 (p.data_fit h).2
variable {s t : MachineState}
theorem data_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Ntt.data (dataBase p.runtime) s ∧ Survive.RodataAt s ∧
    ∀ l, DataAt (Setup.book l) (Lower.addr l) s :=
  ⟨ntt_data p.body (p.extra ++ Lower.books) d,
   loaded_ro (p.extra ++ Lower.books) p.body (p.data_fit h).1 (p.data_fit h).2 d,
   Lower.loaded (extra := p.extra) h.small h.align (body := p.body) d⟩
theorem extra_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt p.extra 0xfe9cc0 s := by
  rw [p.base_addr h] at d
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) 0xfd7940 s at d
  rw [List.append_assoc, List.append_assoc p.extra] at d
  have h0 := (DpBoot.split_data (b := 0xfe9cc0) d
    (by rw [List.length_append, Ntt.data_length, List.length_replicate])
    (by rw [List.length_append, Ntt.data_length, List.length_replicate])).2
  rw [List.append_assoc] at h0
  exact (DpBoot.split_data (b := 0xff2970) h0 (by rw [h.stored]) (by rw [h.stored])).1
theorem table_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Mid.dataBytes Mid.bookBase s ∧ DataAt WDp.Dual.tables WDp.Dual.metaBase s ∧
    Mid.Gate.ConstAt s ∧ Mid.Clip.Loaded s := by
  have a := p.extra_at h d
  rw [h.concrete] at a
  exact Mid.Pack.data_slices a
open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)
theorem read_initial {im : Image} (above : 0x100000 ≤ dataBase im)
    (sz : dataBase im + im.data.length = MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im) :
    let s := initialState sub .sign (sk, msg)
    s.pc = 0x1000 ∧ s.getReg .x2 = w (dataBase im) ∧
      DataAt im.data (dataBase im) s ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 ∧
      (∀ i < 4, s.getMem (w (8 * i)) = sk.extractLsb' (64 * i) 64) ∧
      (∀ i < 4, s.getMem (w (48 + 8 * i)) = msg.extractLsb' (64 * i) 64) := by
  let base := dataBase im
  let a := dataSt base im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk, msg) = c.setReg .x2 (w base) := by
    simp only [initialState, code, inputBuffers, lay, List.foldl_cons, List.foldl_nil]; rfl
  have bound : base + im.data.length = 2 ^ 24 := sz
  change 0x100000 ≤ base at above
  have keep (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : c.getMem q = b.getMem q :=
    load_ne b 48 32 _ q (len_bytes msg) (by decide) hq
  dsimp only; rw [init]
  refine ⟨?_, MachineState.getReg_setReg_eq (by decide), ?_,
    (keep 16 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk)),
    (keep 24 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)), ?_, ?_⟩
  · simp only [c, b, a, dataSt, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (w (base + 8 * j)).toNat := by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact (keep _ (.inr hi)).trans ((load_ne a 0 32 _ _ (len_bytes sk) (by decide)
      (Or.inr (by omega))).trans (load_word im.data j base initialMachine (by omega) hj))
  · intro i hi
    have k := keep (w (8 * i)) (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact k.trans (by simpa only [Nat.zero_add] using load_bytes a 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes b 48 msg rfl (by decide) i (by omega)
theorem read_initial_zero {im : Image} (_above : 0x100000 ≤ dataBase im)
    (sz : dataBase im + im.data.length = MEMORY_BYTES) (sub : Submission) (sk : SecretKey)
    (msg : Message) (lay : sub.layout = layout69) (code : sub.image .sign = im)
    {a : Word} (hlo : 80 ≤ a.toNat) (hhi : a.toNat < dataBase im) :
    (initialState sub .sign (sk, msg)).getMem a = 0#64 := by
  let base := dataBase im
  let x := dataSt base im.data
  let y := x.writeBytesAsWords (w 0) (bytes sk)
  let z := y.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk, msg) = z.setReg .x2 (w base) := by
    simp only [initialState, code, inputBuffers, lay, List.foldl_cons, List.foldl_nil]; rfl
  have bound : base + im.data.length = 2 ^ 24 := sz
  rw [init, MachineState.getMem_setReg]
  rw [load_ne y 48 32 _ a (len_bytes msg) (by decide) (.inr hlo)]
  rw [load_ne x 0 32 _ a (len_bytes sk) (by decide) (.inr (by omega))]
  rw [load_ne initialMachine base im.data.length im.data a rfl (by omega) (.inl hhi)]
  rfl
theorem read_initial_reg0 {im : Image} (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im)
    {r : Reg} (hr : r ≠ .x2) :
    (initialState sub .sign (sk, msg)).getReg r = 0#64 := by
  have hwb : ∀ (st : MachineState) (b : Word) (bs : List Byte), (st.writeBytesAsWords b bs).getReg r = st.getReg r := by
    intro st b bs
    induction bs using WellFounded.induction (measure List.length).wf generalizing st b with
    | h bs ih =>
      cases bs with
      | nil => simp [MachineState.writeBytesAsWords]
      | cons b' bs' =>
        rw [MachineState.writeBytesAsWords]
        rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]; rfl
  let base := dataBase im
  let x := dataSt base im.data
  let y := x.writeBytesAsWords (w 0) (bytes sk)
  let z := y.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk, msg) = z.setReg .x2 (w base) := by
    simp only [initialState, code, inputBuffers, lay, List.foldl_cons, List.foldl_nil]; rfl
  rw [init, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hwb, hwb]
  dsimp only [x, dataSt]; rw [hwb]; cases r <;> rfl
shrincs_block bootTailVmBlk   := symRun {} bootTailVm   0x20c4#64 6
shrincs_block trampSelectBlk  := symRun {} trampSelect  0x17fc#64 3
shrincs_block trampReleaseBlk := symRun {} trampRelease 0x1808#64 3
shrincs_block trampRereadBlk  := symRun {} trampReread  0x1814#64 3
shrincs_block trampTwinsBlk   := symRun {} trampTwins   0x1af8#64 3
theorem bootTailVm_run (h : p.Fits) (hp : s.pc = 0x20c4#64) :
    ∃ t, Steps p.image s 6 6 t ∧ t.pc = SignVm.PC_VM_ENTER_AT ∧
      t.getReg .x3 = s.getReg .x2 ∧ t.getReg .x2 = 0xfa0000#64 ∧
      t.getReg .x18 = 0#64 ∧ t.getReg .x5 = 0x3938#64 ∧ ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound bootTailVmBlk (p.codeAt_bootTailVm h) s hp trivial,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem trampSelect_run (h : p.Fits) (hp : s.pc = 0x17fc#64) :
    ∃ t, Steps p.image s 3 3 t ∧ t.pc = SignVm.PC_VM_ENTER_AT ∧ t.getReg .x5 = 0x3488#64 ∧
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound trampSelectBlk (p.codeAt_trampSelect h) s hp trivial, rfl, rfl,
    fun r _ _ h5 => by cases r <;> first | exact absurd rfl h5 | rfl, fun _ => rfl⟩
theorem trampRelease_run (h : p.Fits) (hp : s.pc = 0x1808#64) :
    ∃ t, Steps p.image s 3 3 t ∧ t.pc = SignVm.PC_VM_ENTER_AT ∧ t.getReg .x5 = 0x43ac#64 ∧
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound trampReleaseBlk (p.codeAt_trampRelease h) s hp trivial, rfl, rfl,
    fun r _ _ h5 => by cases r <;> first | exact absurd rfl h5 | rfl, fun _ => rfl⟩
theorem trampReread_run (h : p.Fits) (hp : s.pc = 0x1814#64) :
    ∃ t, Steps p.image s 3 3 t ∧ t.pc = SignVm.PC_VM_ENTER_AT ∧ t.getReg .x5 = 0x6694#64 ∧
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound trampRereadBlk (p.codeAt_trampReread h) s hp trivial, rfl, rfl,
    fun r _ _ h5 => by cases r <;> first | exact absurd rfl h5 | rfl, fun _ => rfl⟩
theorem trampTwins_run (h : p.Fits) (hp : s.pc = 0x1af8#64) :
    ∃ t, Steps p.image s 3 3 t ∧ t.pc = SignVm.PC_VM_ENTER_AT ∧ t.getReg .x5 = 0x23f4#64 ∧
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound trampTwinsBlk (p.codeAt_trampTwins h) s hp trivial, rfl, rfl,
    fun r _ _ h5 => by cases r <;> first | exact absurd rfl h5 | rfl, fun _ => rfl⟩
abbrev preStepsVm : Nat := 35000000
abbrev preCyclesVm : Nat := 35000000
abbrev generated : Nat × Nat := (0xfa4000, 0x1000000)
def Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop :=
  DataAt p.runtime.data (dataBase p.runtime) s ∧
  (∀ i < 4, s.getMem (w (8 * i)) = sk.extractLsb' (64 * i) 64) ∧
  (∀ i < 4, s.getMem (w (48 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
  SignVmBoot.VmAndRoute s
theorem inputs_keep_vm (h : p.Fits) {sk : SecretKey} {msg : Message} (a : p.Inputs s sk msg)
    (hsaved : SignVm.VmState t)
    (fr : MemEqOutside ((SFit.treeFrame 3 false ++ [(SignVmSafe.VM_LO, SignVmSafe.VM_HI)]) ++ Lower.searchFrameVm) s t) :
    p.Inputs t sk msg := by
  have bound : dataBase p.runtime + p.runtime.data.length = 2 ^ 24 := (p.layout h).2
  have base : dataBase p.runtime = 0xfd7940 := p.base_addr h
  have hrt : RouteTabAt t := fun f => by
    have hf := f.isLt
    refine ⟨fun j hj => (fr _ ?_).trans ((a.2.2.2.route f).1 j hj),
      (fr _ ?_).trans (a.2.2.2.route f).2⟩
    all_goals
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [SFit.treeFrame, Lower.searchFrameVm, SignVmSafe.VM_LO, SignVmSafe.VM_HI,
        show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega
  refine ⟨fun i hi => (fr _ ?_).trans (a.1 i hi), fun i hi => (fr _ ?_).trans (a.2.1 i hi),
    fun i hi => (fr _ ?_).trans (a.2.2.1 i hi), ⟨hsaved, hrt⟩⟩
  all_goals
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame, Lower.searchFrameVm, SignVmSafe.VM_LO, SignVmSafe.VM_HI,
      show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega
private theorem pre_match :
    Lz.bytesMatch ((Lower.books ++ fTables) ++ offerBytes) BootPack.signPreNat 0 = true := by
  decide +kernel
theorem boot_and_gen_vm (h : p.Fits) {sub : Submission}
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk, msg)
    ∃ a m y, Steps p.image s m y a ∧ m ≤ preStepsVm ∧ y ≤ preCyclesVm ∧
      a.pc = SignVm.PC_VM_ENTER_AT ∧ a.getReg .x5 = 0x3938#64 ∧
      a.getReg .x3 = w (dataBase p.runtime) ∧ a.getReg .x2 = 0xfa0000#64 ∧
      a.getReg .x18 = 0#64 ∧ p.Inputs a sk msg ∧ MemEqOutside [generated] s a := by
  have hbd := SignVm.vmData_bounds
  have habove : 0x100000 ≤ dataBase p.image := by rw [p.image_base h]; decide
  have hsz : dataBase p.image + p.image.data.length = MEMORY_BYTES := by
    rw [p.image_base h, (p.image_lengths h).2, SignVm.vmSignData_len]; decide
  obtain ⟨hp, hsp, d, _, _, key, message⟩ := read_initial habove hsz sub sk msg lay code
  let s := initialState sub .sign (sk, msg)
  have hsp' : s.getReg .x2 = BitVec.ofNat 64 SignVm.VM_DATA_BASE := by
    rw [p.image_base h] at hsp; exact hsp
  have hreg0 : ∀ r : Reg, r ≠ .x2 → s.getReg r = 0#64 := fun _ hr =>
    read_initial_reg0 sub sk msg lay code hr
  have hdata_eq : p.image.data = SignVm.vmSignData := by unfold Parts.image; rfl
  have hd : DataAt SignVm.vmSignData SignVm.VM_DATA_BASE s := by
    rw [p.image_base h, hdata_eq] at d; exact d
  have hzero : ∀ a : Word, SignVmSafe.VM_LO ≤ a.toNat → a.toNat < SignVm.VM_DATA_BASE → s.getMem a = 0#64 :=
    fun a hlo hhi => read_initial_zero habove hsz sub sk msg lay code (by unfold SignVmSafe.VM_LO at hlo; omega)
      (by rw [p.image_base h]; exact hhi)
  have hpre_len : ((Lower.books ++ fTables) ++ offerBytes).length = 4896 := by
    simp only [List.length_append, Lower.books_length, fTables_length, show offerBytes.length = 32 from rfl]
  obtain ⟨u1, m1, y1, hm1, hy1, hr1, hu1_pc, hu1_sp, hu1_pad, hu1_suf, hu1_vm, hu1_m⟩ :=
    SignVmBoot.signBoot_vm (p.codeAt_entry h) (p.codeAt_vmSignCode h) hpre_len pre_match hp hsp' hreg0 hd hzero
  have hsuf_eq : (PairedDisk.pool ++ ((Lower.books ++ fTables) ++ offerBytes)) ++ verifyData = p.suffix := by
    rw [Survive.pool_shared, ← h.concrete]
    simp only [Parts.suffix, List.append_assoc]
  rw [hsuf_eq] at hu1_suf
  have hsplit : NttGen.SplitAt p.image 0x1b40#64 0x1f90#64 genExitJump :=
    NttGen.SplitAt.of_split (p.codeAt_genPreSplit h) (p.codeAt_genPost h)
  obtain ⟨u2, m2, hr2, hm2, hu2_pc, hu2_sp, _, _, hu2_ntt, hu2_m⟩ :=
    NttGen.gen_run_split hsplit (exitPC := 0x20c4#64) (d := 0x49c#21) rfl (by decide) 0xfd7940 (by decide) (by decide) u1 hu1_pc hu1_sp
  obtain ⟨a, ua, ap, ar, stack, x18, ax5, am⟩ := p.bootTailVm_run h hu2_pc
  have hgen : MemEqOutside [generated] s a := by
    intro q hq
    simp only [generated, List.forall_mem_singleton] at hq
    exact (am q).trans ((hu2_m q (by simp; omega)).trans (hu1_m q (by simp [SignVmSafe.VM_LO, MEMORY_BYTES]; omega)))
  have hmem_low : ∀ q : Word, q.toNat < 80 → a.getMem q = s.getMem q := fun q hq =>
    hgen q (by simp [generated]; omega)
  have hu2_pad : u2.getMem (w 0xfe9cb8) = 0#64 :=
    (hu2_m (w 0xfe9cb8) (by simp)).trans hu1_pad
  have hu2_zeros : DataAt (List.replicate 8 (0 : Byte)) 0xfe9cb8 u2 := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have h0w : bytesToWordLE ((List.replicate 8 (0 : Byte)).drop (8 * 0) |>.take 8) = 0#64 := by decide
    rw [h0w]; exact hu2_pad
  have hu2_suf : DataAt p.suffix 0xfe9cc0 u2 := fun i hi => by
    have hlen : p.suffix.length = 90944 := (p.lengths h).2.2
    exact (hu2_m (w (0xfe9cc0 + 8 * i)) (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans (hu1_suf i hi)
  have hu2_data : DataAt ((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ p.suffix) 0xfd7940 u2 :=
    NttBoot.joinData (NttBoot.joinData hu2_ntt hu2_zeros (by rw [Ntt.data_length]) (by rw [Ntt.data_length]))
      hu2_suf (by rw [List.length_append, Ntt.data_length, List.length_replicate])
      (by rw [List.length_append, Ntt.data_length, List.length_replicate])
  have hrdata : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]; rfl
  have data : DataAt p.runtime.data (dataBase p.runtime) a := by
    rw [p.base_addr h, hrdata]
    exact fun i hi => (am _).trans (hu2_data i hi)
  have hvm_a : SignVmBoot.VmAndRoute a :=
    ⟨⟨fun idx hi => by
        have hlt : idx < SignVm.N_UOPS := by rw [SignVm.signUops64_len] at hi; exact hi
        refine (am _).trans ((hu2_m _ ?_).trans (hu1_vm.vm.1 idx hi))
        simp only [SignVm.VM_UOPS, SignVm.N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat,
          List.forall_mem_singleton] at hlt ⊢; omega,
      (am _).trans ((hu2_m _ (by simp only [SignVm.VM_REGS, List.forall_mem_singleton]; decide)).trans hu1_vm.vm.2)⟩,
     fun f => by
       have hf := f.isLt
       refine ⟨fun j hj => (am _).trans ((hu2_m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans ((hu1_vm.route f).1 j hj)),
         (am _).trans ((hu2_m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans (hu1_vm.route f).2)⟩⟩
  have hgs : NttGen.genSteps ≤ 18700000 := by decide
  refine ⟨a, m1 + m2 + 6, y1 + (m2 + 3) + 6, (hr1.trans hr2).trans ua,
    by unfold preStepsVm; omega, by unfold preCyclesVm; omega, ap, ax5,
    by rw [ar, hu2_sp, p.base_addr h], stack, x18,
    ⟨data,
     fun i ii => (hmem_low _ (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (key i ii),
     fun i ii => (hmem_low _ (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (message i ii),
     hvm_a⟩, hgen⟩
end Parts
end ShrincsGolfCandidate.S2769.Machine.Survive.Starts
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Packed Retry
open Retry.Lower (W)
open ShrincsGolfCandidate.S2795.Machine.Specs
theorem search_data {im : Image} {s t : MachineState} {d : WalkPlan} {F : Nat}
    (hi : F + 144 ≤ 0xfa0000) (lo : 0xfa0000 ≤ dataBase im)
    (bound : dataBase im + im.data.length = MEMORY_BYTES)
    (data : DataAt im.data (dataBase im) s) (fr : MemEqOutside (Lower.frame d F) s t) :
    DataAt im.data (dataBase im) t := by
  intro i hi'
  refine (fr _ ?_).trans (data i hi')
  unfold MEMORY_BYTES at bound
  rw [bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨_, width, lim, _, last⟩ := d.bounds
  simp [Lower.frame, UB, rootRange, Twins.ranges, Twins.cell, stateAddr]
  omega
end ShrincsGolfCandidate.S2769.Machine.Sr.UO
