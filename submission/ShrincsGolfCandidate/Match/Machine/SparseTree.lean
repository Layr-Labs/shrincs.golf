-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-18 by Kasimir. Link the clipped signer offer and preserve its static table frame.
-- Modified 2026-12-17. Use PiHiker's shared conversion and call sites from PR 1002 and supply the relocated fold code to PR 1008 startup.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 6,760 words (RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a) appended) with the 2,400-byte stored segment at 0xfff6a0.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 6,732 words (the loop of PR 996's generator appended) with the 3,024-byte stored segment at 0xfff430.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, packed data): the signer starts from the packed data segment (5,040 bytes at 0xffec50); sizes, data base and the zero gap below it.
-- Modified 2026-12-16 (Yukon, two unpack passes): the packed data segment is 4,384 bytes at 0xffeee0; sizes, data base and the zero gap from the table base.
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.DpLink
import ShrincsGolfCandidate.Match.Machine.BootPack
import ShrincsGolfCandidate.Match.Machine.NttLoaded
import ShrincsGolfCandidate.Match.Machine.NttRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
set_option debug.skipKernelTC true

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
set_option maxRecDepth 8000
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

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
structure Table (ro : Nat) : Prop where
  aligned : ro % 8 = 0
  above : 0x100000 ≤ ro
  bound : ro+74616 ≤ MEMORY_BYTES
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
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
abbrev pc (l : Fin 4) (off : Nat := 0) := w (0x37ac+60*l.val+off)
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) := if j = cosets l then pc l 56 else pc l 28
def resetCode : List (BitVec 32) := [0x00018413#32,0x00000393#32]
shrincs_block resetBlock := symRun {} resetCode 0x1000#64 2
def launch (l : Fin 4) : List (BitVec 32) :=
  ![[0x00000437#32,0x00140413#32,0x09a00993#32,0xc29fd0ef#32],
    [0x00001437#32,0x00140413#32,0x13b00993#32,0xbedfd0ef#32],
    [0x00002437#32,0x00140413#32,0x08d00993#32,0xbb1fd0ef#32],
    [0x00003437#32,0x00140413#32,0x0a600993#32,0xb75fd0ef#32]] l
shrincs_block launch0 := symRun {} (launch 0) 0x000037ac#64 4
shrincs_block launch1 := symRun {} (launch 1) 0x000037e8#64 4
shrincs_block launch2 := symRun {} (launch 2) 0x00003824#64 4
shrincs_block launch3 := symRun {} (launch 3) 0x00003860#64 4
def convert (l : Fin 4) : List (BitVec 32) :=
  ![[0xc89fd0ef#32],
    [0xc5dfd0ef#32],
    [0xc31fd0ef#32],
    [0xc05fd0ef#32]] l
shrincs_block convert0 := symRun {} (convert 0) 0x000037bc#64 1
shrincs_block convert1 := symRun {} (convert 1) 0x000037f8#64 1
shrincs_block convert2 := symRun {} (convert 2) 0x00003834#64 1
shrincs_block convert3 := symRun {} (convert 3) 0x00003870#64 1
def args (l : Fin 4) : List (BitVec 32) :=
  ![[0x20000513#32,0x13200593#32,0x0cc000ef#32],
    [0x40000513#32,0x27300593#32,0x090000ef#32],
    [0x20000513#32,0x11800593#32,0x054000ef#32],
    [0x20000513#32,0x14900593#32,0x018000ef#32]] l
shrincs_block args0 := symRun {} (args 0) 0x000037c8#64 3
shrincs_block args1 := symRun {} (args 1) 0x00003804#64 3
shrincs_block args2 := symRun {} (args 2) 0x00003840#64 3
shrincs_block args3 := symRun {} (args 3) 0x0000387c#64 3
def front : List (BitVec 32) := [0x00038613#32,0x000066b7#32,0xe5868693#32,0x00d406b3#32,0xf58fd06f#32]
shrincs_block frontBlock := symRun {} front 0x0000389c#64 5
def cursors (l : Fin 4) : List (BitVec 32) :=
  ![[0x00003e37#32,0x0d8000ef#32],
    [0x00006e37#32,0x09c000ef#32],
    [0x00003e37#32,0x060000ef#32],
    [0x00003e37#32,0x024000ef#32]] l
shrincs_block cursors0 := symRun {} (cursors 0) 0x000037d4#64 2
shrincs_block cursors1 := symRun {} (cursors 1) 0x00003810#64 2
shrincs_block cursors2 := symRun {} (cursors 2) 0x0000384c#64 2
shrincs_block cursors3 := symRun {} (cursors 3) 0x00003888#64 2
def scatHead : List (BitVec 32) := [0x00048337#32,0x01c302b3#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32]
shrincs_block scatHeadBlock := symRun {} scatHead 0x000038b0#64 5
def scatTail : List (BitVec 32) := [0x00138393#32,0x00008067#32]
shrincs_block scatStep := symRun {} (scatTail.take 1) 0x000038e8#64 1
def advance (l : Fin 4) : List (BitVec 32) :=
  ![[0x01500293#32,0xfe5394e3#32],
    [0x01600293#32,0xfe5394e3#32],
    [0x01500293#32,0xfe5394e3#32],
    [0x01200293#32,0xfe5394e3#32]] l
shrincs_block advance0 := symRun {} (advance 0) 0x000037dc#64 2
shrincs_block advance1 := symRun {} (advance 1) 0x00003818#64 2
shrincs_block advance2 := symRun {} (advance 2) 0x00003854#64 2
shrincs_block advance3 := symRun {} (advance 3) 0x00003890#64 2
abbrev finishTop := 0x829ff06f#32
def block (l : Fin 4) :=
  launch l ++ (convert l ++ (resetCode ++ (args l ++ (cursors l ++ advance l))))
def shared : List (BitVec 32) := front ++ (scatHead ++ (TreeT.Scatter.code ++ scatTail))
structure Placed (im : Image) (l : Fin 4) : Prop where
  core : CodeAt im 0x1004 Ntt.code
  prf : CodeAt im coefPrfEntry TreeField.prfCode
  ret : CodeAt im (coefPrfEntry+92) [0x00008067#32]
  conv : CodeAt im (coefConvertEntry l) (TreeField.shortHead l)
  fixed : CodeAt im 0x1484 TreeField.shortInit
  sharedDigit : CodeAt im 0x149c TreeField.conversionDigitCode
  back : CodeAt im 0x1568 [0x00008067#32]
  start : CodeAt im (pc l) (launch l)
  call : CodeAt im (pc l 16) (convert l)
  reset : CodeAt im (pc l 20) resetCode
  arg : CodeAt im (pc l 28) (args l)
  copy : CodeAt im (pc l 40) (cursors l)
  next : CodeAt im (pc l 48) (advance l)
  front : CodeAt im 0x389c front
  head : CodeAt im 0x38b0 scatHead
  move : CodeAt im 0x38c4 TreeT.Scatter.code
  tail : CodeAt im 0x38e8 scatTail
variable {im : Image} {l : Fin 4} {s t : MachineState} {j X ro : Nat}
theorem launch_run (hc : Placed im l) (hp : s.pc = pc l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = coefPrfEntry ∧ t.getReg .x1 = pc l 16 ∧
      t.getReg .x8 = TreeField.prfHeader l 0 ∧ t.getReg .x19 = w (TreeField.prfCalls l) ∧
      RegsPreserved [.x1,.x8,.x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_sound launch0 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch1 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch2 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch3 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
theorem convert_call (hc : Placed im l) (hp : s.pc = pc l 16) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = coefConvertEntry l ∧ t.getReg .x1 = pc l 20 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_sound convert0 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert1 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert2 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert3 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
theorem ntt_call (hc : Placed im l) (hp : s.pc = pc l 28)
    (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = pc l 40 ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨a,sa,ap,a1,a10,a11,ar,am⟩ : ∃ a, Steps im s 3 3 a ∧ a.pc = 0x389c ∧ a.getReg .x1 = pc l 40 ∧
      a.getReg .x10 = w (size l) ∧ a.getReg .x11 = w (D l) ∧
      RegsPreserved [.x1,.x10,.x11] s a ∧ ∀ q, a.getMem q = s.getMem q := by
    fin_cases l
    · exact ⟨_,symRun_sound args0 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound args1 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound args2 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound args3 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  have fb := symRun_sound frontBlock hc.front a ap trivial
  have fr : RegsPreserved [.x12,.x13] a (Result.toState frontBlock.res a) := SymState.regsPreserved rfl a _
  have fm : ∀ q, (Result.toState frontBlock.res a).getMem q = a.getMem q := SymState.memEq_of_nil rfl a _
  have x7 : a.getReg .x7 = w j := (ar _ (by decide)).trans idx
  have eq : a.getReg .x8 + w Ntt.twiddleOffset = w (ro+Ntt.twiddleOffset) := by
    rw [(ar _ (by decide)).trans base,w,w,bv_ofNat_add]
  exact ⟨_,sa.trans fb,rfl,(fr _ (by decide)).trans a1,(fr _ (by decide)).trans a10,
    (fr _ (by decide)).trans a11,x7,eq,ar.trans fr (by decide) (by decide),fun q => (fm q).trans (am q)⟩
theorem copy_base (hc : Placed im l) (hp : s.pc = pc l 40) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 7 10 t ∧ t.pc = 0x38c4 ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x5 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧ t.getReg .x1 = pc l 48 ∧
      RegsPreserved [.x1,.x5,.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨a,sa,ap,a1,a28,ar,am⟩ : ∃ a, Steps im s 2 2 a ∧ a.pc = 0x38b0 ∧ a.getReg .x1 = pc l 48 ∧
      a.getReg .x28 = w (24*size l) ∧ RegsPreserved [.x1,.x28] s a ∧ ∀ q, a.getMem q = s.getMem q := by
    fin_cases l
    · exact ⟨_,symRun_sound cursors0 hc.copy s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound cursors1 hc.copy s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound cursors2 hc.copy s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound cursors3 hc.copy s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  have hb := symRun_sound scatHeadBlock hc.head a ap trivial
  have hr : RegsPreserved [.x5,.x6,.x28,.x29] a (Result.toState scatHeadBlock.res a) :=
    SymState.regsPreserved rfl a _
  have hm : ∀ q, (Result.toState scatHeadBlock.res a).getMem q = a.getMem q := SymState.memEq_of_nil rfl a _
  have x7 : a.getReg .x7 = w j := (ar _ (by decide)).trans idx
  refine ⟨_,sa.trans hb,rfl,rfl,?_,?_,(hr _ (by decide)).trans a1,
    ar.trans hr (by decide) (by decide),fun q => (hm q).trans (am q)⟩
  · simp only [Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval]
    rw [a28,w,w]
    fin_cases l <;> rfl
  · simp only [Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval]
    rw [x7,a28,w,w,w]
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1
    unfold dst
    rw [Nat.mul_comm j,Nat.mul_assoc,Nat.add_comm]
theorem next_coset (hc : Placed im l) (hp : s.pc = 0x38e8) (ret : s.getReg .x1 = pc l 48)
    (idx : s.getReg .x7 = w j) (hj : j < cosets l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      RegsPreserved [.x5,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have sa := symRun_sound scatStep (CodeAt.sub hc.tail 0 1 (by decide)) s hp trivial
  have sr : RegsPreserved [.x7] s (Result.toState scatStep.res s) := SymState.regsPreserved rfl s _
  have sm : ∀ q, (Result.toState scatStep.res s).getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  set a := Result.toState scatStep.res s with ha
  have a7 : a.getReg .x7 = w (j+1) := by
    change s.getReg .x7 + 1#64 = _
    rw [idx,w,w,bv_ofNat_add]
  have back := Steps.of_ret hc.tail 1 rfl a rfl
  have a1 : a.getReg .x1 = pc l 48 := (sr _ (by decide)).trans ret
  rw [a1,show pc l 48 &&& ~~~1#64 = pc l 48 by fin_cases l <;> rfl] at back
  set b := a.setPC (pc l 48) with hb
  have atEnd : b.getReg .x7 = w (cosets l) ↔ j+1 = cosets l := by
    change a.getReg .x7 = _ ↔ _
    rw [a7,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  have b7 : b.getReg .x7 = w (j+1) := a7
  have bm : ∀ q, b.getMem q = s.getMem q := sm
  have br : RegsPreserved [.x7] s b := sr
  fin_cases l
  · refine ⟨_,(sa.trans back).trans (symRun_sound advance0 hc.next b rfl trivial),?_,b7,
      br.trans (SymState.regsPreserved (clob := [.x5]) rfl b _) (by decide) (by decide),
      fun q => (SymState.memEq_of_nil rfl b _ q).trans (bm q)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance0.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,(sa.trans back).trans (symRun_sound advance1 hc.next b rfl trivial),?_,b7,
      br.trans (SymState.regsPreserved (clob := [.x5]) rfl b _) (by decide) (by decide),
      fun q => (SymState.memEq_of_nil rfl b _ q).trans (bm q)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance1.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,(sa.trans back).trans (symRun_sound advance2 hc.next b rfl trivial),?_,b7,
      br.trans (SymState.regsPreserved (clob := [.x5]) rfl b _) (by decide) (by decide),
      fun q => (SymState.memEq_of_nil rfl b _ q).trans (bm q)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance2.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,(sa.trans back).trans (symRun_sound advance3 hc.next b rfl trivial),?_,b7,
      br.trans (SymState.regsPreserved (clob := [.x5]) rfl b _) (by decide) (by decide),
      fun q => (SymState.memEq_of_nil rfl b _ q).trans (bm q)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance3.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
abbrev frame : List (Nat × Nat) := [(0x1000,0x1040),(0x40000,0xd4000)]
structure State (l : Fin 4) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  idx : s.getReg .x7 = w j
  base : s.getReg .x8 = w ro
  data : DataAt Ntt.data ro s
  input : ∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s
  starts : StartsAt l X j s
theorem room (hj : j < cosets l) : dst l j + 24*size l ≤ 0xd4000 := by
  have cap : size l * cosets l ≤ 22528 := by fin_cases l <;> decide
  have := Nat.mul_le_mul_left (size l) hj
  rw [Nat.mul_succ] at this
  unfold dst
  omega
private theorem next_starts {u v : MachineState} (hj : j < cosets l)
    (old : StartsAt l X j s)
    (m : ∀ p : Word, 0x50000 ≤ p.toNat → u.getMem p = s.getMem p)
    (cur : ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = ⟨j,hj⟩ →
      NodeAt u (w (ptr (CosetNTT.place x).2)) (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2))
    (f : MemEqOutside [(dst l j,dst l j+24*size l)] u v)
    (copy : ∀ i < size l, Ntt.cell v (w (dst l j+24*i)) = Ntt.cell u (w (ptr i))) :
    StartsAt l X (j+1) v := by
  have limit := room hj
  unfold dst at limit
  have prev : StartsAt l X j u := by
    intro x hx
    have pos : 0 < size l := by fin_cases l <;> decide
    have low : CosetNTT.ix x < size l*j := by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp hx
    have h := old x hx
    unfold NodeAt
    rw [m,m,m] <;> first | exact h | (simp only [bv_ofNat_add,BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  apply StartsAt.append (l := l) (s := u) ⟨j,hj⟩ prev _ cur
  · intro i hi
    change Ntt.cell v (w (0x50000 + 24*(size l*j+i))) = _
    rw [show 0x50000 + 24*(size l*j+i) = dst l j+24*i by unfold dst; omega]
    exact copy i hi
  · intro a ha hb
    change a < dst l j at hb
    apply f
    simp only [List.forall_mem_singleton,dst] at hb ⊢
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
variable {sp : Word}
theorem scatter (hc : Placed im l) (hj : j < cosets l) (hp : s.pc = 0x38c4)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x5 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = 0x38e8 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := TreeT.Scatter.loop hc.move (size l - 1) hp src out
    (by rw [eq]; exact stop) (by decide) (by unfold dst; omega)
    (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
  rw [eq] at run
  exact run
theorem coset_run (hc : Placed im l) (addr : Keygen.Table ro) (hj : j < cosets l)
    (h : State l ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+22)) t ∧
      MemEqOutside frame s t ∧ State l ro X (j+1) sp t := by
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show pc l 40 &&& ~~~1#64 = pc l 40 by fin_cases l <;> rfl] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  obtain ⟨u,bu,up,src,stop,out,u1,ur,um⟩ := copy_base hc bp bj
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  obtain ⟨t,vt,tp,tj,tr,tm⟩ := next_coset hc vp ((vr _ (by decide)).trans u1)
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hj
  have mt : MemEqOutside [(dst l j,dst l j+24*size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have sz := Ntt.Pass.size_bound l
  have dc := (Ntt.Prep.dBound l).1
  have bound := room hj
  have sub : MemEqOutside [(0x44000,0x4e000)] s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    simp only [Ntt.Prep.frame,Ntt.Prep.coef,TreeField.coefBase,Ntt.Pass.slab,ptr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have fr : MemEqOutside frame s t := by
    intro p hp
    refine (mt p ?_).trans (sub p ?_) <;>
      simp only [frame,dst,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢ <;>
      unfold dst at bound <;> omega
  have keep : ∀ r ∈ [Reg.x2,Reg.x8], t.getReg r = s.getReg r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [tr,vr,ur,br,ar] <;> decide
    · obtain rfl := List.mem_singleton.mp hr
      rw [tr,vr,ur,br,ar] <;> decide
  refine ⟨t,_,((((sa.trans ab).trans bu).trans uv).trans vt).of_eq rfl ?_,fr,
    tp,(keep _ (by decide)).trans h.stack,tj,(keep _ (by decide)).trans h.base,?_,?_,?_⟩
  · change 8 + Ntt.transformCycles l j + 10 + 9*size l + 4 = _
    omega
  · apply addr.keep h.data
    intro p hp
    apply fr
    have := addr.above
    simp [frame]; omega
  · intro i
    apply (inp i).keep
    intro hi
    apply Ntt.cell_preserved (by unfold Ntt.Prep.coef TreeField.coefBase MEMORY_BYTES; omega) mt
    simp only [List.forall_mem_singleton,Ntt.Prep.coef,TreeField.coefBase,dst]; omega
  · apply next_starts hj h.starts (u := b) _ cur mt
    · intro i hi
      have c := copied i hi
      simp only [Ntt.cell,tm,um] at c ⊢
      exact c
    · intro p hp
      apply sub
      simp only [List.forall_mem_singleton]; omega
def elapsed (l : Fin 4) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed l n + ((if n = 0 then (![347783,774629,347133,348358] : Fin 4 → Nat) l
      else (![389705,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+22))
theorem cosets_run (hc : Placed im l) (addr : Keygen.Table ro)
    (init : State l ro X 0 sp s) (n : Nat) (hn : n ≤ cosets l) :
    ∃ t k, Steps im s k (elapsed l n) t ∧ MemEqOutside frame s t ∧ State l ro X n sp t := by
  induction n with
  | zero => exact ⟨s,0,Steps.refl _,fun _ _ => rfl,init⟩
  | succ n ih =>
    obtain ⟨u,k,su,um,st⟩ := ih (by omega)
    obtain ⟨t,m,ut,tm,next⟩ := coset_run hc addr hn st
    refine ⟨t,k+m,(su.trans ut).of_eq rfl ?_,fun p hp => (tm p hp).trans (um p hp),next⟩
    rw [Ntt.transform_cycles,elapsed]
theorem reset_run (hc : Placed im l) (hp : s.pc = pc l 20)
    (reg : s.getReg .x3 = w ro) (d : DataAt Ntt.data ro s)
    (coeff : TreeField.CoefficientsAt s 0 (coefsOf (CosetNTT.Clip.D l) X)) :
    ∃ t, Steps im s 2 2 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State l ro X 0 (s.getReg .x2) t := by
  have run := symRun_reloc resetBlock rfl hc.reset s hp trivial
  have mem := SymState.memEq_of_nil (st := resetBlock.res.st) rfl s
    (resetBlock.res.pc.eval s + (pc l 20 - 0x1000#64))
  refine ⟨_,run,mem,?_,rfl,rfl,reg,fun i hi => (mem _).trans (d i hi),?_,StartsAt.empty⟩
  · fin_cases l <;> rfl
  · intro i hi
    rw [if_pos rfl]
    rw [CosetNTT.coefsOf_eq] at coeff
    have h := coeff i (by rw [List.length_ofFn]; exact hi)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at h
    exact h
def afterCost (l : Fin 4) := 1+1+TreeField.conversionCycles l+1+2+elapsed l (cosets l)
/-- Return from the PRF, call the converter, and reload the table independently of sp. -/
theorem convert_cosets (hc : Placed im l) (addr : Keygen.Table ro)
    (hp : s.pc = coefPrfEntry+92) (ra : s.getReg .x1 = pc l 16) (reg : s.getReg .x3 = w ro)
    (d : DataAt Ntt.data ro s) {as : List (BitVec 256)}
    (answers : TreeField.PrfAnswers s 0 as) (len : as.length = TreeField.prfCalls l) :
    ∃ t n, Steps im s n (afterCost l) t ∧ MemEqOutside frame s t ∧
      State l ro (S2795.joinAns as) (cosets l) (s.getReg .x2) t := by
  have r := Steps.of_ret hc.ret 0 rfl s (by simpa using hp)
  rw [ra,show pc l 16 &&& ~~~1#64 = pc l 16 by fin_cases l <;> rfl] at r
  obtain ⟨a,sa,ap,ret,ar,am⟩ := convert_call (s := s.setPC (pc l 16)) hc rfl
  have ans : TreeField.PrfAnswers a 0 as := by
    intro i hi
    have old := answers i hi
    simp only [am]
    exact old
  obtain ⟨b,ab,bp,br,coeff,bm⟩ := ans.convert_shared l hc.conv hc.fixed hc.sharedDigit ap len
  have back := Steps.of_ret hc.back 0 rfl b (by simpa using bp)
  rw [br _ (by decide),ret,show pc l 20 &&& ~~~1#64 = pc l 20 by fin_cases l <;> rfl] at back
  have sub : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase,TreeField.coefBase] at hp ⊢
    omega
  have d' := addr.keep d (t := b) fun p hp => sub p (by
    simp [frame]; have := addr.above; omega)
  have x3 : b.getReg .x3 = w ro := (br _ (by decide)).trans ((ar _ (by decide)).trans reg)
  obtain ⟨u,bu,um,init⟩ := reset_run (s := b.setPC (pc l 20)) hc rfl x3 d' coeff
  have stack : (b.setPC (pc l 20)).getReg .x2 = s.getReg .x2 :=
    (br .x2 (by decide)).trans (ar _ (by decide))
  rw [stack] at init
  obtain ⟨t,n,ut,tm,st⟩ := cosets_run hc addr init _ le_rfl
  exact ⟨t,_,((((r.trans sa).trans ab).trans back).trans bu).trans ut,
    fun p h => (tm p h).trans ((um p).trans (sub p h)),st⟩
private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega
def cycles (l : Fin 4) := 4 + (17 + 135*TreeField.prfCalls l) + afterCost l
theorem prices (l : Fin 4) :
    cycles l = (![17019495,55671948,15518814,17317125] : Fin 4 → Nat) l := by
  rw [cycles,afterCost,TreeField.conversion_cycles]
  fin_cases l <;> rfl
def steps (l : Fin 4) := 4 + (17 + 6*TreeField.prfCalls l) + afterCost l
def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24*c)) (startOf l cs i c)
theorem matrix (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (CosetNTT.Clip.D l) X) s := by
  intro i hi c hc
  apply h.row ⟨i,hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]
theorem starts_run (hc : Placed im l) (addr : Keygen.Table ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (PairedVerify.NewRow.coefsM seed l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a,sa,ap,ra,header,count,ar,am⟩ := launch_run hc hp
  have main := TreeField.prf_run hc.prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := afterCost l) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase] at hp ⊢
    omega
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [frame]; have := addr.above; omega)
  obtain ⟨t,n,bt,tm,st⟩ := convert_cosets hc addr bp ((br _ (by decide)).trans ra)
    ((br _ (by decide)).trans ((ar _ (by decide)).trans base)) data ans len
  rw [totalEq,costEq,csEq]
  exact ⟨n,afterCost l,t,ordinary_bound bt,bt,st.pos.trans (if_pos rfl),
    st.stack.trans ((br _ (by decide)).trans (ar _ (by decide))),
    fun p h => (tm p h).trans (f p h),matrix st.starts,rfl,by simp [ExecCost.add,TreeField.prfCost],
    by simp [ExecCost.add,TreeField.prfCost]⟩
theorem placed (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0)
    (h : CodeAt (convertImage body extra) (pc l) (block l))
    (hs : CodeAt (convertImage body extra) 0x389c shared) :
    Placed (convertImage body extra) l := by
  obtain ⟨start,q⟩ := Fold91.split_code h
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨reset,q⟩ := Fold91.split_code q
  obtain ⟨arg,q⟩ := Fold91.split_code q
  obtain ⟨copy,next⟩ := Fold91.split_code q
  obtain ⟨fr,q⟩ := Fold91.split_code hs
  obtain ⟨hd,q⟩ := Fold91.split_code q
  obtain ⟨mv,tl⟩ := Fold91.split_code q
  refine ⟨(Link.linked (conversions body) extra he ha).1,coefPrf_code (conversions body) extra,
    coefPrf_ret (conversions body) extra,coefConvert_code body extra l,
    coefConvert_init body extra,coefConvert_digits body extra,coefConvert_ret body extra,
    start,?_,?_,?_,?_,?_,fr,hd,mv,tl⟩
  · fin_cases l <;> exact call
  · fin_cases l <;> exact reset
  · fin_cases l <;> exact arg
  · fin_cases l <;> exact copy
  · fin_cases l <;> exact next
theorem data_layout (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0) :
    Keygen.Table (dataBase (convertImage body extra)) ∧
    dataBase (convertImage body extra) + (convertImage body extra).data.length = MEMORY_BYTES := by
  have len : (convertImage body extra).data.length = 74624+extra.length+1728+32+50032 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append,List.length_replicate,Ntt.data_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
    omega
  simp only [dataBase,len,MEMORY_BYTES]
  exact ⟨⟨by omega,by omega,by unfold MEMORY_BYTES; omega⟩,by omega⟩
theorem ntt_data (body : List (BitVec 32)) (extra : List Byte)
    (h : DataAt (convertImage body extra).data ro s) : DataAt Ntt.data ro s := by
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)) ro s at h
  intro i hi
  have len := Ntt.data_length
  have read := h i (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.append_assoc,Machine.drop_take_left (by omega)] at read
  exact read
open Sr.UO.Retry
open Sr.Packed
shrincs_block topJump := symRun {} [finishTop] 0x3898#64 1
theorem top_scatter (hc : Placed im 3) (jump : CodeAt im (pc 3 56) [finishTop])
    (addr : Keygen.Table ro) (d : DataAt Ntt.data ro s)
    (tables : Survive.RodataAt s) (book : DataAt (Setup.book 3) (Lower.addr 3) s)
    (hp : s.pc = pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    Lower.Scatter im s seed (steps 3+1) := by
  refine (starts_run hc addr d hp base 0 tr seed lo hi).then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,st,cyc,blocks,_⟩ _
  have run := symRun_sound topJump jump t pos trivial
  refine ⟨1,1,_,le_rfl,run,rfl,stack,?_,?_,?_,?_,?_,blocks.le⟩
  · intro p out
    apply fr
    simp [SFit.treeFrame,frame] at out ⊢
    omega
  · intro i hi c hc
    have cell := st i hi c hc
    change NodeAt t (w (Fold91.Trace.TopLoop.src i+24*c)) _
    rw [show Fold91.Trace.TopLoop.src i = TreeT.leafSrc 3 i by
      change 0x50000+528*i = 0x50000+24*(i*22); omega]
    exact cell
  · intro i hi
    rw [verifyData_length] at hi
    refine (fr _ ?_).trans (tables i (by rwa [verifyData_length]))
    simp only [frame,RO_FOLD_ODD,bv_ofNat_toNat_of_lt (by omega : 0xff3c90+8*i < 2^64)]
    simp; omega
  · intro i hi
    refine (fr _ ?_).trans (book i hi)
    change 8*i < 864 at hi
    rw [show Lower.addr 3 = 0xff3250 from rfl,bv_ofNat_toNat_of_lt (by omega)]
    simp [frame]; omega
  · change c.cycles + 1 + 62887040 ≤ SFit.fresh 3
    rw [cyc,prices]
    decide
def filler : List (BitVec 32) := [0x00000013#32]
def drivers (exit : Fin 3 → BitVec 32) (moved rest : List (BitVec 32)) :=
  block 0 ++ ([exit 0] ++ (block 1 ++ ([exit 1] ++ (block 2 ++ ([exit 2] ++
    (block 3 ++ ([finishTop] ++ (shared ++ (moved ++ (filler ++ rest))))))))))
def boot : List (BitVec 32) := [0x00010193#32,0x00fa0137#32,0x00000913#32,0xe99ff06f#32]
abbrev bootJump := 0x2ed0106f#32
structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  exit : Fin 3 → BitVec 32
  moved : List (BitVec 32)
  rest : List (BitVec 32)
  extra : List Byte
namespace Parts
variable (p : Parts)
def batchTail := [0x2240006f#32] ++ drivers p.exit p.moved (boot ++ p.rest)
def tail := Lower.route p.stop (Sr.TopE.Select.code 0xf2dff06f p.batchTail)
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
def carry0Words : List (BitVec 32) := [0x02861293#32,0x0185d313#32,0x006282b3#32,0x02d2d333#32,0x02d2f2b3#32,0x02c29293#32,0x02859393#32,0x0143d393#32,0x007282b3#32,0x3e10206f#32]
def twinsP2Words : List (BitVec 32) := [
  0x018a3303#32, 0xfff30313#32, 0x00131393#32, 0x006383b3#32, 0x00339393#32, 0x015383b3#32, 0x0003b683#32, 0x0083b703#32,
  0x0103e783#32, 0x0107d813#32, 0x03079793#32, 0x0307d793#32, 0x00da3023#32, 0x00ea3423#32, 0x000a3823#32, 0x006a3c23#32,
  0x00141413#32, 0x00541393#32, 0x013383b3#32, 0x00f3bc23#32, 0x0303bc23#32, 0x7010306f#32, 0x00100293#32, 0x00540e63#32,
  0x00147313#32, 0x00031663#32, 0x00140413#32, 0x6e90306f#32, 0x00145413#32, 0xfe5ff06f#32, 0x4a80306f#32]
def bEXTailWords : List (BitVec 32) := [0xfa013d03#32, 0xf9813d83#32, 0x00008067#32]
def hole1Pre : List (BitVec 32) :=
  Survive.sgCoreHead ++ (Survive.sgCoreTail ++ (twinsP2Words ++ bEXTailWords))
def hole1Code : List (BitVec 32) :=
  hole1Pre ++ (WDp.Dual.Sg.entrySg ++ (carry0Words ++ BootPack.buildAllDpCode))
def hole2Code : List (BitVec 32) :=
  BootPack.hole2DpExtCode ++ BootPack.copyWordsCode
def hole3Code : List (BitVec 32) :=
  BootPack.signFoldGlue2Code ++ (BootPack.dpChainCode ++ (Mid.Unpack.code ++ Mid.Clip.code))
theorem hole1Pre_len : hole1Pre.length = 58 := by decide +kernel
theorem hole1Code_len : hole1Code.length = 152 := by decide +kernel
theorem hole2Code_len : hole2Code.length = 88 := by decide +kernel
theorem hole3Code_len : hole3Code.length = 64 := by decide +kernel
def holeClear (a n : Nat) : Bool :=
  decide (0x1004 ≤ a) &&
    (decide (0x1604 ≤ a) || decide (a + 4 * n ≤ 0x15dc)) &&
    (decide (0x1c3c ≤ a) || decide (a + 4 * n ≤ 0x19dc)) &&
    (decide (0x1ddc ≤ a) || decide (a + 4 * n ≤ 0x1dd8)) &&
    (decide (0x1e78 ≤ a) || decide (a + 4 * n ≤ 0x1e74)) &&
    (decide (0x20f0 ≤ a) || decide (a + 4 * n ≤ 0x1f90)) &&
    (decide (0x25e0 ≤ a) || decide (a + 4 * n ≤ 0x24e0))
def patchCode (code : List (BitVec 32)) : List (BitVec 32) :=
  put (put (put (put (put (put (BootPack.signBootEntry :: code.drop 1)
    375 BootPack.signFoldGlue1Code)
    631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]) 996 hole2Code) 1336 hole3Code
def image : Image :=
  ⟨patchCode p.runtime.code, BootPack.signDisk⟩
def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x2980006f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail)))))))))
theorem image_eq : p.runtime = convertImage p.body (p.extra ++ Lower.books) := rfl
structure Fits : Prop where
  space : p.scan.length + p.batch.length = 53
  small : p.extra.length ≤ 60640
  align : p.extra.length%16 = 0
  limit : 140252+4*p.rest.length+p.extra.length < MAX_PROGRAM_BYTES
  words : p.rest.length = 2495
  mlen : p.moved.length = 50
  stored : p.extra.length = 36016
  concrete : p.extra = Mid.Pack.pool
  tailword : ∃ xs : List (BitVec 32), xs.length = 2495 ∧ p.rest = xs ++ Mid.Pack.core
theorem length (hm : p.moved.length = 50) : p.tail.length = 339+p.rest.length := by
  have n (l : Fin 4) : (block l).length = 14 := by fin_cases l <;> rfl
  simp only [tail,Lower.route,Sr.TopE.Select.code_length,batchTail,drivers,List.length_append,List.length_cons,List.length_nil,n,show boot.length = 4 from rfl,show shared.length = 21 from rfl,show filler.length = 1 from rfl,hm]
  omega
theorem bound (h : p.Fits) :
    Lower.At p.runtime (fallbackSort Sr.UO.offerPre) True ∧ p.runtime.byteSize = 186248 ∧ p.runtime.Valid ⟨2753⟩ layout69 := by
  obtain ⟨xs,n,eq⟩ := h.tailword
  let q : Parts := { p with rest := xs }
  have len : q.tail.length = 2834 := by
    rw [q.length h.mlen]
    change 339+xs.length = 2834
    rw [n]
  have te : p.tail = q.tail ++ Mid.Pack.core := by
    simp only [tail,Lower.route,Sr.TopE.Select.code,batchTail,drivers,eq,q,
      List.append_assoc,List.cons_append]
  unfold runtime
  rw [te,h.concrete]
  obtain ⟨l,_,_,_,_,_,_,_,_,sz,ok⟩ :=
    Lower.installed p.scan p.batch bootJump p.fail p.win q.tail h.space len
  exact ⟨l,sz,ok⟩
theorem runtime_size (h : p.Fits) :
    p.runtime.byteSize = 140252+4*p.rest.length+p.extra.length := by
  rw [(p.bound h).2.1,h.words,h.stored]
theorem runtime_valid (h : p.Fits) : p.runtime.Valid ⟨2753⟩ layout69 := (p.bound h).2.2
theorem data_fit (h : p.Fits) :
    (p.extra ++ Lower.books).length ≤ 63776 ∧ (p.extra ++ Lower.books).length%16 = 0 := by
  rw [List.length_append,Lower.books_length]
  have := h.small
  have := h.align
  omega
structure LinkAt (im : Image) (sortPC : Word := 0x3560) (cl : Prop := Sr.UO.Clipped.Installed im) : Prop where
  lower : Lower.At im sortPC cl
  route : CodeAt im 0x3480 p.tail
  picker : CodeAt im 0x3488 (Sr.TopE.Select.code 0xf2dff06f p.batchTail)
  children : CodeAt im 0x37a8 [0x2240006f#32]
  transform : ∀ l, Placed im l
  lowerExit : ∀ l : Fin 3, CodeAt im (pc ⟨l.val,by omega⟩ 56) [p.exit l]
  topExit : CodeAt im (pc 3 56) [finishTop]
  movedAt : CodeAt im 0x38f0 p.moved
  entry : CodeAt im Sr.UO.startPC [bootJump]
  beginAt : CodeAt im 0x39bc boot
  rest : CodeAt im 0x39cc p.rest
theorem runtime_link (h : p.Fits) : p.LinkAt p.runtime 0x3560 True := by
  have bound : 1815+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length h.mlen]; omega
  have lower := (p.bound h).1
  obtain ⟨_,_,_,_,entry,_,_,route⟩ :=
    Lower.linked p.scan p.batch bootJump p.fail p.win p.tail p.extra h.space bound
  obtain ⟨_,_,sel⟩ := Lower.routed lower route
  have pick : CodeAt p.runtime 0x3488 (Sr.TopE.Select.code 0xf2dff06f p.batchTail) := sel
  have inst := Sr.TopE.Select.install pick (stop := 0x3484)
    ⟨BitVec.ofNat 21 (2^21-212),rfl,rfl⟩
  have lower' : Lower.At p.runtime 0x3560 True :=
    ⟨lower.folds, ⟨⟨lower.search.enter, lower.search.body, inst.1.sort⟩, lower.search.retry,
      lower.search.clear, lower.search.setup⟩, lower.init, lower.call, lower.cache, lower.args, lower.top,
      lower.walk, lower.hop, lower.miss⟩
  obtain ⟨children,start⟩ := Fold91.split_code inst.2
  change CodeAt p.runtime 0x37ac (drivers p.exit p.moved (boot ++ p.rest)) at start
  obtain ⟨b0,q⟩ := Fold91.split_code start
  obtain ⟨e0,q⟩ := Fold91.split_code q
  obtain ⟨b1,q⟩ := Fold91.split_code q
  obtain ⟨e1,q⟩ := Fold91.split_code q
  obtain ⟨b2,q⟩ := Fold91.split_code q
  obtain ⟨e2,q⟩ := Fold91.split_code q
  obtain ⟨b3,q⟩ := Fold91.split_code q
  obtain ⟨e3,q⟩ := Fold91.split_code q
  obtain ⟨sh,q⟩ := Fold91.split_code q
  obtain ⟨mv,q⟩ := Fold91.split_code q
  rw [Fold91.next,h.mlen] at q
  obtain ⟨_,last⟩ := Fold91.split_code q
  obtain ⟨startBoot,rest⟩ := Fold91.split_code last
  refine ⟨lower',route,pick,children,fun l => ?_,fun l => ?_,e3,mv,entry,startBoot,rest⟩
  · rw [p.image_eq]
    refine placed _ _ (p.data_fit h).1 (p.data_fit h).2 ?_ sh
    fin_cases l
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  · fin_cases l
    · exact e0
    · exact e1
    · exact e2
theorem lengths (h : p.Fits) :
    p.runtime.code.length = 5170 ∧ p.runtime.data.length = 165568 ∧
    p.suffix.length = 90944 := by
  have ss : p.suffix.length = 90944 := by
    simp only [suffix,List.length_append,h.stored,Lower.books_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
  have dd : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]
    rfl
  have sz := p.runtime_size h
  have n : p.runtime.data.length = 165568 := by
    rw [dd,List.length_append,List.length_append,Ntt.data_length,List.length_replicate,ss]
  refine ⟨?_,n,ss⟩
  rw [Image.byteSize,n,h.words,h.stored] at sz
  exact (show ∀ k : Nat, 4*k+165568 = 140252+4*2495+36016 → k = 5170 by intro k; omega) _ sz
theorem base_addr (h : p.Fits) : dataBase p.runtime = 0xfd7940 := by
  rw [dataBase,(p.lengths h).2.1]; rfl
theorem image_lengths (h : p.Fits) :
    p.image.code.length = 5170 ∧ p.image.data.length = 1662 := by
  have hr := (p.lengths h).1
  refine ⟨?_, BootPack.signDisk_len⟩
  have h0 : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = 5170 := by
    simp only [List.length_cons, List.length_drop, hr]
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code).length = 5170 :=
    (put_length (by rw [h0]; decide)).trans h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code).length = 5170 :=
    (put_length (by rw [h1, hole1Code_len]; decide)).trans h1
  have h2a : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]).length = 5170 :=
    (put_length (by rw [h2]; decide)).trans h2
  have h2b : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]).length = 5170 :=
    (put_length (by rw [h2a]; decide)).trans h2a
  have h3 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]) 996 hole2Code).length = 5170 :=
    (put_length (by rw [h2b, hole2Code_len]; decide)).trans h2b
  exact (put_length (by rw [h3, hole3Code_len]; decide)).trans h3
theorem image_base (h : p.Fits) : dataBase p.image = BootPack.signDiskBase := by
  unfold dataBase; rw [(p.image_lengths h).2]; decide
theorem byteSize (h : p.Fits) : p.image.byteSize = 12362 + 4 * p.rest.length := by
  unfold Image.byteSize
  rw [(p.image_lengths h).1, (p.image_lengths h).2, h.words]
theorem valid (h : p.Fits) : p.image.Valid ⟨2753⟩ layout69 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [p.byteSize h, h.words]; decide
  · intro b mem
    simp only [layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rw [p.image_base h] <;> decide
theorem lift_at {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : holeClear a.toNat block.length = true) : CodeAt p.image a block := by
  simp only [holeClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at lo
  obtain ⟨⟨⟨⟨⟨⟨hlo, h0⟩, hA⟩, hU1⟩, hU2⟩, hB⟩, hD⟩ := lo
  have halign : a.toNat % 4 = 0 := h.2.1
  set idx := (a.toNat - 0x1000) / 4 with hidx_def
  have hidx : 1 ≤ idx := by omega
  obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
  have hp0 : block <+: (BootPack.signBootEntry :: p.runtime.code.drop 1).drop idx := by
    rw [hk, List.drop_succ_cons, List.drop_drop, Nat.add_comm 1 k, ← hk]
    exact h.2.2.2
  have hl0 : BootPack.signFoldGlue1Code.length = 10 := rfl
  have hl1 : hole1Code.length = 152 := hole1Code_len
  have hl2 : hole2Code.length = 88 := hole2Code_len
  have hl3 : hole3Code.length = 64 := hole3Code_len
  have hp1 := put_prefix hp0 (i := 375) (vs := BootPack.signFoldGlue1Code)
    (by rw [hl0]; rcases h0 with h0 | h0 <;> [right; left] <;> omega)
  have hp2 := put_prefix hp1 (i := 631) (vs := hole1Code)
    (by rw [hl1]; rcases hA with hA | hA <;> [right; left] <;> omega)
  have hp2a := put_prefix hp2 (i := 886) (vs := [0xc05ff06f#32])
    (by simp only [List.length_singleton]; rcases hU1 with hU1 | hU1 <;> [right; left] <;> omega)
  have hp2b := put_prefix hp2a (i := 925) (vs := [0xba5ff06f#32])
    (by simp only [List.length_singleton]; rcases hU2 with hU2 | hU2 <;> [right; left] <;> omega)
  have hp3 := put_prefix hp2b (i := 996) (vs := hole2Code)
    (by rw [hl2]; rcases hB with hB | hB <;> [right; left] <;> omega)
  have hp4 : block <+: (patchCode p.runtime.code).drop idx :=
    put_prefix hp3 (by rw [hl3]; rcases hD with hD | hD <;> [right; left] <;> omega)
  exact ⟨h.1, h.2.1, h.2.2.1, hp4⟩
theorem lift_hi {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (hi : 0x25e0 ≤ a.toNat) : CodeAt p.image a block :=
  p.lift_at h (by simp only [holeClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
theorem lift_step1 {s t : MachineState} {c : Nat} (h : Steps p.runtime s 1 c t)
    (lo : holeClear s.pc.toNat 1 = true) : Steps p.image s 1 c t := by
  simp only [holeClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at lo
  obtain ⟨⟨⟨⟨⟨⟨hlo, h0⟩, hA⟩, hU1⟩, hU2⟩, hB⟩, hD⟩ := lo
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
        set idx := (s.pc.toNat - 0x1000) / 4 with hidx_def
        have halign : s.pc.toNat % 4 = 0 := hcond.2
        have hidx : 1 ≤ idx := by omega
        obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
        cases hget : p.runtime.code[idx]? with
        | none => rw [hget] at hf; cases hf
        | some w =>
          rw [hget] at hf
          have hlt : idx < p.runtime.code.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          have hl0 : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = p.runtime.code.length := by
            simp only [List.length_cons, List.length_drop]; omega
          have hd0 : BootPack.signFoldGlue1Code.length = 10 := rfl
          have hd1 : hole1Code.length = 152 := hole1Code_len
          have hd2 : hole2Code.length = 88 := hole2Code_len
          have hd3 : hole3Code.length = 64 := hole3Code_len
          have hg0 : (BootPack.signBootEntry :: p.runtime.code.drop 1)[idx]? = some w := by
            rw [hk, List.getElem?_cons_succ, List.getElem?_drop, show 1 + k = k + 1 by omega, ← hk, hget]
          have hg1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code)[idx]? = some w := by
            rw [put_get (by rw [hd0]; rcases h0 with h0 | h0 <;> [right; left] <;> omega) (by omega), hg0]
          have hlen1 : idx < (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code).length := by
            unfold put; simp only [List.length_append, List.length_take, List.length_drop, hl0, hd0]; omega
          have hg2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code)[idx]? = some w := by
            rw [put_get (by rw [hd1]; rcases hA with hA | hA <;> [right; left] <;> omega) hlen1, hg1]
          have hlen2 : idx < (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code).length := by
            unfold put; simp only [List.length_append, List.length_take, List.length_drop, hl0, hd0, hd1]; omega
          have hg2a : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32])[idx]? = some w := by
            rw [put_get (by simp only [List.length_singleton]; rcases hU1 with hU1 | hU1 <;> [right; left] <;> omega) hlen2, hg2]
          have hlen2a : idx < (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]).length := by
            unfold put; simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hl0, hd0, hd1]; omega
          have hg2b : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32])[idx]? = some w := by
            rw [put_get (by simp only [List.length_singleton]; rcases hU2 with hU2 | hU2 <;> [right; left] <;> omega) hlen2a, hg2a]
          have hlen2b : idx < (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]).length := by
            unfold put; simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hl0, hd0, hd1]; omega
          have hg3 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]) 996 hole2Code)[idx]? = some w := by
            rw [put_get (by rw [hd2]; rcases hB with hB | hB <;> [right; left] <;> omega) hlen2b, hg2b]
          have hlen3 : idx < (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]) 996 hole2Code).length := by
            unfold put; simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hl0, hd0, hd1, hd2]; omega
          have hg4 : (patchCode p.runtime.code)[idx]? = some w := by
            unfold patchCode
            rw [put_get (by rw [hd3]; rcases hD with hD | hD <;> [right; left] <;> omega) hlen3, hg3]
          change (match (patchCode p.runtime.code)[idx]? with | some word => decodeInstruction word | none => none) = _
          rw [hg4]; exact hf
      · exact absurd hf (by simp)
theorem codeAt_entry (h : p.Fits) : CodeAt p.image 0x1000#64 [BootPack.signBootEntry] := by
  have hr := (p.lengths h).1
  refine ⟨by decide, by decide, by decide, ?_⟩
  change [BootPack.signBootEntry] <+: (patchCode p.runtime.code).drop 0
  have hp0 : [BootPack.signBootEntry] <+: (BootPack.signBootEntry :: p.runtime.code.drop 1).drop 0 := by simp
  have hp1 := put_prefix hp0 (i := 375) (vs := BootPack.signFoldGlue1Code) (by decide)
  have hp2 := put_prefix hp1 (i := 631) (vs := hole1Code) (by decide)
  have hp2a := put_prefix hp2 (i := 886) (vs := [0xc05ff06f#32]) (by decide)
  have hp2b := put_prefix hp2a (i := 925) (vs := [0xba5ff06f#32]) (by decide)
  have hp3 := put_prefix hp2b (i := 996) (vs := hole2Code) (by decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Code) (by decide)
theorem codeAt_hole1 (h : p.Fits) : CodeAt p.image 0x19dc#64 hole1Code := by
  have hr := (p.lengths h).1
  have h0 : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = 5170 := by
    simp only [List.length_cons, List.length_drop, hr]
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code).length = 5170 :=
    (put_length (by rw [h0]; decide)).trans h0
  refine ⟨by decide, by decide, by decide, ?_⟩
  change hole1Code <+: (patchCode p.runtime.code).drop 631
  have hp2 : hole1Code <+: (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code).drop 631 :=
    put_at (by rw [h1]; decide)
  have hp2a := put_prefix hp2 (i := 886) (vs := [0xc05ff06f#32]) (by rw [hole1Code_len]; decide)
  have hp2b := put_prefix hp2a (i := 925) (vs := [0xba5ff06f#32]) (by rw [hole1Code_len]; decide)
  have hp3 := put_prefix hp2b (i := 996) (vs := hole2Code) (by rw [hole1Code_len]; decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Code) (by rw [hole1Code_len]; decide)
theorem codeAt_sgHead (h : p.Fits) : CodeAt p.image 0x19dc#64 Survive.sgCoreHead :=
  (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).1
theorem codeAt_sgTail (h : p.Fits) : CodeAt p.image 0x1a18#64 Survive.sgCoreTail := by
  have r := (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).2
  rw [Fold91.next, show Survive.sgCoreHead.length = 15 from rfl] at r
  exact (Fold91.split_code r).1
theorem codeAt_twinsP2 (h : p.Fits) : CodeAt p.image 0x1a3c#64 twinsP2Words := by
  have r := (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).2
  rw [Fold91.next, show Survive.sgCoreHead.length = 15 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show Survive.sgCoreTail.length = 9 from rfl] at r2
  exact (Fold91.split_code r2).1
theorem codeAt_bEXTail (h : p.Fits) : CodeAt p.image 0x1ab8#64 bEXTailWords := by
  have r := (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).2
  rw [Fold91.next, show Survive.sgCoreHead.length = 15 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show Survive.sgCoreTail.length = 9 from rfl] at r2
  have r3 := (Fold91.split_code r2).2
  rw [Fold91.next, show twinsP2Words.length = 31 from rfl] at r3
  exact r3
theorem codeAt_sgEntry (h : p.Fits) : CodeAt p.image 0x1ac4#64 WDp.Dual.Sg.entrySg := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  exact (Fold91.split_code r).1
theorem codeAt_carry0 (h : p.Fits) : CodeAt p.image 0x1b40#64 carry0Words := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show WDp.Dual.Sg.entrySg.length = 31 from rfl] at r2
  exact (Fold91.split_code r2).1
theorem codeAt_buildAllDp (h : p.Fits) : CodeAt p.image 0x1b68#64 BootPack.buildAllDpCode := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show WDp.Dual.Sg.entrySg.length = 31 from rfl] at r2
  have r3 := (Fold91.split_code r2).2
  rw [Fold91.next, show carry0Words.length = 10 from rfl] at r3
  exact r3
private theorem codeAt_append {im : Image} {a : Word} {xs ys : List (BitVec 32)}
    (hx : CodeAt im a xs) (hy : CodeAt im (a + BitVec.ofNat 64 (4 * xs.length)) ys)
    (hlt : a.toNat + 4 * (xs.length + ys.length) < 2 ^ 64) :
    CodeAt im a (xs ++ ys) := by
  refine ⟨hx.1, hx.2.1, by simp only [List.length_append]; omega, ?_⟩
  obtain ⟨r1, hr1⟩ := hx.2.2.2
  obtain ⟨r2, hr2⟩ := hy.2.2.2
  have hidx : ((a + BitVec.ofNat 64 (4 * xs.length)).toNat - 0x1000) / 4 =
      (a.toNat - 0x1000) / 4 + xs.length := by
    have ha1 := hx.1; have ha2 := hx.2.1; have ha3 := hx.2.2.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hidx, ← List.drop_drop, ← hr1, List.drop_append_of_le_length le_rfl,
    List.drop_eq_nil_of_le le_rfl, List.nil_append] at hr2
  rw [← hr1, ← hr2, ← List.append_assoc]
  exact List.prefix_append _ _
theorem codeAt_unrankCoreSg (h : p.Fits) : CodeAt p.image 0x1dc0#64 Survive.unrankCoreSg := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq, convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap; omega
  have hm : (fallbackMid p.scan p.batch).length = 207 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x2980006f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 335 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]; exact hb
  have hw := (wots_code (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb').unrank_wots
  have haddr : wotsBase Sr.UO.offerPre + WOTS_unrank_wots = 0x1dc0#64 := by decide
  rw [haddr] at hw
  have hcore : CodeAt p.runtime 0x1dc0#64 Survive.unrankCore := by rw [p.image_eq]; exact hw
  have hr := (p.lengths h).1
  have h0l : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = 5170 := by
    simp only [List.length_cons, List.length_drop, hr]
  have h1l : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code).length = 5170 :=
    (put_length (by rw [h0l]; decide)).trans h0l
  have h2l : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code).length = 5170 :=
    (put_length (by rw [h1l, hole1Code_len]; decide)).trans h1l
  have h2al : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]).length = 5170 :=
    (put_length (by rw [h2l]; decide)).trans h2l
  have c0 : CodeAt p.image 0x1dc0#64 (Survive.unrankCore.take 6) :=
    p.lift_at (by simpa using CodeAt.sub hcore 0 6 (by decide)) (by decide)
  have c1 : CodeAt p.image 0x1dd8#64 [0xc05ff06f#32] := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    change [0xc05ff06f#32] <+: (patchCode p.runtime.code).drop 886
    have hp := put_at (i := 886) (vs := [0xc05ff06f#32]) (by rw [h2l]; decide)
    have hp2 := put_prefix hp (i := 925) (vs := [0xba5ff06f#32]) (by decide)
    have hp3 := put_prefix hp2 (i := 996) (vs := hole2Code) (by decide)
    exact put_prefix hp3 (i := 1336) (vs := hole3Code) (by decide)
  have c2 : CodeAt p.image 0x1ddc#64 ((Survive.unrankCore.drop 7).take 38) :=
    p.lift_at (by simpa using CodeAt.sub hcore 7 38 (by decide)) (by decide)
  have c3 : CodeAt p.image 0x1e74#64 [0xba5ff06f#32] := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    change [0xba5ff06f#32] <+: (patchCode p.runtime.code).drop 925
    have hp := put_at (i := 925) (vs := [0xba5ff06f#32]) (by rw [h2al]; decide)
    have hp3 := put_prefix hp (i := 996) (vs := hole2Code) (by decide)
    exact put_prefix hp3 (i := 1336) (vs := hole3Code) (by decide)
  have c4 : CodeAt p.image 0x1e78#64 ((Survive.unrankCore.drop 46).take 7) :=
    p.lift_at (by simpa using CodeAt.sub hcore 46 7 (by decide)) (by decide)
  have a34 := codeAt_append c3 c4 (by decide)
  have a234 := codeAt_append c2 a34 (by decide)
  have a1234 := codeAt_append c1 a234 (by decide)
  have aAll := codeAt_append c0 a1234 (by decide)
  have heq : Survive.unrankCore.take 6 ++ ([0xc05ff06f#32] ++ (((Survive.unrankCore.drop 7).take 38) ++ ([0xba5ff06f#32] ++ ((Survive.unrankCore.drop 46).take 7)))) = Survive.unrankCoreSg := by
    decide +kernel
  rwa [heq] at aAll
theorem codeAt_hole2 (h : p.Fits) : CodeAt p.image 0x1f90#64 hole2Code := by
  have hr := (p.lengths h).1
  have h0 : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = 5170 := by
    simp only [List.length_cons, List.length_drop, hr]
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code).length = 5170 :=
    (put_length (by rw [h0]; decide)).trans h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code).length = 5170 :=
    (put_length (by rw [h1, hole1Code_len]; decide)).trans h1
  have h2a : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]).length = 5170 :=
    (put_length (by rw [h2]; decide)).trans h2
  have h2b : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]).length = 5170 :=
    (put_length (by rw [h2a]; decide)).trans h2a
  refine ⟨by decide, by decide, by decide, ?_⟩
  change hole2Code <+: (patchCode p.runtime.code).drop 996
  have hp3 : hole2Code <+: (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]) 996 hole2Code).drop 996 :=
    put_at (by rw [h2b]; decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Code) (by rw [hole2Code_len]; decide)
theorem codeAt_dpRow (h : p.Fits) : CodeAt p.image 0x1f90#64 BootPack.hole2DpExtCode :=
  (Fold91.split_code (p.codeAt_hole2 h)).1
theorem codeAt_copyWords (h : p.Fits) : CodeAt p.image 0x20d0#64 BootPack.copyWordsCode := by
  have r := (Fold91.split_code (p.codeAt_hole2 h)).2
  rw [Fold91.next, BootPack.hole2DpExtCode_len] at r
  exact r
theorem codeAt_hole3 (h : p.Fits) : CodeAt p.image 0x24e0#64 hole3Code := by
  have hr := (p.lengths h).1
  have h0 : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = 5170 := by
    simp only [List.length_cons, List.length_drop, hr]
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code).length = 5170 :=
    (put_length (by rw [h0]; decide)).trans h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code).length = 5170 :=
    (put_length (by rw [h1, hole1Code_len]; decide)).trans h1
  have h2a : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]).length = 5170 :=
    (put_length (by rw [h2]; decide)).trans h2
  have h2b : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]).length = 5170 :=
    (put_length (by rw [h2a]; decide)).trans h2a
  have h3 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code) 631 hole1Code) 886 [0xc05ff06f#32]) 925 [0xba5ff06f#32]) 996 hole2Code).length = 5170 :=
    (put_length (by rw [h2b, hole2Code_len]; decide)).trans h2b
  refine ⟨by decide, by decide, by decide, ?_⟩
  change hole3Code <+: (patchCode p.runtime.code).drop 1336
  exact put_at (by rw [h3]; decide)
theorem codeAt_sfg2 (h : p.Fits) : CodeAt p.image 0x24e0#64 BootPack.signFoldGlue2Code :=
  (Fold91.split_code (p.codeAt_hole3 h)).1
theorem codeAt_dpChain (h : p.Fits) : CodeAt p.image 0x24f0#64 BootPack.dpChainCode := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next] at r
  exact (Fold91.split_code r).1
theorem codeAt_unpack (h : p.Fits) : CodeAt p.image 0x2558#64 Mid.Unpack.code := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next] at r2
  exact (Fold91.split_code r2).1
theorem codeAt_clip (h : p.Fits) : CodeAt p.image 0x25b0#64 Mid.Clip.code := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next] at r2
  have r3 := (Fold91.split_code r2).2
  rw [Fold91.next, show Mid.Unpack.code.length = 22 from Mid.Pack.core_len.2.2] at r3
  exact r3
theorem unrank_tail_at (h : p.Fits) :
    CodeAt p.image 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm : (fallbackMid p.scan p.batch).length = 207 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x2980006f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 335 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]
    exact hb
  have ht := wots_tail (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb'
  have haddr : wotsBase Sr.UO.offerPre + WOTS_unrank_wots + BitVec.ofNat 64 (4 * 53) = 0x1e94#64 := by
    decide
  rw [haddr] at ht
  have hcode : CodeAt p.runtime 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
    rw [p.image_eq]
    exact ht
  exact p.lift_at hcode (by decide)
theorem old_front (h : p.Fits) : CodeAt p.runtime mainEntry Sr.UO.offerPre := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have body : CodeAt p.runtime mainEntry p.body :=
    main_code p.body (p.extra ++ Lower.books) hb
  have full := CodeAt.sub body 0 Sr.UO.offerPre.length (by simp [Parts.body,wotsBody])
  rw [List.drop_zero,Parts.body,wotsBody,List.take_left] at full
  exact full
theorem lift_retry (h : p.Fits) (u : Sr.UO.Retry.Linked p.runtime True) :
    Sr.UO.Retry.Linked p.image :=
  ⟨⟨⟨p.lift_at u.offers.1.init (by decide), p.lift_at u.offers.1.offer (by decide),
     p.lift_at u.offers.1.word (by decide),
     ⟨p.codeAt_clip h, p.codeAt_unrankCoreSg h, p.codeAt_sgHead h, p.codeAt_sgTail h, p.codeAt_sgEntry h⟩,
     ⟨p.lift_at u.offers.1.unrank.divmod_128_64 (by decide),
      p.lift_at u.offers.1.unrank.unrank_half (by decide)⟩⟩,
    p.lift_at u.offers.2 (by decide)⟩,
   p.lift_at u.walk (by decide), p.lift_at u.start (by decide), p.lift_at u.stop (by decide),
   p.lift_at u.hit (by decide), p.lift_at u.again (by decide), p.lift_at u.won (by decide),
   p.lift_at u.lost (by decide),
   fun s => ⟨fun hp => p.lift_step1 ((u.jumps s).1 hp) (by rw [hp]; decide),
             fun hp => p.lift_step1 ((u.jumps s).2 hp) (by rw [hp]; decide)⟩⟩
theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime 0x3560 True) : Lower.At p.image :=
  ⟨⟨⟨fun l => p.lift_at (u.folds.fold l) (by fin_cases l <;> decide),
     fun l => p.lift_at (u.folds.ret l) (by fin_cases l <;> decide),
     p.lift_at u.folds.bank (by decide), p.lift_at u.folds.hole (by decide)⟩,
    p.lift_at u.folds.flush (by decide), p.lift_at u.folds.done (by decide)⟩,
   ⟨⟨p.lift_at u.search.enter (by decide), p.lift_at u.search.body (by decide),
     p.lift_hi u.search.sort (by decide)⟩,
    p.lift_retry h u.search.retry,
    p.lift_at u.search.clear (by decide), p.lift_at u.search.setup (by decide)⟩,
   p.lift_at u.init (by decide), p.lift_at u.call (by decide), p.lift_at u.cache (by decide),
   p.lift_at u.args (by decide), p.lift_at u.top (by decide), p.lift_at u.walk (by decide),
   p.lift_at u.hop (by decide), p.lift_at u.miss (by decide)⟩
theorem lift_transform (l : Fin 4) (u : Placed p.runtime l) : Placed p.image l :=
  ⟨p.lift_at u.core (by decide), p.lift_at u.prf (by decide), p.lift_at u.ret (by decide),
   p.lift_at u.conv (by fin_cases l <;> decide), p.lift_at u.fixed (by decide),
   p.lift_at u.sharedDigit (by decide), p.lift_at u.back (by decide),
   p.lift_at u.start (by fin_cases l <;> decide), p.lift_at u.call (by fin_cases l <;> decide),
   p.lift_at u.reset (by fin_cases l <;> decide), p.lift_at u.arg (by fin_cases l <;> decide),
   p.lift_at u.copy (by fin_cases l <;> decide), p.lift_at u.next (by fin_cases l <;> decide),
   p.lift_hi u.front (by decide), p.lift_hi u.head (by decide),
   p.lift_hi u.move (by decide), p.lift_hi u.tail (by decide)⟩
theorem link (h : p.Fits) : p.LinkAt p.image :=
  let r := p.runtime_link h
  ⟨p.lift_lower h r.lower, p.lift_hi r.route (by decide), p.lift_hi r.picker (by decide),
   p.lift_hi r.children (by decide), fun l => p.lift_transform l (r.transform l),
   fun l => p.lift_hi (r.lowerExit l) (by fin_cases l <;> decide),
   p.lift_hi r.topExit (by decide), p.lift_hi r.movedAt (by decide), p.lift_at r.entry (by decide),
   p.lift_hi r.beginAt (by decide), p.lift_hi r.rest (by decide)⟩
theorem lift_guard (u : Sr.UO.Guard.Blocks p.runtime) : Sr.UO.Guard.Blocks p.image :=
  ⟨⟨p.lift_at u.loop (by decide), p.lift_at u.reduce (by decide)⟩,
   p.lift_at u.merge (by decide), p.lift_at u.setup (by decide)⟩
theorem core_at (h : p.Fits) {base core : List (BitVec 32)}
    (len : base.length = 2495) (eq : p.rest = base ++ core) :
    CodeAt p.image 0x60c8 core := by
  have full := (p.link h).rest
  rw [eq] at full
  have code := (Fold91.split_code full).2
  rw [Fold91.next,len] at code
  exact code
theorem cash_at (h : p.Fits) :
    CodeAt p.image 0x2b4c Survive.Link.cashWords :=
  (p.link h).lower.folds.toLowerAt.hole
theorem wb_at (h : p.Fits) :
    CodeAt p.image 0x27dc Fold91.Trace.Compact.wbWords :=
  Fold91.Trace.Compact.wb_at (p.link h).lower.folds.toLowerAt.bank
theorem ownerHoleA1_at (h : p.Fits) :
    CodeAt p.image 0x27b8 Fold91.Trace.Compact.ownerHoleA1 :=
  Fold91.Trace.Compact.ownerHoleA1_at (p.link h).lower.folds.toLowerAt.bank
theorem ownerHoleA2_at (h : p.Fits) :
    CodeAt p.image 0x295c Fold91.Trace.Compact.ownerHoleA2 :=
  Fold91.Trace.Compact.ownerHoleA2_at (p.link h).lower.folds.toLowerAt.bank
theorem layout (h : p.Fits) : Keygen.Table (dataBase p.runtime) ∧
    dataBase p.runtime + p.runtime.data.length = MEMORY_BYTES := by
  rw [p.image_eq]
  exact data_layout _ _ (p.data_fit h).1 (p.data_fit h).2
theorem data_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Ntt.data (dataBase p.runtime) s ∧ Survive.RodataAt s ∧
    ∀ l, DataAt (Setup.book l) (Lower.addr l) s :=
  ⟨ntt_data p.body (p.extra ++ Lower.books) d, loaded_ro (p.extra ++ Lower.books) p.body (p.data_fit h).1 (p.data_fit h).2 d,
    Lower.loaded (extra := p.extra) h.small h.align (body := p.body) d⟩
theorem extra_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt p.extra 0xfe9cc0 s := by
  rw [p.base_addr h] at d
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) 0xfd7940 s at d
  rw [List.append_assoc,List.append_assoc p.extra] at d
  have h0 := (DpBoot.split_data (b := 0xfe9cc0) d
    (by rw [List.length_append,Ntt.data_length,List.length_replicate])
    (by rw [List.length_append,Ntt.data_length,List.length_replicate])).2
  rw [List.append_assoc] at h0
  exact (DpBoot.split_data (b := 0xff2970) h0 (by rw [h.stored]) (by rw [h.stored])).1
theorem table_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Mid.dataBytes Mid.bookBase s ∧ DataAt WDp.Dual.tables WDp.Dual.metaBase s ∧
    Mid.Gate.ConstAt s ∧ Mid.Clip.Loaded s := by
  have a := p.extra_at h d
  rw [h.concrete] at a
  exact Mid.Pack.data_slices a
open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)
theorem read_initial (above : 0x100000 ≤ dataBase im)
    (sz : dataBase im+im.data.length ≤ MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im) :
    let s := initialState sub .sign (sk,msg)
    s.pc = 0x1000 ∧ s.getReg .x2 = w (dataBase im) ∧
      DataAt im.data (dataBase im) s ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 ∧
      (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
      (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) := by
  let base := dataBase im
  let a := dataSt base im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w base) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  have bound : base+im.data.length ≤ 2^24 := sz
  change 0x100000 ≤ base at above
  have keep (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : c.getMem q = b.getMem q :=
    load_ne b 48 32 _ q (len_bytes msg) (by decide) hq
  dsimp only
  rw [init]
  refine ⟨?_,MachineState.getReg_setReg_eq (by decide),?_,
    (keep 16 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk)),
    (keep 24 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)),?_,?_⟩
  · simp only [c,b,a,dataSt,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (w (base+8*j)).toNat := by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega
    exact (keep _ (.inr hi)).trans ((load_ne a 0 32 _ _ (len_bytes sk) (by decide)
      (Or.inr (by omega))).trans (load_word im.data j base initialMachine (by omega) hj))
  · intro i hi
    have k := keep (w (8*i)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact k.trans (by
      simpa only [Nat.zero_add] using load_bytes a 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes b 48 msg rfl (by decide) i (by omega)
theorem read_initial_zero (_above : 0x100000 ≤ dataBase im)
    (sz : dataBase im + im.data.length ≤ MEMORY_BYTES) (sub : Submission) (sk : SecretKey)
    (msg : Message) (lay : sub.layout = layout69) (code : sub.image .sign = im)
    {a : Word} (hlo : 80 ≤ a.toNat) (hhi : a.toNat < dataBase im ∨ dataBase im + im.data.length ≤ a.toNat) :
    (initialState sub .sign (sk, msg)).getMem a = 0#64 := by
  let base := dataBase im
  let x := dataSt base im.data
  let y := x.writeBytesAsWords (w 0) (bytes sk)
  let z := y.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk, msg) = z.setReg .x2 (w base) := by
    simp only [initialState, code, inputBuffers, lay, List.foldl_cons, List.foldl_nil]; rfl
  have bound : base + im.data.length ≤ 2 ^ 24 := sz
  rw [init, MachineState.getMem_setReg]
  rw [load_ne y 48 32 _ a (len_bytes msg) (by decide) (.inr hlo)]
  rw [load_ne x 0 32 _ a (len_bytes sk) (by decide) (.inr (by omega))]
  rw [load_ne initialMachine base im.data.length im.data a rfl (by omega) hhi]
  rfl
shrincs_block bootBlock := symRun {} boot 0x39bc#64 4
theorem boot_tail (h : p.Fits) (hp : s.pc = 0x13dc) :
    ∃ t, Steps p.image s 8 8 t ∧ t.pc = pc 3 ∧ t.getReg .x3 = s.getReg .x2 ∧
      t.getReg .x2 = 0xfa0000 ∧ t.getReg .x18 = 0 ∧ ∀ q, t.getMem q = s.getMem q := by
  have h1 : CodeAt p.runtime 0x13dc#64 [0x0640006f#32] :=
    ⟨by decide,by decide,by decide,⟨TreeField.prfCode ++ (0x00008067#32 :: conversions p.body),rfl⟩⟩
  have h2 : CodeAt p.runtime bodyEntry [0x3e40006f#32] :=
    ⟨by decide,by decide,by decide,⟨(conversions p.body).tail,rfl⟩⟩
  have a := Sr.UO.Retry.jump (p.lift_at h1 (by decide)) 100 rfl hp
  have b := Sr.UO.Retry.jump (s:=s.setPC bodyEntry) (p.lift_at h2 (by decide)) 996 rfl rfl
  have first : Steps p.image s 2 2 (s.setPC mainEntry) := a.trans b
  have go : CodeAt p.image mainEntry [0x6ac0006f#32] :=
    CodeAt.sub (p.lift_at (p.old_front h) (by decide)) 0 1 (by decide)
  have link := p.link h
  have next := Sr.UO.Retry.jump (s := s.setPC mainEntry) go 0x6ac rfl rfl
  have last := Sr.UO.Retry.jump (s := s.setPC Sr.UO.startPC) link.entry 0x1aec rfl rfl
  have run := symRun_sound bootBlock link.beginAt (s.setPC 0x39bc) rfl trivial
  exact ⟨_,((first.trans next).trans last).trans run,rfl,rfl,rfl,rfl,fun _ => rfl⟩
abbrev preSteps : Nat := 13537008
abbrev preCycles : Nat := 13543011
abbrev generated : Nat × Nat := (0xfd6000,0x1000000)
def Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop :=
  DataAt p.runtime.data (dataBase p.runtime) s ∧
  (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
  (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) ∧
  RouteTabAt s
theorem inputs_keep (h : p.Fits) {sk : SecretKey} {msg : Message} (a : p.Inputs s sk msg)
    (fr : MemEqOutside (SFit.treeFrame 3 false ++ Lower.searchFrame) s t) :
    p.Inputs t sk msg := by
  have bound : dataBase p.runtime+p.runtime.data.length = 2^24 := (p.layout h).2
  have base : 0xfa2660 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (Link.linked (conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  refine ⟨fun i hi => (fr _ ?_).trans (a.1 i hi),fun i hi => (fr _ ?_).trans (a.2.1 i hi),
    fun i hi => (fr _ ?_).trans (a.2.2.1 i hi),
    a.2.2.2.frame fr (by simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl])⟩
  all_goals
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega
variable {sub : Submission} {sk : SecretKey} {msg : Message}
def leafBudget (l : Fin 4) (lf : Nat) (cached : Bool) :=
  (Fold91.Trace.Compact.price l (Fold91.Trace.first l lf) (Fold91.row91 l).size).cycles + 1 + 600 +
    if cached then 0 else
      (htN l - 1) * ((Fold91.total l (Fold91.row91 l).size).cycles + 1 + 256)
theorem lower_room (hl : l.val < 3) (lf : Nat) (cached : Bool) :
    cycles l + leafBudget l lf cached ≤ (if cached then SFit.hit l else SFit.fresh l) := by
  rw [prices,leafBudget,Fold91.Trace.active_charge l hl,Fold91.leaf_charge]
  fin_cases l <;> first | contradiction | cases cached <;> decide
/-- On either retry path recover the seed from the preserved input.
Stop on the layer's exit word, before launching any leaf. -/
theorem lower_run (h : p.Fits) (hl : l.val < 3) (inp : p.Inputs s sk msg)
    (hp : s.pc = pc l) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree) :
    SimRun p.image s (PairedVerify.NewRow.coefsM (S2795.skSeedOf sk) l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      p.Inputs t sk msg ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l ∧
      ∀ lf cached, c.cycles + leafBudget l lf cached ≤
        (if cached then SFit.hit l else SFit.fresh l) := by
  have run := starts_run ((p.link h).transform l) (p.layout h).1 (p.data_at h inp.1).1 hp
    base tree tr (S2795.skSeedOf sk) ((inp.2.1 2 (by decide)).trans (seed_lo sk))
      ((inp.2.1 3 (by decide)).trans (seed_hi sk))
  refine run.conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,cells,cyc,blocks,calls⟩ _
  refine ⟨pos,stack,fr,p.inputs_keep h inp ?_,cells,cyc,blocks,calls,?_⟩
  · intro q hq
    apply fr
    simp [SFit.treeFrame,Lower.searchFrame,frame] at hq ⊢
    omega
  · rw [cyc]
    exact lower_room hl
theorem convert_driver_at : CodeAt p.image 0x1604 (NttBoot.driver 0xcf1ff06f#32) := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_driver p.body (p.extra ++ Lower.books)
theorem convert_fold_at : CodeAt p.image 0x156c FoldGen.tabCode := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_fold p.body (p.extra ++ Lower.books)
theorem convert_foldGlue1_at (h : p.Fits) : CodeAt p.image 0x15dc BootPack.signFoldGlue1Code := by
  have hr := (p.lengths h).1
  have h0 : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = 5170 := by
    simp only [List.length_cons, List.length_drop, hr]
  refine ⟨by decide, by decide, by decide, ?_⟩
  change BootPack.signFoldGlue1Code <+: (patchCode p.runtime.code).drop 375
  have hp1 : BootPack.signFoldGlue1Code <+: (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 375 BootPack.signFoldGlue1Code).drop 375 :=
    put_at (by rw [h0]; decide)
  have hp2 := put_prefix hp1 (i := 631) (vs := hole1Code) (by decide)
  have hp2a := put_prefix hp2 (i := 886) (vs := [0xc05ff06f#32]) (by decide)
  have hp2b := put_prefix hp2a (i := 925) (vs := [0xba5ff06f#32]) (by decide)
  have hp3 := put_prefix hp2b (i := 996) (vs := hole2Code) (by decide)
  exact put_prefix hp3 (i := 1336) (vs := hole3Code) (by decide)
private theorem pre_match :
    Lz.bytesMatch ((Lower.books ++ fTables) ++ offerBytes) BootPack.signPreNat 0 = true := by
  decide +kernel
private theorem rtw_routeTab :
    ∀ i < 148, BootPack.rtw i = BitVec.ofNat 64 (routeTab.getD i 0) := by
  decide +kernel
theorem scatter_initial (h : p.Fits) (hs2 : CodeAt p.image 0x5144#64 BootPack.s2SlotCode)
    (hlz : CodeAt p.image 0x538c#64 (Lz.lzLoopCode ++ LzSg.retCode))
    (hExt : CodeAt p.image 0x41d0#64 BootPack.f1ExtCode)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ a m y, Steps p.image s m y a ∧ m ≤ preSteps ∧ y ≤ preCycles ∧
      a.getReg .x2 = 0xfa0000 ∧ p.Inputs a sk msg ∧
      MemEqOutside [generated] s a ∧ Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3+1) := by
  have habove : 0x100000 ≤ dataBase p.image := by rw [p.image_base h]; decide
  have hsz : dataBase p.image + p.image.data.length ≤ MEMORY_BYTES := by
    rw [p.image_base h, (p.image_lengths h).2]; decide
  obtain ⟨hp, _, d, lo, hi, key, message⟩ :=
    read_initial habove hsz sub sk msg lay code
  let s := initialState sub .sign (sk, msg)
  have hd : DataAt BootPack.signDisk BootPack.signDiskBase s := by
    rw [p.image_base h] at d; exact d
  have hzero : ∀ a : Word, 0xfd6000 ≤ a.toNat →
      (a.toNat < BootPack.signDiskBase ∨ BootPack.signDiskBase + 1662 ≤ a.toNat) → s.getMem a = 0#64 :=
    fun a hlo hhi => read_initial_zero habove hsz sub sk msg lay code (by omega)
      (by rw [p.image_base h, (p.image_lengths h).2]; exact hhi)
  have hpre_len : ((Lower.books ++ fTables) ++ offerBytes).length = 4896 := by
    simp only [List.length_append, Lower.books_length, fTables_length, show offerBytes.length = 32 from rfl]
  obtain ⟨u1, m1, y1, hm1, hy1, hr1, hu1_pc, hu1_sp, hu1_pad, hu1_suf, hu1_rt, hu1_m⟩ :=
    BootPack.signBoot_core (p.codeAt_entry h) p.convert_fold_at (p.convert_foldGlue1_at h) hs2 hlz
      (p.codeAt_dpRow h) (p.codeAt_copyWords h) (p.codeAt_dpChain h) (p.codeAt_buildAllDp h) (p.codeAt_sfg2 h)
      hExt hpre_len pre_match hp hd hzero
  have hsuf_eq : (PairedDisk.pool ++ ((Lower.books ++ fTables) ++ offerBytes)) ++ verifyData = p.suffix := by
    rw [Survive.pool_shared, ← h.concrete]
    simp only [Parts.suffix, List.append_assoc]
  rw [hsuf_eq] at hu1_suf
  obtain ⟨u2, m2, y2, hr2, hm2, hy2, hu2_pc, hu2_sp, hu2_data, hu2_m⟩ :=
    NttBoot.install p.convert_driver_at
      ⟨BitVec.ofNat 21 (2 ^ 21 - 784), rfl, by decide⟩
      (a := 0xfd7940) (suffix := p.suffix) hu1_pc hu1_sp (by decide)
      (by rw [(p.lengths h).2.2]; decide) hu1_pad hu1_suf
  obtain ⟨a, ua, ap, ar, stack, x18, am⟩ := p.boot_tail h hu2_pc
  have hgen : MemEqOutside [generated] s a := by
    intro q hq
    simp only [generated, List.forall_mem_singleton] at hq
    exact (am q).trans ((hu2_m q (by simp; omega)).trans (hu1_m q (by simp; omega)))
  have hmem_low : ∀ q : Word, q.toNat < 80 → a.getMem q = s.getMem q := fun q hq =>
    hgen q (by simp [generated]; omega)
  have hrdata : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]; rfl
  have data : DataAt p.runtime.data (dataBase p.runtime) a := by
    rw [p.base_addr h, hrdata]
    exact fun i hi => (am _).trans (hu2_data i hi)
  obtain ⟨ntt, ro, book⟩ := p.data_at h data
  have link := p.link h
  have addr : a.getReg .x3 = w (dataBase p.runtime) := by
    rw [ar, hu2_sp, p.base_addr h]
  have ha_rt : RouteTabAt a := fun i hi => by
    have hqa : (BitVec.ofNat 64 (0xfd6000 + 8 * i)).toNat = 0xfd6000 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [am, hu2_m _ (by simp [hqa]; omega), hu1_rt i hi, rtw_routeTab i hi]
  have input : p.Inputs a sk msg :=
    ⟨data,
     fun i ii => (hmem_low _ (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (key i ii),
     fun i ii => (hmem_low _ (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (message i ii),
     ha_rt⟩
  exact ⟨a, m1 + m2 + 8, y1 + y2 + 8, (hr1.trans hr2).trans ua,
    by unfold preSteps; omega, by unfold preCycles; omega, stack, input, hgen,
    top_scatter (link.transform 3) link.topExit (p.layout h).1 ntt ro
      (book 3) ap addr x18 _
      ((hmem_low 16 (by decide)).trans lo) ((hmem_low 24 (by decide)).trans hi)⟩
private theorem keep_frame {frames : List (Nat × Nat)} {a : MachineState}
    (first : MemEqOutside [generated] s a) (last : MemEqOutside frames a t) :
    MemEqOutside (generated :: frames) s t := by
  intro q hq
  apply (last q (fun r hr => hq r (List.mem_cons_of_mem _ hr))).trans
  apply first
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact hq _ (List.mem_cons_self ..)
def cacheSteps := preSteps + (steps 3+1+(12585545+3))
theorem initial_leaves (h : p.Fits) (hs2 : CodeAt p.image 0x5144#64 BootPack.s2SlotCode)
    (hlz : CodeAt p.image 0x538c#64 (Lz.lzLoopCode ++ LzSg.retCode))
    (hExt : CodeAt p.image 0x41d0#64 BootPack.f1ExtCode)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.leavesM (S2795.skSeedOf sk)) cacheSteps fun t ys k =>
      t.pc = 0x318c ∧ t.getReg .x2 = 0xfa0000 ∧ t.getReg .x3 = w (Lower.addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (Lower.addr 3) t ∧
      StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      MemEqOutside (generated :: SFit.treeFrame 3 false) s t ∧ k.blocks ≤ 380854 ∧ k.cycles ≤ preCycles+SFit.fresh 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,_,mem,pre⟩ := p.scatter_initial h hs2 hlz hExt lay code sk msg
  refine (SimRun.steps_then sa (Lower.leaves_run (p.link h).lower pre)).conseq (Nat.add_le_add_right hm _) ?_
  rintro t ys k ⟨c,⟨pos,reg,tree,book,staged,save,⟨sp,cap,fr⟩,blocks⟩,_,rfl⟩ _
  exact ⟨pos,sp.trans stack,reg,tree,book,staged,save,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩
open ShrincsGolfCandidate.S2795.Machine.Specs
theorem driver_of_children (h : p.Fits)
    (children : Sr.TopE.Select.Children p.image 0x3488 sp) : Lower.Driver p.image sp :=
  Sr.TopE.Select.signer (p.link h).picker children
theorem sparseTree_spec (h : p.Fits) (hs2 : CodeAt p.image 0x5144#64 BootPack.s2SlotCode)
    (hlz : CodeAt p.image 0x538c#64 (Lz.lzLoopCode ++ LzSg.retCode))
    (hExt : CodeAt p.image 0x41d0#64 BootPack.f1ExtCode)
    (hDisp : CodeAt p.image 0x4f28#64 Sr.Packed.dispCode)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3488 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (preSteps+(steps 3+1+(12585545+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x3484 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ MemEqOutside (generated :: (SFit.treeFrame 3 false ++ Lower.searchFrame)) s t ∧
        c.blocks ≤ 492598 ∧ c.cycles ≤ preCycles+SFit.layer 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,inp,mem,pre⟩ := p.scatter_initial h hs2 hlz hExt lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower hDisp (by rw [stack]; decide) link.route pre (by rw [stack]; exact p.driver_of_children h children)
  refine (SimRun.steps_then sa run).conseq (Nat.add_le_add_right hm _) ?_
  rintro t z k ⟨c,⟨picked,fit,cache,fr,blocks,cap⟩,_,rfl⟩ _
  rw [stack] at picked
  exact ⟨picked,fit,cache,p.inputs_keep h inp fr,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩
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
def MsUSpec (im runtime : Image) : Prop :=
  ∀ (s : MachineState) (l : Fin 4) (tree tr lf cr F : Nat) (ends : List (List Node)),
    s.pc = 0x3010 → l.val < 3 → tree < 2^64 → tr < 2^64 →
    lf < htN (l.val+1) → cr < htCarryT (l.val+1) →
    DataAt runtime.data (dataBase runtime) s → StagedEnds (Setup.plan l tree) s ends →
    s.getReg .x3 = W (Lower.addr l) → s.getReg .x12 = W tree →
    s.getReg .x10 = W (TAG_H_WOTS + (l.val+1)*2^8 + lf*2^12) →
    s.getReg .x11 = W tr → s.getReg .x28 = W cr → s.getReg .x29 = W (RO_META+128*(l.val+1)) →
    s.getReg .x2 = W F → F%8 = 0 → MS_TAB_END+64 ≤ F → F+144 ≤ 0xfa0000 →
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (Lower.price l)
      fun t y c => MemEqOutside (Lower.frame (Setup.plan l tree) F) s t ∧
        t.getReg .x2 = s.getReg .x2 ∧ DataAt runtime.data (dataBase runtime) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104568 ≤ Lower.price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (pair,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) pair ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1))
theorem search_data {im : Image} {s t : MachineState} {d : WalkPlan} {F : Nat}
    (hi : F+144 ≤ 0xfa0000) (lo : 0xfa0000 ≤ dataBase im)
    (bound : dataBase im+im.data.length = MEMORY_BYTES)
    (data : DataAt im.data (dataBase im) s) (fr : MemEqOutside (Lower.frame d F) s t) :
    DataAt im.data (dataBase im) t := by
  intro i hi'
  refine (fr _ ?_).trans (data i hi')
  unfold MEMORY_BYTES at bound
  rw [bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨_,width,lim,_,last⟩ := d.bounds
  simp [Lower.frame,UB,rootRange,Twins.ranges,Twins.cell,stateAddr]
  omega
theorem msU (p : Starts.Parts) (h : p.Fits) : MsUSpec p.image p.runtime := by
  intro s l tree tr lf cr F ends pos hl _ _ le carry data staged reg word header parent value rowAddr sp al lo hi
  obtain ⟨_,ro,book⟩ := p.data_at h data
  obtain ⟨_,tables,_,clip⟩ := p.table_at h data
  have a : Lower.Parent s (Lower.parent l tr lf cr) := ⟨header,parent,value,rowAddr,rfl,ro,tables,clip⟩
  have run := Lower.msU_run (p.link h).lower pos hl le carry reg (book l) a staged sp al lo
    (hi.trans (by decide)) word
  refine run.conseq le_rfl ?_
  rintro t y c ⟨fr,stack,count,cap,post⟩ _
  have base : 0xfa0000 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (by decide : 0xfa0000 ≤ 0xfa2660).trans
      (Link.linked (Link.conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  exact ⟨fr,stack,search_data hi base (p.layout h).2 data fr,count,cap,post⟩
end ShrincsGolfCandidate.S2769.Machine.Sr.UO
