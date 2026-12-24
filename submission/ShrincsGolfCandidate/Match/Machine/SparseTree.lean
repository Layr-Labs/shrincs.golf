-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-18 by Kasimir. Link the clipped signer offer and preserve its static table frame.
-- Modified 2026-12-17. Use PiHiker's shared conversion and call sites from PR 1002 and supply the relocated fold code to PR 1008 startup.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 6,760 words (RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a) appended) with the 2,400-byte stored segment at 0xfff6a0.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 6,732 words (the loop of PR 996's generator appended) with the 3,024-byte stored segment at 0xfff430.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Use the compact read-only data layout. Load the twiddle center at offset 24152. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
-- Modified 2026-12-16 (Yukon, packed data): the signer starts from the packed data segment (5,040 bytes at 0xffec50); sizes, data base and the zero gap below it.
-- Modified 2026-12-16 (Yukon, two unpack passes): the packed data segment is 4,384 bytes at 0xffeee0; sizes, data base and the zero gap from the table base.
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.DpLink
import ShrincsGolfCandidate.Match.Machine.PairedDpGen
set_option debug.skipKernelTC true

/-! # Signer transform and top cache

The coefficient PRF and conversion return via x1. The caller supplies the
table address in x3 and the tree in x18. Each transform preserves x7 (the
coset index), x8 (the table) and x2. Copy the full padded output before
the following transform overwrites the work cells. -/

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

abbrev pc (l : Fin 4) (off : Nat := 0) := w (0x37ac+132*l.val+off)
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) := if j = cosets l then pc l 128 else pc l 28

def resetCode : List (BitVec 32) := [0x00018413#32,0x00000393#32]
shrincs_block resetBlock := symRun {} resetCode 0x1000#64 2

def launch (l : Fin 4) : List (BitVec 32) :=
  ![[0x00000437#32,0x00140413#32,0x09a00993#32,0xc29fd0ef#32],
    [0x00001437#32,0x00140413#32,0x13b00993#32,0xba5fd0ef#32],
    [0x00002437#32,0x00140413#32,0x08d00993#32,0xb21fd0ef#32],
    [0x00003437#32,0x00140413#32,0x0a600993#32,0xa9dfd0ef#32]] l

shrincs_block launch0 := symRun {} (launch 0) 0x000037ac#64 4
shrincs_block launch1 := symRun {} (launch 1) 0x00003830#64 4
shrincs_block launch2 := symRun {} (launch 2) 0x000038b4#64 4
shrincs_block launch3 := symRun {} (launch 3) 0x00003938#64 4

def convert (l : Fin 4) : List (BitVec 32) :=
  ![[0xc89fd0ef#32],
    [0xc15fd0ef#32],
    [0xba1fd0ef#32],
    [0xb2dfd0ef#32]] l

shrincs_block convert0 := symRun {} (convert 0) 0x000037bc#64 1
shrincs_block convert1 := symRun {} (convert 1) 0x00003840#64 1
shrincs_block convert2 := symRun {} (convert 2) 0x000038c4#64 1
shrincs_block convert3 := symRun {} (convert 3) 0x00003948#64 1

def args (l : Fin 4) : List (BitVec 32) :=
  ![[0x20000513#32,0x13200593#32,0x00038613#32,0x000066b7#32,0xe5868693#32,0x00d406b3#32,0x825fd0ef#32],
    [0x40000513#32,0x27300593#32,0x00038613#32,0x000066b7#32,0xe5868693#32,0x00d406b3#32,0xfa0fd0ef#32],
    [0x20000513#32,0x11800593#32,0x00038613#32,0x000066b7#32,0xe5868693#32,0x00d406b3#32,0xf1cfd0ef#32],
    [0x20000513#32,0x14900593#32,0x00038613#32,0x000066b7#32,0xe5868693#32,0x00d406b3#32,0xe98fd0ef#32]] l

shrincs_block args0 := symRun {} (args 0) 0x000037c8#64 7
shrincs_block args1 := symRun {} (args 1) 0x0000384c#64 7
shrincs_block args2 := symRun {} (args 2) 0x000038d0#64 7
shrincs_block args3 := symRun {} (args 3) 0x00003954#64 7

def cursors (l : Fin 4) : List (BitVec 32) :=
  ![[0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32],
    [0x00048337#32,0x0004e2b7#32,0x00006e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32],
    [0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32],
    [0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32]] l

shrincs_block cursors0 := symRun {} (cursors 0) 0x000037e4#64 6
shrincs_block cursors1 := symRun {} (cursors 1) 0x00003868#64 6
shrincs_block cursors2 := symRun {} (cursors 2) 0x000038ec#64 6
shrincs_block cursors3 := symRun {} (cursors 3) 0x00003970#64 6

def advance (l : Fin 4) : List (BitVec 32) :=
  ![[0x00138393#32,0x01500293#32,0xfa5390e3#32],
    [0x00138393#32,0x01600293#32,0xfa5390e3#32],
    [0x00138393#32,0x01500293#32,0xfa5390e3#32],
    [0x00138393#32,0x01200293#32,0xfa5390e3#32]] l

shrincs_block advance0 := symRun {} (advance 0) 0x00003820#64 3
shrincs_block advance1 := symRun {} (advance 1) 0x000038a4#64 3
shrincs_block advance2 := symRun {} (advance 2) 0x00003928#64 3
shrincs_block advance3 := symRun {} (advance 3) 0x000039ac#64 3

abbrev finishTop := 0xf08ff06f#32

def block (l : Fin 4) :=
  launch l ++ (convert l ++ (resetCode ++ (args l ++ (cursors l ++ (TreeT.Scatter.code ++ advance l)))))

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
  copy : CodeAt im (pc l 56) (cursors l)
  move : CodeAt im (pc l 80) TreeT.Scatter.code
  next : CodeAt im (pc l 116) (advance l)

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
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = pc l 56 ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have eq : s.getReg .x8 + w Ntt.twiddleOffset = w (ro+Ntt.twiddleOffset) := by
    rw [base,w,w,bv_ofNat_add]
  fin_cases l
  · exact ⟨_,symRun_sound args0 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound args1 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound args2 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound args3 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem copy_base (hc : Placed im l) (hp : s.pc = pc l 56) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 6 9 t ∧ t.pc = pc l 80 ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x5 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧
      RegsPreserved [.x5,.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have eq : s.getReg .x7 * w (24*size l) + w 0x50000 = w (dst l j) := by
    rw [idx,w,w,w,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1
    unfold dst
    ac_rfl
  fin_cases l
  · exact ⟨_,symRun_sound cursors0 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound cursors1 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound cursors2 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound cursors3 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem next_coset (hc : Placed im l) (hp : s.pc = pc l 116) (idx : s.getReg .x7 = w j)
    (hj : j < cosets l) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      RegsPreserved [.x5,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have add : s.getReg .x7 + 1#64 = w (j+1) := by
    change s.getReg .x7 + w 1 = _
    rw [idx,w,w,bv_ofNat_add]
  have atEnd : s.getReg .x7 + 1#64 = w (cosets l) ↔ j+1 = cosets l := by
    rw [add,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  fin_cases l
  · refine ⟨_,symRun_sound advance0 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance0.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,symRun_sound advance1 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance1.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,symRun_sound advance2 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance2.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,symRun_sound advance3 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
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

theorem scatter (hc : Placed im l) (hj : j < cosets l) (hp : s.pc = pc l 80)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x5 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = pc l 116 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := TreeT.Scatter.loop hc.move (size l - 1) hp src out
    (by rw [eq]; exact stop) (by decide) (by unfold dst; omega)
    (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
  rw [eq,show pc l 80 + 36 = pc l 116 by fin_cases l <;> rfl] at run
  exact run

theorem coset_run (hc : Placed im l) (addr : Keygen.Table ro) (hj : j < cosets l)
    (h : State l ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+19)) t ∧
      MemEqOutside frame s t ∧ State l ro X (j+1) sp t := by
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show pc l 56 &&& ~~~1#64 = pc l 56 by fin_cases l <;> rfl] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  obtain ⟨u,bu,up,src,stop,out,ur,um⟩ := copy_base hc bp bj
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  obtain ⟨t,vt,tp,tj,tr,tm⟩ := next_coset hc vp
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
  · change 7 + Ntt.transformCycles l j + 9 + 9*size l + 3 = _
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
      else (![389705,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+19))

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
    cycles l = (![17019432,55671882,15518751,17317071] : Fin 4 → Nat) l := by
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
      t.pc = pc l 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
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
    (h : CodeAt (convertImage body extra) (pc l) (block l)) :
    Placed (convertImage body extra) l := by
  obtain ⟨start,q⟩ := Fold91.split_code h
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨reset,q⟩ := Fold91.split_code q
  obtain ⟨arg,q⟩ := Fold91.split_code q
  obtain ⟨copy,q⟩ := Fold91.split_code q
  obtain ⟨move,next⟩ := Fold91.split_code q
  refine ⟨(Link.linked (conversions body) extra he ha).1,coefPrf_code (conversions body) extra,
    coefPrf_ret (conversions body) extra,coefConvert_code body extra l,
    coefConvert_init body extra,coefConvert_digits body extra,coefConvert_ret body extra,
    start,?_,?_,?_,?_,?_,?_⟩
  · fin_cases l <;> exact call
  · fin_cases l <;> exact reset
  · fin_cases l <;> exact arg
  · fin_cases l <;> exact copy
  · fin_cases l <;> exact move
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

shrincs_block topJump := symRun {} [finishTop] 0x39b8#64 1

theorem top_scatter (hc : Placed im 3) (jump : CodeAt im (pc 3 128) [finishTop])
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
  · change c.cycles + 1 + 61054052 ≤ SFit.fresh 3
    rw [cyc,prices]
    decide

/-- The caller supplies one exit word per lower tree. T3 always continues
at the cache loop. All four blocks have the same size, including exit. -/
def drivers (exit : Fin 3 → BitVec 32) (rest : List (BitVec 32)) :=
  block 0 ++ ([exit 0] ++ (block 1 ++ ([exit 1] ++ (block 2 ++ ([exit 2] ++
    (block 3 ++ ([finishTop] ++ rest)))))))

def boot : List (BitVec 32) := [0x00010193#32,0x00fa0137#32,0x00000913#32,0xf71ff06f#32]
abbrev bootJump := 0x2ed0106f#32

structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  exit : Fin 3 → BitVec 32
  rest : List (BitVec 32)
  extra : List Byte

namespace Parts
variable (p : Parts)

def batchTail := [0x2240006f#32] ++ drivers p.exit (boot ++ p.rest)
def tail := Lower.route p.stop (Sr.TopE.Select.code 0xf2dff06f p.batchTail)
/-- Layout used in memory after coefficient initialization. -/
def runtime := Lower.image p.scan p.batch bootJump p.fail p.win p.tail p.extra

def suffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData))

/-- 4-word LZ77 unpack preamble at `0x7dc8`: sets `x10 = x2 + 2 = 0xfff342`, `x11 = 0xffde20`, `x12 = 0x1000000`. -/
def sgLzPre : List (BitVec 32) := [
  0x00210513#32, 0x00ffe5b7#32, 0xe2058593#32, 0x01000637#32
]

/-- 29-word signer boot glue placed at `0x7e40` (after `sgLzPre ++ Lz.lzLoopCode`). -/
def sgGlue : List (BitVec 32) := [
  0x00ffe537#32, 0xe2050513#32, 0x00fea5b7#32, 0xcc058593#32, 0x10400613#32, 0x060000ef#32,
  0x00ff25b7#32, 0x56858593#32, 0x00600613#32, 0x050000ef#32,
  0x00ff35b7#32, 0x97058593#32, 0x26400613#32, 0x040000ef#32,
  0x00050113#32, 0x00ff4537#32, 0xc9050513#32, 0x02a00613#32, 0x00700693#32, 0x00008f37#32, 0x04800f93#32, 0xed8f90ef#32,
  0x03500613#32, 0x00600693#32, 0xeccf90ef#32,
  0x00410a13#32, 0x00008ab7#32, 0x1c0a8a93#32, 0x1b80006f#32
]

/-- 3-word signer boot exit placed at `0x8394` (sets `x2 = 0xfe9cc0`, jumps to NTT driver `0x1604`). -/
def sgExit : List (BitVec 32) := [
  0x00fea137#32, 0xcc010113#32, 0xa68f906f#32
]

/-- Combined signer boot stage: 4-word LZ preamble, 26-word LZ loop, 29-word glue, 195-word DP generator, 117-word rank generator, 3-word exit. -/
def sgBootCode : List (BitVec 32) :=
  sgLzPre ++ Lz.lzLoopCode ++ sgGlue ++ PairedDpGen.dpCode ++ RankBoot.sgCode ++ sgExit

theorem sgBootCode_length : sgBootCode.length = 374 := by
  simp only [sgBootCode, List.length_append,
    show sgLzPre.length = 4 from rfl,
    show Lz.lzLoopCode.length = 26 from rfl,
    show sgGlue.length = 29 from rfl,
    PairedDpGen.dpCode_length,
    RankBoot.sgCode_len,
    show sgExit.length = 3 from rfl]

/-- Uncompressed 8,672-byte packed signer data unpacked in place to `[0xffde20, 0x1000000)` before `sgGlue`. -/
def signDataPacked : List Byte :=
  (Mid.dataBytes ++ WDp.Dual.metadata) ++
  (Mid.Pack.literals ++ Mid.Clip.constants) ++
  ((Lower.books ++ fTables) ++ offerBytes) ++
  ((FoldGen.descBytes FoldGen.descOdd ++ FoldGen.descBytes FoldGen.descEven) ++ List.replicate 4 (0#8)) ++
  (PairedDpGen.dpDesc ++ List.replicate 16 (0#8)) ++
  RankBoot.sgCompact

theorem signDataPacked_length : signDataPacked.length = 8672 := by
  simp only [signDataPacked, List.length_append, List.length_replicate,
    Mid.bytes_len, WDp.Dual.metadata_len, Mid.Pack.lit_len, Mid.Clip.const_len,
    Lower.books_length, fTables_length,
    show offerBytes.length = 32 from rfl,
    show (FoldGen.descBytes FoldGen.descOdd).length = 18 from rfl,
    show (FoldGen.descBytes FoldGen.descEven).length = 18 from rfl,
    PairedDpGen.dpDesc_length, RankBoot.sgCompact_len]

def sgLzNat : Nat := 0x2d00082204c0912a0008252700082524000825210008251e0008251b000825180008253f210823120008250f0008250c000825090028210468921d4293044092213a91043092ffffc8d0b11788150719209a32c30e6503392406150000fa0eec0efa01091910977ff5a2cba9ee830619089601009806222de0010c88988022e420cc38426bc456c06c0000a0746084304fbb4d0189825df491171b22986f507903012b00d763020100a806231c0051259c008026010098d12340000100c00f240100b011969401009e2aff6e0280210a70920622288001118898131000ff81b8d23818d8b39fdef400009be01d11e644b94bacf7fd0e40071d1b22a46f4c3503af2cddb70180258e0008252b0008259f2090291f6f911825000a35ffb3b005182188000ac89540256025ffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d1a1b225cadf9a00318250c000824b7e001153495bb000825360007309814b09dbb240900b42209e01600050fe05c07048f04290c2210226ae85e3f0314220233229962fd14e5069967cb03f5a4ad13cc376100042bdf1712389415d09320c6318c6301046318083188430c202282210c64020c2418c411080101082108c42088640214842908428c42010422181f42118c210088840884219906020c642a4e5314850294842148421085031464211f4e92906201955451463199580045150051515500004155564410140501a555551f4140501a41b956a5641941a41b55795ea95a51b403c81a8728186b21102024104804036321494410080080091049489251249001100120028924a689149224a241448052101f0a68926244b49a22522494c904c4400b4406895513062145656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d0921f649244909249224a070b2112000522220013219249a492249b6906052324924db6d249249b370a4924936e3692124904920028900a364929d6892e221e0e61920120080604021022082106010302090507060501020209030607070203001100110c09020304090006081f1c9791042517ffff3fd77f0501bba318206f0201bc1604082156001021e420383625020000540678214e0200ef0403018c04087421240200d5031821d5020336031822ba001821ba03032f031822a0001821a002032803182285001821850303220318226b0018216b02031b0318225000182150030314031822361203003602030e36320960211303001b0303073623020003020cc821800438350e0201b7000808211021eb010338031022d1000335031022b701032e0310229d000328031022830103210310226900031b0310224f0103140310223500030e351002001b0103073501020e022210232a5f0200d21503322a850200018f05322b4f0200d31403322b840200be1803301f1022a917032b031022941803250310227f1703200310226a18031b03102255170316031022401803100310222b17030b2b870200161803062b7802000207118f2326381448e63803470f6609198693122147492559e74902580f7709150c93292606d8930cc09610589612f09698230280a940228800071a956c0004c0a1312a0280a24022780009249ba4010280a10240a6b8231024a2700109249a3c01402d5f200440a8061093d8000723a26c0109248dc60102809e3f00702d04c0980c509403c0950c00024099982328240d80931178a30240a9402a0240ff0440f80440bc013500008025aa00402592000240a10e2096403200c8014024a2000924942e01402e05000200a80bf493480040249e000924935c01402d0015010200a806223ef8012a249c0009248b7d01024099382393000f389802409d06f0944025ec000200990240960623de000e20980cf89d0200a70d70960200fd0200e70c209601320b90924022bb004025d1d001182d03000d6b98403208a8924022b70040259500402e06000c209840320488014024b5000924910401402d001d01102c0d289a8f23200007239fb40109248952d002d02c0314010c20980623a00007241b002925aeb0014024dc00092483dd50021825b00009255e006f26792c14002a250c880140248c0009247bab30021825af250d1d010c2098392388254380013924d59801402430254027040050252557010c20980c3096692a08259e000bdf970b55980631933d1f0108246620403cf126402659c001402d640009609807309609609a970090224f2038310102e49209e0912ae00105339806239c0040421923dabf200096aea006402d2721402a02700140334e004022b8e0009634c00540250d0008254e00402c1a40010920a44022af20008e35400540258c0008251900592b403627004022ac00008bfe10050a6c9440272700802c16b00108e0a44021da004921888901802608e0a4001e000208e0a440220a659184c940020c25a0005830038893e00008e0a44022054591823b4002972400da0108e09809a09a666001332808e09a40226c00007f0804602224004921220008e0a30119700208e0a44021d92c00007aa28006076c9405dd019f2e0809930551013a330920320000d80340250d231c5c00029f2e75269f330ea0912c227000662767260d0001572adad28802072398ec00020640b70f2321000264924020a8af40020640b03e324021b000c0219ed740020640c44022a8c000992340050640ab001360020640a4402268c000944b40054c257c000640a3002710020640a44021af28c0008f69052022dc22fa000640a164215b40013329a6294022e0c00089b5400504d4940248010640a3009d58020640a4402260c00084ca8005064095ef000640a41110010640a44021ae20c0007c8640060640953a000640a44320010640a422006c21a0c0010640970028140203a0a10d2a0640a12c2170000571951026064093062113e2da0203a89438b8010640949b0008256620403b03a0920f2340262d00402d049492082b4800402b0e4e011324c011010324924020ab24500201d396056195e000404203204022eb004021815001402d0c21402a0168014033f0004022ea8000a86ad005402509000825f000402c0ca8010320a4402380009c8d50044025510003e09804ac9a403578004021b3db00009c349006572540267800802c0b180102e0a44022eb00009701048026470002a0a5480002e0a44022ab0000926f50054c25f32102a0a10021e80202e0a440226b00008e320402a09500d9014b290d25036000005a50050825340002e09c4021b2350000888d5006082136005721420002a0a3009ab00202e0a44022b5000083b7d00502a095de0002a0a40b3f9202e0a24021b17500007bb7b0064d240ccd0102a0a305db01e033fb2012006c21f5000102a09700257f00039f2f05a00102a0ab2c2270000a235a00102703200e0008230f7534020823b40978020823b0ef60026827072448000825c000402b0d40016428afc7a000a7be50060148984c26020c9a09d80101334023c0219de6500217253f0008258000402c0b680140320f204021af37a00098320540264900a5270f27e82212e80140321b204022c021937850024c25790008253422f52924e001403230004023c0218edc01402220000421ec004b2975295af00140320f204021ae77a000892d5006972402460108250800cd2c9c400140320b204022f7a000844b5005402403e8018b268d2b020968024032ef204022b7a0007c25b0054d240d0901672610284000000612d8050131092102006c2137a00140243520042026df010825c6200b270480010c291000012b06c7912c2370000a234800102703200a003824c954010823afc798021823ad3320024021f3fba89cca254052ae35c56ae50c1023017ed00003b7211807088003012200147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb091f13e117cea1b51f2d1b49602e0b035fab04360100010343a8042e0101010438020001031ba8042a010201042c020101014ea802eba2042a010301042c020201042c0301016e3602a3a4042a2520042c8520042c030201042c0401010434050001024fa8042a010501042c020401042c0120042c7520043005010104380600030204370007010430010601042c020501042c030401042c040301042c0502010434492002000443000801043801070104300206010430030501043004040104300503010434060201020443010801043c020701043803060104340405010434050401043406030101210367c201000434010001034ba502000434010101021aa804323320043401020104340201010434f22204324b200434ad20043402020104340301010236025fa5050004340104010434052004347d200434040101043405000101e3a8043201050104340204010434030301043404020104385520043ced200200043300070104340106010434020501043403040104340403010434050201044006010102043b00080104300107010430020601042c030501042c0404010430050301043700060200030000
def sgAllNat : Nat := 0x2d00000300110c092a000003000608082700000300060808240000030006080821000003000608081e000003000608081b000003000608081800000300060808150000030006080812000003000608080f000003000608080c00000300060808090000030006080805000004050706060100000408080604ffffc8d0b11788150000000000017ed00000000332c30e6500000000000106150000fa0eec0efa010000000000147c6f007ff5a2cba9ee830000003ffff9398d2aff6eb000ff7b200000000000002de000000000000001380000000000ff6eb0cc38426bc456c06c0000a0746084304fbb4d0189825df49100000001986f50790000000000000000000000000000d763000000000000018e000000000000002b0000000000000016000000000000001c000000000000019c000000000000000935ffb3b000ffc1880000000000002b4000000000000002000000000000ffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d000000015cadf9a00000000000000001000000000000b7e000000000000001bb000000000000003600000000000000150000000000000013000000000000020000000000000000092aff6eb000ff7b20000000000000288000000000000003c00000131000ff81b8d23818d8b39fdef400009be01d11e644b94bacf7fd0e400700000001a46f4c350000000000000002000000000000ddb7000000000000018e000000000000002b0000000000000016000000000000000900000000000003e0000000000000000a35ffb3b000ffc18800000000000025e000000000000002000000000000ffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d000000015cadf9a0000000000000000c000000000000b7e000000000000001bb000000000000003600000000000000150000000000000000000000000000020000000000000000090000000009e01600050fe05c13cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376162fd14e56ae85e3f13cc37610233229962fd14e5069967cb03f5a4ad13cc376100042bdf000003600000000000000420c6318c6301046318083188430104221882210c64020c2418c411080101082108c42088640214842908428c420104221842118c210088840884219906020c642a4e5314850294842148421085031464214e92906201955451463199580045150051515500004155564410140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a8728249249104924104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b4406895565565645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224a24924912d249249222d249249249a492249b6924924db6d224924db6d249249b370a4924936e3692124904920028900a364929d6892e220000050008080806040102020905070606010302090507060501020209030607070203001100110c0902030409000608080000ffff3f17ffff3f17ffff3fd77f00000000000000000000000000000000000000000038356f0201bc16033836560200ef1503383625020000540438354e0200ef0403018c04033835240200d5120300d502033636320200ba130300ba03032f36230200a0120300a0020328363202008513030085030322362302006b1203006b02031b36320200501303005003031436230200361203003602030e363202001b1303001b030307362302000302010000800438350e0201b700033835100200eb01033835010200d100033535100200b701032e350102009d0003283510020083010321350102006900031b351002004f010314350102003500030e351002001b0103073501020001000100018f05322a5f0200d21503322a850200018f05322b4f0200d31403322b840200be1803302b780200a917032b2b870200941803252b7802007f1703202b8702006a18031b2b780200551703162b870200401803102b7802002b17030b2b870200161803062b7802000207010000000026381448e63803470f66000500030002000047492559e74902580f7700050004000200000000000000113d1f000000000013e2da00000000000f7534000000000014c95400000000000002000000000000000000000000000000000000000000000000480000000000a2880000000000009c6cd00000000000000000000000000000000300000000000001000000000000000000000000000000001000000000000000c80000000000a2780000000000009ba4d00000000000000001000000000000000500000000000000800000000000000000000000000000001000000000000002d00000000000a2700000000000009a3cd00000000000000001000000000000001200000000000000400000000000000000000000000000001000000000000031d80000000000a26c0000000000008dc6d00000000000000001000000000000013f000000000000002000000000000000a00000000000001b00000000000000124800000000009f0c0000000000008b7dd000000000000001b0000000000000007500000000000000100000000000000000000000000000020000000000000022b000000000009eec0000000000008952d0000000000000002000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f00000000000001000000000000000000000000000000000000000000000000480000000000a0aa0000000000009492d00000000000000000000000000000000300000000000000800000000000000000000000000000001000000000000000c80000000000a0a2000000000000942ed00000000000000001000000000000000500000000000000400000000000000000000000000000001000000000000003480000000000a09e000000000000935cd0000000000000000100000000000000150000000000000020000000000000000000000000000000100000000000003ef80000000000a09c0000000000008b7dd000000000000000010000000000000193000000000000001000000000000000a00000000000001b0000000000000022b000000000009eec0000000000008952d000000000000001b000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000008000000000000000000000000000000000000000000000004800000000009fbb00000000000091d1d00000000000000000000000000000000300000000000000400000000000000000000000000000001000000000000000f000000000009fb70000000000009195d000000000000000010000000000000006000000000000002000000000000000000000000000000010000000000000048800000000009fb50000000000009104d00000000000000001000000000000001d0000000000000010000000000000000000000000000000100000000000007b2000000000009fb40000000000008952d000000000000000010000000000000314000000000000000800000000000000a00000000000001b00000000000000aeb000000000009edc00000000000083dd5000000000000001b0000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b038c000a8af4000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000220000b028c0009ed740000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000220000afa8c000992340000000100000004900000000000000400000000000000000000001000000136000000000000000000000000000000000000000002000220000af68c000944b40000000100000007c00000000000000200000000000000000000002000000271000000000000000000000000000000000000000003000220000af28c0008f694000000020000000fa000000000000001000000000000000000000048000005b4000000000000000100000000000000000000000004000220000aee0c00089b5400000004800000248000000000000000800000000000000000000100000009d5800000000000000000000000000000000000000005000220000ae60c00084ca8000000100000003ef00000000000000040000000000000000000010000002111000000000000000000000000000000000000000006000220000ae20c0007c86400000010000000d3a00000000000000020000000000000000000040000006432000000000000000000000000000000000000000007000220000ada0c000700000000004000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b038b80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b4098000ab2d500000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b4098000ab2450000000000000000300000000000001e00000000000000000000000100000016800000000000000000000000000000000000000000000120000b3eb8000a881500000000100000009000000000000001000000000000000000000001000000168000000000000000000000000000000000000000010f0120000b3ea8000a86ad0000000010000000900000000000000f000000000000000000000001000000ca800000000000000000000000000000000000000001000120000b3db80009c8d500000000100000051000000000000000800000000000000000000001000000b1800000000000000000000000000000000000000002078120000b3db00009c34900000000100000047000000000000007800000000000000000000020000000b1800000000000000000000000000000000000000002000120000b2eb0000970150000000200000004700000000000000400000000000000000000001000000124800000000000000000000000000000000000000003000120000b2ab0000926f5000000010000000750000000000000020000000000000000000000200000021e800000000000000000000000000000000000000004000120000b26b00008e325000000020000000d9000000000000001000000000000000000000036000005a5000000000000000340000000000000000000000005000120000b2350000888d500000003600000242000000000000000800000000000000000000100000009ab000000000000000000000000000000000000000006000120000b1b5000083b7d000000100000003de00000000000000040000000000000000000010000002000800000000000000000000000000000000000000007000120000b17500007bb7b00000010000000ccd00000000000000020000000000000000000040000005dbd800000000000000000000000000000000000000008000120000b0f50000700000000004000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b409780000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000afc7a000a7be5000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000020000afb7a0009de650000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000020000af37a00098325000000010000000490000000000000040000000000000000000000100000012e800000000000000000000000000000000000000002000020000aef7a00093785000000010000000790000000000000020000000000000000000000200000024e000000000000000000000000000000000000000003000020000aeb7a0008edc5000000020000000ec000000000000001000000000000000000000040000005af000000000000000000000000000000000000000004000020000ae77a000892d500000004000000246000000000000000800000000000000000000100000009c4000000000000000000000000000000000000000005000020000adf7a000844b5000000100000003e800000000000000040000000000000000000010000002096800000000000000000000000000000000000000006000020000adb7a0007c25b00000010000000d090000000000000002000000000000000000004000000612d800000000000000000000000000000000000000007000020000ad37a00070000000000400000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000afc7980000000000ad33200000bbf3fba89cca254052ae35c56ae50000000000017ed000000003180708800000000000147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602e0000010800000108000001080000010800000108000001080000010800010008000100080001000800010008000100080001000800010008000002070000020700000207000002070000020700000207000101070001010700010107000101070001010700020007000200070002000700020007000200070002000700020007000003060000030600000306000003060000030600000306000102060001020600010206000102060002010600020106000201060002010600030006000300060003000600030006000300060003000600000405000004050000040500000405000004050001030500010305000103050001030500020205000202050002020500020205000301050003010500030105000301050004000500040005000400050004000500040005000400050000050400000504000005040000050400000504000104040001040400010404000104040002030400020304000203040002030400030204000302040003020400030204000401040004010400040104000401040005000400050004000500040005000400050004000500040000060300000603000006030000060300000603000006030001050300010503000105030001050300020403000204030002040300020403000303030003030300030303000303030004020300040203000402030004020300050103000501030005010300050103000501030006000300060003000600030006000300060003000600030006000300000702000007020000070200000702000007020000070200000702000106020001060200010602000106020001060200020502000205020002050200020502000304020003040200030402000304020004030200040302000403020004030200050202000502020005020200050202000601020006010200060102000601020006010200060102000008010000080100000801000008010000080100000801000008010000080100000801000008010001070100010701000107010001070100010701000107010001070100020601000206010002060100020601000206010003050100030501000305010003050100030501000404010004040100040401000404010004040100050301000503010005030100050301000503010006020100060201000602010006020100060201000602010001080000010800000108000001080000010800000108000001080000010800000108000001080000020700000207000002070000020700000207000002070000020700000207000003060000030600000306000003060000030600000306000003060000040500000405000004050000040500000405000004050000050400000504000005040000050400000504000005040000060300000603000006030000060300000603000006030000000008000000080000000800000008000000080000000800000008000000080000010700000107000001070000010700000107000001070001000700010007000100070001000700010007000100070000020600000206000002060000020600000206000002060001010600010106000101060001010600010106000101060002000600020006000200060002000600020006000200060000030500000305000003050000030500000305000003050001020500010205000102050001020500010205000102050002010500020105000201050002010500020105000201050003000500030005000300050003000500030005000300050000040400000404000004040000040400000404000004040001030400010304000103040001030400010304000103040002020400020204000202040002020400020204000202040003010400030104000301040003010400030104000301040004000400040004000400040004000400040004000400040000050300000503000005030000050300000503000005030001040300010403000104030001040300010403000104030002030300020303000203030002030300020303000203030003020300030203000302030003020300030203000302030004010300040103000401030004010300040103000401030005000300050003000500030005000300050003000500030000060200000602000006020000060200000602000006020001050200010502000105020001050200010502000105020002040200020402000204020002040200020402000204020003030200030302000303020003030200030302000303020004020200040202000402020004020200040202000402020005010200050102000501020005010200050102000501020005010200060002000600020006000200060002000600020006000200060002000600020000070100000701000007010000070100000701000007010001060100010601000106010001060100010601000106010002050100020501000205010002050100020501000205010003040100030401000304010003040100030401000304010004030100040301000403010004030100040301000403010005020100050201000502010005020100050201000502010006010100060101000601010006010100060101000601010006010100060101000601010000080000000800000008000000080000000800000008000000080000000800000107000001070000010700000107000001070000020600000206000002060000020600000206000003050000030500000305000003050000040400000404000004040000040400000503000005030000050300000503000005030000060200000602000006020000060200000602000006020000060200

private theorem sgLzNat_lt : sgLzNat < 2 ^ (8 * 3264) := by decide +kernel

private theorem sgLz_run :
    Lz.lzRun 8672 1027 (sgLzNat <<< (8 * 5408)) 5410 0 = some sgAllNat := by decide +kernel

private theorem sgAll_match : Lz.bytesMatch signDataPacked sgAllNat 0 = true := by decide +kernel

/-- LZ77-packed signer data segment (3,264 bytes at `0xfff340 .. 0x1000000`). -/
def signDataLz : List Byte := Lz.natBytes 3264 sgLzNat

theorem signDataLz_length : signDataLz.length = 3264 := Lz.natBytes_length _ _

/-- Packed signer image: word 0 jumps to `sgBootCode` at `0x7dc8`, which LZ77-unpacks
    `signDataLz` from `0xfff340` to `[0xffde20, 0x1000000)` and synthesizes the full runtime tables. -/
def image : Image :=
  ⟨PairedDpGen.sgEntryWord :: (p.runtime.code.drop 1 ++ sgBootCode), signDataLz⟩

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
  words : p.rest.length = 4351
  stored : p.extra.length = 36016
  concrete : p.extra = Mid.Pack.pool
  tailword : ∃ xs : List (BitVec 32), xs.length = 3985 ∧ p.rest = xs ++ Mid.Pack.core

theorem length : p.tail.length = 339+p.rest.length := by
  have n (l : Fin 4) : (block l).length = 32 := by fin_cases l <;> rfl
  simp only [tail,Lower.route,Sr.TopE.Select.code_length,batchTail,drivers,List.length_append,List.length_cons,List.length_nil,n,show boot.length = 4 from rfl]
  omega

theorem bound (h : p.Fits) :
    Lower.At p.runtime ∧ p.runtime.byteSize = 193672 ∧ p.runtime.Valid ⟨2753⟩ layout69 := by
  obtain ⟨xs,n,eq⟩ := h.tailword
  let q : Parts := { p with rest := xs }
  have len : q.tail.length = 4324 := by
    rw [q.length]
    change 339+xs.length = 4324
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

structure LinkAt (im : Image) : Prop where
  lower : Lower.At im
  route : CodeAt im 0x3480 p.tail
  picker : CodeAt im 0x3488 (Sr.TopE.Select.code 0xf2dff06f p.batchTail)
  children : CodeAt im 0x37a8 [0x2240006f#32]
  transform : ∀ l, Placed im l
  lowerExit : ∀ l : Fin 3, CodeAt im (pc ⟨l.val,by omega⟩ 128) [p.exit l]
  topExit : CodeAt im (pc 3 128) [finishTop]
  entry : CodeAt im Sr.UO.startPC [bootJump]
  beginAt : CodeAt im 0x39bc boot
  rest : CodeAt im 0x39cc p.rest

theorem runtime_link (h : p.Fits) : p.LinkAt p.runtime := by
  have bound : 1815+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  have lower := (p.bound h).1
  obtain ⟨_,_,_,_,entry,_,_,route⟩ :=
    Lower.linked p.scan p.batch bootJump p.fail p.win p.tail p.extra h.space bound
  obtain ⟨_,_,sel⟩ := Lower.routed lower route
  have pick : CodeAt p.runtime 0x3488 (Sr.TopE.Select.code 0xf2dff06f p.batchTail) := sel
  have next := (Sr.TopE.Select.install pick (stop := 0x3484)
    ⟨BitVec.ofNat 21 (2^21-212),rfl,rfl⟩).2
  obtain ⟨children,start⟩ := Fold91.split_code next
  change CodeAt p.runtime 0x37ac (drivers p.exit (boot ++ p.rest)) at start
  obtain ⟨b0,q⟩ := Fold91.split_code start
  obtain ⟨e0,q⟩ := Fold91.split_code q
  obtain ⟨b1,q⟩ := Fold91.split_code q
  obtain ⟨e1,q⟩ := Fold91.split_code q
  obtain ⟨b2,q⟩ := Fold91.split_code q
  obtain ⟨e2,q⟩ := Fold91.split_code q
  obtain ⟨b3,q⟩ := Fold91.split_code q
  obtain ⟨e3,last⟩ := Fold91.split_code q
  obtain ⟨startBoot,rest⟩ := Fold91.split_code last
  refine ⟨lower,route,pick,children,fun l => ?_,fun l => ?_,e3,entry,startBoot,rest⟩
  · rw [p.image_eq]
    apply placed _ _ (p.data_fit h).1 (p.data_fit h).2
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
    p.runtime.code.length = 7026 ∧ p.runtime.data.length = 165568 ∧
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
  exact (show ∀ k : Nat, 4*k+165568 = 140252+4*4351+36016 → k = 7026 by intro k; omega) _ sz

theorem base_addr (h : p.Fits) : dataBase p.runtime = 0xfd7940 := by
  rw [dataBase,(p.lengths h).2.1]; rfl

theorem image_lengths (h : p.Fits) :
    p.image.code.length = 7400 ∧ p.image.data.length = 3264 := by
  have rt := (p.lengths h).1
  refine ⟨?_, signDataLz_length⟩
  simp only [image, List.length_cons, List.length_append, List.length_drop, rt, sgBootCode_length]

theorem image_base_addr : dataBase p.image = 0xfff340 := by
  rw [dataBase, show p.image.data.length = 3264 from signDataLz_length]; rfl

theorem byteSize (h : p.Fits) :
    p.image.byteSize = 15460 + 4 * p.rest.length := by
  obtain ⟨cl, dl⟩ := p.image_lengths h
  rw [Image.byteSize, cl, dl, h.words]

theorem valid (h : p.Fits) : p.image.Valid ⟨2753⟩ layout69 := by
  refine ⟨by rw [p.byteSize h, h.words]; decide, ?_, by decide⟩
  intro b mem
  simp only [layoutBuffers, layout69, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rw [p.image_base_addr] <;> decide

theorem lift_at {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : 0x1004 ≤ a.toNat) : CodeAt p.image a block := by
  obtain ⟨l, al, last, pref⟩ := h
  refine ⟨l, al, last, ?_⟩
  let j := (a.toNat - 0x1000) / 4
  have e : (a.toNat - 0x1000) / 4 = (j - 1) + 1 := by unfold j; omega
  change block <+: (PairedDpGen.sgEntryWord :: (p.runtime.code.drop 1 ++ sgBootCode)).drop _
  rw [e, List.drop_succ_cons, List.drop_append]
  have pref' : block <+: (p.runtime.code.drop 1).drop (j - 1) := by
    rw [List.drop_drop, show 1 + (j - 1) = (a.toNat - 0x1000) / 4 by unfold j; omega]
    exact pref
  obtain ⟨rest, hrest⟩ := pref'
  exact ⟨rest ++ sgBootCode.drop (j - 1 - (p.runtime.code.drop 1).length), by
    rw [← List.append_assoc, hrest]⟩

theorem codeAt_entry : CodeAt p.image 0x1000#64 [PairedDpGen.sgEntryWord] :=
  ⟨by decide, by decide, by decide, ⟨p.runtime.code.drop 1 ++ sgBootCode, rfl⟩⟩

theorem codeAt_sgBoot (h : p.Fits) : CodeAt p.image 0x7dc8#64 sgBootCode := by
  have rt := (p.lengths h).1
  refine ⟨by decide, by decide, by decide, ?_⟩
  change sgBootCode <+: (PairedDpGen.sgEntryWord :: (p.runtime.code.drop 1 ++ sgBootCode)).drop 7026
  rw [show (7026 : Nat) = 7025 + 1 from rfl, List.drop_succ_cons, List.drop_append,
    List.drop_eq_nil_of_le (by simp [rt]), show 7025 - (p.runtime.code.drop 1).length = 0 by simp [rt],
    List.nil_append, List.drop_zero]

/-- The 11-word `emit_var` helper lives in the signer's dead `unrankCode` tail at 0x1e94. -/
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


/-- Retain every program counter used by the old search, without
assuming that the old entry jump is still there. -/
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

theorem lift_retry (h : p.Fits) (u : Sr.UO.Retry.Linked p.runtime) :
    Sr.UO.Retry.Linked p.image := by
  have o := u.offers.1
  obtain ⟨w1, w2, w3⟩ := o.unrank
  obtain ⟨r1, r2, r3⟩ := o.clipped.routines
  refine ⟨⟨⟨p.lift_at o.init (by decide), p.lift_at o.offer (by decide),
    p.lift_at o.word (by decide),
    ⟨p.lift_at o.clipped.gate (by decide),
      ⟨p.lift_at r1 (by decide), p.lift_at r2 (by decide), p.lift_at r3 (by decide)⟩,
      p.lift_at o.clipped.first (by decide)⟩,
    ⟨p.lift_at w1 (by decide), p.lift_at w2 (by decide), p.lift_at w3 (by decide)⟩⟩,
    p.lift_at u.offers.2 (by decide)⟩,
    p.lift_at u.walk (by decide), p.lift_at u.start (by decide),
    p.lift_at u.stop (by decide), p.lift_at u.hit (by decide),
    p.lift_at u.again (by decide), p.lift_at u.won (by decide),
    p.lift_at u.lost (by decide), ?_⟩
  have front := p.lift_at (p.old_front h) (by decide)
  have hit : CodeAt p.image Sr.UO.hitPC [0x5480006f#32] := CodeAt.sub front 90 1 (by decide)
  have fail : CodeAt p.image Sr.UO.failPC [0x5480006f#32] := CodeAt.sub front 91 1 (by decide)
  intro s
  exact ⟨fun atHit => Sr.UO.Retry.jump hit 0x548 rfl atHit,
    fun atFail => Sr.UO.Retry.jump fail 0x548 rfl atFail⟩

theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime) : Lower.At p.image := by
  have f := u.folds
  have q := u.search
  refine ⟨⟨⟨fun l => p.lift_at (f.fold l) ?_, fun l => p.lift_at (f.ret l) ?_,
    p.lift_at f.bank (by decide)⟩, p.lift_at f.flush (by decide), p.lift_at f.done (by decide)⟩,
    ⟨⟨p.lift_at q.enter (by decide), p.lift_at q.body (by decide), p.lift_at q.sort (by decide)⟩,
      p.lift_retry h q.retry, p.lift_at q.clear (by decide), p.lift_at q.setup (by decide)⟩,
    p.lift_at u.init (by decide), p.lift_at u.call (by decide), p.lift_at u.cache (by decide),
    p.lift_at u.args (by decide), p.lift_at u.top (by decide), p.lift_at u.walk (by decide),
    p.lift_at u.miss (by decide)⟩
  all_goals fin_cases l <;> decide

theorem lift_transform (l : Fin 4) (u : Placed p.runtime l) : Placed p.image l := by
  refine ⟨p.lift_at u.core (by decide), p.lift_at u.prf (by decide), p.lift_at u.ret (by decide),
    p.lift_at u.conv ?_, p.lift_at u.fixed (by decide), p.lift_at u.sharedDigit (by decide),
    p.lift_at u.back (by decide), p.lift_at u.start ?_, p.lift_at u.call ?_,
    p.lift_at u.reset ?_, p.lift_at u.arg ?_, p.lift_at u.copy ?_,
    p.lift_at u.move ?_, p.lift_at u.next ?_⟩
  all_goals fin_cases l <;> decide

theorem link (h : p.Fits) : p.LinkAt p.image := by
  have u := p.runtime_link h
  refine ⟨p.lift_lower h u.lower, p.lift_at u.route (by decide), p.lift_at u.picker (by decide),
    p.lift_at u.children (by decide), fun l => p.lift_transform l (u.transform l),
    fun l => p.lift_at (u.lowerExit l) (by fin_cases l <;> decide),
    p.lift_at u.topExit (by decide), p.lift_at u.entry (by decide),
    p.lift_at u.beginAt (by decide), p.lift_at u.rest (by decide)⟩

theorem lift_guard (u : Sr.UO.Guard.Blocks p.runtime) : Sr.UO.Guard.Blocks p.image :=
  ⟨⟨p.lift_at u.loop (by decide), p.lift_at u.reduce (by decide)⟩,
    p.lift_at u.merge (by decide), p.lift_at u.setup (by decide)⟩

theorem core_at (h : p.Fits) {base core : List (BitVec 32)}
    (len : base.length = 3985) (eq : p.rest = base ++ core) :
    CodeAt p.image 0x7810 core := by
  have full := (p.link h).rest
  rw [eq] at full
  have code := (Fold91.split_code full).2
  rw [Fold91.next,len] at code
  exact code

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
    (sz : dataBase im+im.data.length = MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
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
  have bound : base+im.data.length = 2^24 := sz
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

theorem read_initial_zero (base : Nat) (hbase : dataBase im = base)
    (sz : base + im.data.length = MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im)
    (q : Word) (hlo : 80 ≤ q.toNat) (hhi : q.toNat < base) :
    (initialState sub .sign (sk, msg)).getMem q = 0#64 := by
  let a := dataSt (dataBase im) im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk, msg) = c.setReg .x2 (w (dataBase im)) := by
    simp only [initialState, code, inputBuffers, lay, List.foldl_cons, List.foldl_nil]
    rfl
  rw [init]
  change c.getMem q = _
  refine (load_ne b 48 32 _ q (len_bytes msg) (by decide) (Or.inr (by omega))).trans ?_
  refine (load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by omega))).trans ?_
  have hmem : MEMORY_BYTES = 16777216 := rfl
  exact load_ne initialMachine (dataBase im) _ _ q rfl (by rw [hbase]; omega) (.inl (by rw [hbase]; omega))

shrincs_block bootBlock := symRun {} boot 0x39bc#64 4
shrincs_block sgLzPreBlock := symRun {} sgLzPre 0x7dc8#64 4
shrincs_block sgG0Block := symRun {} (sgGlue.take 6) 0x7e40#64 6
shrincs_block sgG1Block := symRun {} ((sgGlue.drop 6).take 4) 0x7e58#64 4
shrincs_block sgG2Block := symRun {} ((sgGlue.drop 10).take 4) 0x7e68#64 4
shrincs_block sgG3Block := symRun {} ((sgGlue.drop 14).take 8) 0x7e78#64 8
shrincs_block sgG4Block := symRun {} ((sgGlue.drop 22).take 3) 0x7e98#64 3
shrincs_block sgG5Block := symRun {} ((sgGlue.drop 25).take 4) 0x7ea4#64 4
shrincs_block sgExitBlock := symRun {} sgExit 0x8394#64 3

private def sgFoldDesc : List Byte :=
  (FoldGen.descBytes FoldGen.descOdd ++ FoldGen.descBytes FoldGen.descEven) ++ List.replicate 4 (0#8)

private theorem sgFoldDesc_len : sgFoldDesc.length = 40 := by decide +kernel

private theorem sgFoldDescOdd_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((sgFoldDesc.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by decide +kernel

private theorem sgFoldDescEven_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((sgFoldDesc.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by decide +kernel

private theorem folds_eq_padded :
    DpBoot.folds = paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0) := by
  decide +kernel

private theorem zero_dataAt {s : MachineState} {base n : Nat}
    (hb : base + n ≤ MEMORY_BYTES)
    (hz : ∀ i, 8 * i < n → s.getMem (w (base + 8 * i)) = 0#64) :
    DataAt (List.replicate n (0#8)) base s := by
  intro i hi
  rw [List.length_replicate] at hi
  rw [hz i hi, List.drop_replicate, List.take_replicate]
  have hm : min 8 (n - 8 * i) ≤ 8 := Nat.min_le_left ..
  generalize min 8 (n - 8 * i) = k at hm
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

private theorem keep_dataAt_frame {bs : List Byte} {base : Nat} {frames : List (Nat × Nat)}
    {s t : MachineState} (hd : DataAt bs base s) (fr : MemEqOutside frames s t)
    (hb : base + bs.length ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ frames, r.2 ≤ base ∨ base + bs.length ≤ r.1) :
    DataAt bs base t := by
  intro i hi
  have hmem : MEMORY_BYTES = 16777216 := rfl
  refine (fr (w (base + 8 * i)) ?_).trans (hd i hi)
  intro r hr
  have h1 := hdisj r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

/-- Skip the coefficient PRF and conversion routines and set the
three registers consumed by the original launch procedure. -/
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

abbrev preSteps : Nat := 13494014
abbrev preCycles : Nat := 13499147
abbrev generated : Nat × Nat := (0xfd7940,0x1000000)

def Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop :=
  DataAt p.runtime.data (dataBase p.runtime) s ∧
  (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
  (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64)

theorem inputs_keep (h : p.Fits) {sk : SecretKey} {msg : Message} (a : p.Inputs s sk msg)
    (fr : MemEqOutside (SFit.treeFrame 3 false ++ Lower.searchFrame) s t) :
    p.Inputs t sk msg := by
  have bound : dataBase p.runtime+p.runtime.data.length = 2^24 := (p.layout h).2
  have base : 0xfa2660 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (Link.linked (conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  refine ⟨fun i hi => (fr _ ?_).trans (a.1 i hi),fun i hi => (fr _ ?_).trans (a.2.1 i hi),
    fun i hi => (fr _ ?_).trans (a.2.2 i hi)⟩
  all_goals
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega

variable {sub : Submission} {sk : SecretKey} {msg : Message}

/-- Allow one saved active leaf, including its return. A fresh tree also
executes each ordinary leaf once, with 256 cycles per ordinary caller.
Both paths retain 600 cycles for setup and the active caller. -/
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
      t.pc = pc l 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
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

theorem scatter_initial (h : p.Fits) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ a m y, Steps p.image s m y a ∧ m ≤ preSteps ∧ y ≤ preCycles ∧
      a.getReg .x2 = 0xfa0000 ∧ p.Inputs a sk msg ∧
      MemEqOutside [generated] s a ∧ Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3+1) := by
  have hbase : dataBase p.image = 0xfff340 := p.image_base_addr
  have hsz : dataBase p.image + p.image.data.length = MEMORY_BYTES := by
    rw [hbase, show p.image.data.length = 3264 from signDataLz_length]; rfl
  obtain ⟨hp, sp, d0, lo, hi, key, message⟩ :=
    read_initial (im := p.image) (by rw [hbase]; decide) hsz sub sk msg lay code
  let s := initialState sub .sign (sk, msg)
  have hzero0 : ∀ q : Word, 80 ≤ q.toNat → q.toNat < 0xfff340 → s.getMem q = 0#64 :=
    read_initial_zero 0xfff340 hbase (by rw [← hbase]; exact hsz) sub sk msg lay code
  rw [hbase] at d0 sp
  change DataAt (Lz.natBytes 3264 sgLzNat) 0xfff340 s at d0
  -- Extract CodeAt for sgBootCode sub-blocks
  have hboot := p.codeAt_sgBoot h
  have hcLzPre : CodeAt p.image 0x7dc8#64 sgLzPre := by
    have h1 := CodeAt.sub hboot 0 4 (by rw [sgBootCode_length]; decide)
    have heq : (sgBootCode.drop 0).take 4 = sgLzPre := by
      unfold sgBootCode
      simp only [List.drop_zero, List.append_assoc, show (4 : Nat) = sgLzPre.length from rfl, List.take_left]
    rw [heq] at h1; exact h1
  have hcLzLoop : CodeAt p.image 0x7dd8#64 Lz.lzLoopCode := by
    have h1 := CodeAt.sub hboot 4 26 (by rw [sgBootCode_length]; decide)
    have heq : (sgBootCode.drop 4).take 26 = Lz.lzLoopCode := by
      unfold sgBootCode
      simp only [List.append_assoc, show (4 : Nat) = sgLzPre.length from rfl, List.drop_left,
        show (26 : Nat) = Lz.lzLoopCode.length from rfl, List.take_left]
    rw [heq] at h1; exact h1
  have hcGlue : CodeAt p.image 0x7e40#64 sgGlue := by
    have h1 := CodeAt.sub hboot 30 29 (by rw [sgBootCode_length]; decide)
    have heq : (sgBootCode.drop 30).take 29 = sgGlue := by
      have hlen : (sgLzPre ++ Lz.lzLoopCode).length = 30 := rfl
      unfold sgBootCode
      rw [List.append_assoc, List.append_assoc, List.append_assoc, ← hlen, List.drop_left,
        show (29 : Nat) = sgGlue.length from rfl, List.take_left]
    rw [heq] at h1; exact h1
  have hcDp : CodeAt p.image 0x7eb4#64 PairedDpGen.dpCode := by
    have h1 := CodeAt.sub hboot 59 195 (by rw [sgBootCode_length]; decide)
    have heq : (sgBootCode.drop 59).take 195 = PairedDpGen.dpCode := by
      have hlen : (sgLzPre ++ Lz.lzLoopCode ++ sgGlue).length = 59 := rfl
      unfold sgBootCode
      rw [List.append_assoc, List.append_assoc, ← hlen, List.drop_left,
        show (195 : Nat) = PairedDpGen.dpCode.length from PairedDpGen.dpCode_length.symm, List.take_left]
    rw [heq] at h1; exact h1
  have hcRk : CodeAt p.image 0x81c0#64 RankBoot.sgCode := by
    have h1 := CodeAt.sub hboot 254 117 (by rw [sgBootCode_length]; decide)
    have heq : (sgBootCode.drop 254).take 117 = RankBoot.sgCode := by
      have hlen : (sgLzPre ++ Lz.lzLoopCode ++ sgGlue ++ PairedDpGen.dpCode).length = 254 := by
        rw [List.length_append, show (sgLzPre ++ Lz.lzLoopCode ++ sgGlue).length = 59 from rfl,
          PairedDpGen.dpCode_length]
      unfold sgBootCode
      rw [List.append_assoc, ← hlen, List.drop_left,
        show (117 : Nat) = RankBoot.sgCode.length from RankBoot.sgCode_len.symm, List.take_left]
    rw [heq] at h1; exact h1
  have hcExit : CodeAt p.image 0x8394#64 sgExit := by
    have h1 := CodeAt.sub hboot 371 3 (by rw [sgBootCode_length])
    have heq : (sgBootCode.drop 371).take 3 = sgExit := by
      have hlen : (sgLzPre ++ Lz.lzLoopCode ++ sgGlue ++ PairedDpGen.dpCode ++ RankBoot.sgCode).length = 371 := by
        rw [List.length_append, List.length_append,
          show (sgLzPre ++ Lz.lzLoopCode ++ sgGlue).length = 59 from rfl,
          PairedDpGen.dpCode_length, RankBoot.sgCode_len]
      unfold sgBootCode
      rw [← hlen, List.drop_left, show (3 : Nat) = sgExit.length from rfl, List.take_length]
    rw [heq] at h1; exact h1
  -- Step 1: entry jump at 0x1000 -> 0x7dc8 (1 step)
  have rEntry : Steps p.image s 1 1 (s.setPC 0x7dc8#64) :=
    Sr.UO.Retry.jump p.codeAt_entry 0x6dc8 rfl hp
  -- Step 1b: sgLzPre (4 steps) + Lz.unpack_run (jLz <= 78128 steps) unpacking signDataPacked to [0xffde20, 0x1000000)
  have rLzPre := symRun_sound sgLzPreBlock hcLzPre (s.setPC 0x7dc8#64) rfl trivial
  let sLz0 := sgLzPreBlock.res.toState (s.setPC 0x7dc8#64)
  have hsLz0_mem : ∀ a, sLz0.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  have hsLz0_x10 : sLz0.getReg .x10 = Lz.W (0xffde20 + 5408 + 2) := by
    change s.getReg .x2 + 2#64 = _; rw [sp]; decide
  obtain ⟨sUnp, jLz, hjLz, rLz, hsUnp_pc, _, hd_all, hsUnp_fr⟩ :=
    Lz.unpack_run hcLzLoop (B := 0xffde20) (n := 8672) (k := 5408) (c := 3264) (pad := 2)
      (N := sgLzNat) (f := 1027) (Mf := sgAllNat) (target := signDataPacked)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      sgLzNat_lt sgLz_run signDataPacked_length sgAll_match
      sLz0 rfl hsLz0_x10 rfl rfl
      (fun i hi => (hsLz0_mem _).trans (d0 i hi))
      (fun a hlo hhi hor => (hsLz0_mem a).trans (hzero0 a (by omega) (by omega)))
  have hsUnp_pc' : sUnp.pc = 0x7e40#64 := by rw [hsUnp_pc]; decide
  have hsUnp_fr_s : MemEqOutside [(0xffde20, 0x1000000)] s sUnp := fun q hq =>
    (hsUnp_fr q hq).trans (hsLz0_mem q)
  have hzero : ∀ q : Word, 80 ≤ q.toNat → q.toNat < 0xffde20 → sUnp.getMem q = 0#64 :=
    fun q hlo hhi => (hsUnp_fr_s q (by simp; omega)).trans (hzero0 q hlo (by omega))
  -- Split unpacked data at 0xffde20 into its 6 pieces
  have hc0_len : (Mid.dataBytes ++ WDp.Dual.metadata).length = 2080 := by
    rw [List.length_append, Mid.bytes_len, WDp.Dual.metadata_len]
  have hc1_len : (Mid.Pack.literals ++ Mid.Clip.constants).length = 48 := by
    rw [List.length_append, Mid.Pack.lit_len, Mid.Clip.const_len]
  have hc2_len : ((Lower.books ++ fTables) ++ offerBytes).length = 4896 := by
    rw [List.length_append, List.length_append, Lower.books_length, fTables_length,
      show offerBytes.length = 32 from rfl]
  have hc3_len : sgFoldDesc.length = 40 := sgFoldDesc_len
  have hc4_len : (PairedDpGen.dpDesc ++ List.replicate 16 (0#8)).length = 360 := by
    rw [List.length_append, PairedDpGen.dpDesc_length, List.length_replicate]
  have hsp_eq : signDataPacked =
      (Mid.dataBytes ++ WDp.Dual.metadata) ++
      ((Mid.Pack.literals ++ Mid.Clip.constants) ++
      (((Lower.books ++ fTables) ++ offerBytes) ++
      (sgFoldDesc ++
      ((PairedDpGen.dpDesc ++ List.replicate 16 (0#8)) ++ RankBoot.sgCompact)))) := by
    simp only [signDataPacked, sgFoldDesc, List.append_assoc]
  rw [hsp_eq] at hd_all
  obtain ⟨d_c0, d0r1⟩ := DpBoot.split_data (b := 0xffe640) hd_all (by rw [hc0_len]) (by rw [hc0_len])
  obtain ⟨d_c1, d0r2⟩ := DpBoot.split_data (b := 0xffe670) d0r1 (by rw [hc1_len]) (by rw [hc1_len])
  obtain ⟨d_c2, d0r3⟩ := DpBoot.split_data (b := 0xfff990) d0r2 (by rw [hc2_len]) (by rw [hc2_len])
  obtain ⟨d_fd, d0r4⟩ := DpBoot.split_data (b := 0xfff9b8) d0r3 (by rw [hc3_len]) (by rw [hc3_len])
  obtain ⟨d_dp0, d_rk⟩ := DpBoot.split_data (b := 0xfffb20) d0r4 (by rw [hc4_len]) (by rw [hc4_len])
  have d_dp : DataAt PairedDpGen.dpDesc 0xfff9b8 sUnp :=
    (DpBoot.split_data (b := 0xfffb10) d_dp0 (by rw [PairedDpGen.dpDesc_length])
      (by rw [PairedDpGen.dpDesc_length])).1
  -- Step 2: sgG0 (6 steps) + copyLoop 260 dwords (0xffde20 -> 0xfe9cc0)
  have hcG0 : CodeAt p.image 0x7e40#64 (sgGlue.take 6) := by
    have h1 := CodeAt.sub hcGlue 0 6 (by decide)
    simpa [List.drop_zero] using h1
  have rG0 := symRun_sound sgG0Block hcG0 sUnp hsUnp_pc' trivial
  let u0 := sgG0Block.res.toState sUnp
  have hu0_mem : ∀ a, u0.getMem a = sUnp.getMem a := SymState.memEq_of_nil rfl _ _
  obtain ⟨u1, rC0, hu1_pc, hu1_x10, _, _, hu1_fr, hu1_cp⟩ :=
    PairedDpGen.copyLoop_run hcDp (s := u0) (src := 0xffde20) (dst := 0xfe9cc0) (n := 260)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu1_pc' : u1.pc = 0x7e58#64 := by rw [hu1_pc]; change 0x7e58#64 &&& ~~~1#64 = 0x7e58#64; decide
  have hd_c0_u1 : DataAt (Mid.dataBytes ++ WDp.Dual.metadata) 0xfe9cc0 u1 := by
    intro i hi; rw [hc0_len] at hi
    exact (hu1_cp i (by omega)).trans ((hu0_mem _).trans (d_c0 i (by rw [hc0_len]; omega)))
  -- Step 3: sgG1 (4 steps) + copyLoop 6 dwords (0xffe640 -> 0xff2568)
  have hcG1 : CodeAt p.image 0x7e58#64 ((sgGlue.drop 6).take 4) := CodeAt.sub hcGlue 6 4 (by decide)
  have rG1 := symRun_sound sgG1Block hcG1 u1 hu1_pc' trivial
  let u1b := sgG1Block.res.toState u1
  have hu1b_mem : ∀ a, u1b.getMem a = u1.getMem a := SymState.memEq_of_nil rfl _ _
  have hu1b_x10 : u1b.getReg .x10 = w 0xffe640 := by
    have hp1 : RegsPreserved [.x1, .x11, .x12] u1 u1b := SymState.regsPreserved rfl u1 _
    exact (hp1 .x10 (by decide)).trans hu1_x10
  obtain ⟨u2, rC1, hu2_pc, hu2_x10, _, _, hu2_fr, hu2_cp⟩ :=
    PairedDpGen.copyLoop_run hcDp (s := u1b) (src := 0xffe640) (dst := 0xff2568) (n := 6)
      rfl hu1b_x10 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu2_pc' : u2.pc = 0x7e68#64 := by rw [hu2_pc]; change 0x7e68#64 &&& ~~~1#64 = 0x7e68#64; decide
  have hd_c1_u2 : DataAt (Mid.Pack.literals ++ Mid.Clip.constants) 0xff2568 u2 := by
    intro i hi; rw [hc1_len] at hi
    have h1 := hu2_cp i (by omega)
    rw [hu1b_mem, hu1_fr _ (by simp; omega), hu0_mem] at h1
    exact h1.trans (d_c1 i (by rw [hc1_len]; omega))
  -- Step 4: sgG2 (4 steps) + copyLoop 612 dwords (0xffe670 -> 0xff2970)
  have hcG2 : CodeAt p.image 0x7e68#64 ((sgGlue.drop 10).take 4) := CodeAt.sub hcGlue 10 4 (by decide)
  have rG2 := symRun_sound sgG2Block hcG2 u2 hu2_pc' trivial
  let u2b := sgG2Block.res.toState u2
  have hu2b_mem : ∀ a, u2b.getMem a = u2.getMem a := SymState.memEq_of_nil rfl _ _
  have hu2b_x10 : u2b.getReg .x10 = w 0xffe670 := by
    have hp2 : RegsPreserved [.x1, .x11, .x12] u2 u2b := SymState.regsPreserved rfl u2 _
    exact (hp2 .x10 (by decide)).trans hu2_x10
  obtain ⟨u3, rC2, hu3_pc, hu3_x10, _, _, hu3_fr, hu3_cp⟩ :=
    PairedDpGen.copyLoop_run hcDp (s := u2b) (src := 0xffe670) (dst := 0xff2970) (n := 612)
      rfl hu2b_x10 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu3_pc' : u3.pc = 0x7e78#64 := by rw [hu3_pc]; change 0x7e78#64 &&& ~~~1#64 = 0x7e78#64; decide
  -- Combined frame for the 3 copies: only wrote inside [0xfe9cc0, 0xff3c90)
  have hfr_cp : MemEqOutside [(0xfe9cc0, 0xff3c90)] sUnp u3 := by
    intro q hq
    have hout := hq (0xfe9cc0, 0xff3c90) (List.mem_cons_self ..)
    exact (hu3_fr q (by simp; omega)).trans ((hu2b_mem q).trans
      ((hu2_fr q (by simp; omega)).trans ((hu1b_mem q).trans
      ((hu1_fr q (by simp; omega)).trans (hu0_mem q)))))
  have hd_c2_u3 : DataAt ((Lower.books ++ fTables) ++ offerBytes) 0xff2970 u3 := by
    intro i hi; rw [hc2_len] at hi
    have h1 := hu3_cp i (by omega)
    rw [hu2b_mem, hu2_fr _ (by simp; omega),
      hu1b_mem, hu1_fr _ (by simp; omega), hu0_mem] at h1
    exact h1.trans (d_c2 i (by rw [hc2_len]; omega))
  -- Step 5: sgG3 (8 steps) + FoldGen.tab_run (odd: m=7, w=43, base=0xff3c90, dp=0xfff990)
  have hcG3 : CodeAt p.image 0x7e78#64 ((sgGlue.drop 14).take 8) := CodeAt.sub hcGlue 14 8 (by decide)
  have rG3 := symRun_sound sgG3Block hcG3 u3 hu3_pc' trivial
  let u3b := sgG3Block.res.toState u3
  have hu3b_mem : ∀ a, u3b.getMem a = u3.getMem a := SymState.memEq_of_nil rfl _ _
  have hu3b_x2 : u3b.getReg .x2 = w 0xfff990 := hu3_x10
  have hd_fd_u3b : DataAt sgFoldDesc 0xfff990 u3b :=
    fun i hi => (hu3b_mem _).trans ((hfr_cp _ (by
      rw [hc3_len] at hi; simp; omega)).trans (d_fd i hi))
  have hdesc_odd : ∀ i < 9, (u3b.getHalfword (w (0xfff990 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := by
    intro i hi
    rw [FoldGen.half_of_dataAt hd_fd_u3b (by decide) (by rw [hc3_len]; decide) i (by rw [hc3_len]; omega)]
    exact sgFoldDescOdd_halves i hi
  obtain ⟨u4, rF1, hu4_pc, hwF1, hu4_x10, hu4_x2, hu4_pres⟩ :=
    FoldGen.tab_run p.convert_fold_at (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfff990) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u3b rfl hu3b_x2 rfl rfl rfl rfl rfl hdesc_odd
  have hu4_pc' : u4.pc = 0x7e98#64 := by rw [hu4_pc]; change 0x7e98#64 &&& ~~~1#64 = 0x7e98#64; decide
  -- Step 6: sgG4 (3 steps) + FoldGen.tab_run (even: m=6, w=54, base=0xff42a0, dp=0xfff9a2)
  have hcG4 : CodeAt p.image 0x7e98#64 ((sgGlue.drop 22).take 3) := CodeAt.sub hcGlue 22 3 (by decide)
  have rG4 := symRun_sound sgG4Block hcG4 u4 hu4_pc' trivial
  let u4b := sgG4Block.res.toState u4
  have hu4b_mem : ∀ a, u4b.getMem a = u4.getMem a := SymState.memEq_of_nil rfl _ _
  have hu4b_pres : RegsPreserved [.x1, .x12, .x13] u4 u4b := SymState.regsPreserved rfl u4 _
  have hu4b_x2 : u4b.getReg .x2 = w 0xfff9a2 := (hu4b_pres .x2 (by decide)).trans hu4_x2
  have hu4b_x10 : u4b.getReg .x10 = w 0xff42a0 := (hu4b_pres .x10 (by decide)).trans hu4_x10
  have hu4b_x30 : u4b.getReg .x30 = w 32768 := (hu4b_pres .x30 (by decide)).trans (hu4_pres .x30 (by decide))
  have hu4b_x31 : u4b.getReg .x31 = w 72 := (hu4b_pres .x31 (by decide)).trans (hu4_pres .x31 (by decide))
  have hfr_f1 : MemEqOutside [(0xff3c90, 0xff42a0)] u3 u4b := by
    intro q hq
    have hout := hq (0xff3c90, 0xff42a0) (List.mem_cons_self ..)
    refine (hu4b_mem q).trans ((hwF1.keys q ?_).trans (hu3b_mem q))
    rw [FoldGen.tabCells_length _ _ _ (by decide), show FoldGen.descOdd.length = 9 from rfl]
    simp at hout ⊢; omega
  have hd_fd_u4b : DataAt sgFoldDesc 0xfff990 u4b :=
    keep_dataAt_frame (fun i hi => (hu3b_mem _).symm.trans (hd_fd_u3b i hi)) hfr_f1
      (by rw [hc3_len]; decide) (by intro r hr; simp at hr; rcases hr with rfl; rw [hc3_len]; decide)
  have hdesc_even : ∀ i < 9, (u4b.getHalfword (w (0xfff9a2 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := by
    intro i hi
    have haddr : 0xfff9a2 + 2 * i = 0xfff990 + 2 * (9 + i) := by omega
    rw [haddr, FoldGen.half_of_dataAt hd_fd_u4b (by decide) (by rw [hc3_len]; decide) (9 + i) (by rw [hc3_len]; omega)]
    exact sgFoldDescEven_halves i hi
  obtain ⟨u5, rF2, hu5_pc, hwF2, _, hu5_x2, _⟩ :=
    FoldGen.tab_run p.convert_fold_at (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfff9a2) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u4b rfl hu4b_x2 hu4b_x10 rfl rfl hu4b_x30 hu4b_x31 hdesc_even
  have hu5_pc' : u5.pc = 0x7ea4#64 := by rw [hu5_pc]; change 0x7ea4#64 &&& ~~~1#64 = 0x7ea4#64; decide
  have hfr_f2 : MemEqOutside [(0xff42a0, 0xff4a3c)] u4b u5 := by
    intro q hq
    have hout := hq (0xff42a0, 0xff4a3c) (List.mem_cons_self ..)
    refine hwF2.keys q ?_
    rw [FoldGen.tabCells_length _ _ _ (by decide), show FoldGen.descEven.length = 9 from rfl]
    simp at hout ⊢; omega
  have hfr_u5 : MemEqOutside [(0xfe9cc0, 0xff4a40)] sUnp u5 := by
    intro q hq
    have hout := hq (0xfe9cc0, 0xff4a40) (List.mem_cons_self ..)
    exact (hfr_f2 q (by simp; omega)).trans ((hfr_f1 q (by simp; omega)).trans (hfr_cp q (by simp; omega)))
  -- Prove DataAt DpBoot.folds 0xff3c90 u5
  have hd_folds_u5 : DataAt DpBoot.folds 0xff3c90 u5 := by
    rw [folds_eq_padded]
    have hodd : DataAt (paddedFoldTable (Fold91.row91 1)) 0xff3c90 u5 := by
      rw [← FoldGen.tabWords_odd1]
      have hodd4 := FoldGen.dataAt_of_cells (t := u4) hwF1.cells (by decide)
        (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide)
      intro i hi
      have hlen : (wordsLE (FoldGen.pairWords (FoldGen.tabCells 7 43 FoldGen.descOdd))).length = 1552 := by
        rw [FoldGen.tabWords_odd1]; decide +kernel
      rw [hlen] at hi
      exact (hfr_f2 _ (by simp; omega)).trans
        ((hu4b_mem _).trans (hodd4 i (by rw [hlen]; exact hi)))
    have heven : DataAt (paddedFoldTable (Fold91.row91 0)) 0xff42a0 u5 := by
      rw [← FoldGen.tabWords_even]
      apply FoldGen.dataAt_of_cells (t := u5) _ (by decide)
        (by rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide)]; decide)
      intro g hg
      rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide),
        show FoldGen.descEven.length = 9 from rfl, show ([0] : List Nat).length = 1 from rfl] at hg
      by_cases hlt : g < 487
      · have h1 := hwF2.cells g (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; exact hlt)
        rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; exact hlt)]
      · have hg_eq : g = 487 := by omega
        subst hg_eq
        have hpad : FoldGen.w32 u5 (0xff42a0 + 4 * 487) = FoldGen.w32 u4b (0xff42a0 + 4 * 487) :=
          hwF2.out (0xff42a0 + 4 * 487) (by decide) (by decide)
            (Or.inr (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide))
        have hz4 : u4b.getMem (alignToDword (w (0xff42a0 + 4 * 487))) = 0#64 := by
          have ha : alignToDword (w (0xff42a0 + 4 * 487)) = 0xff4a38#64 := by decide
          rw [ha]
          exact (hfr_f1 0xff4a38#64 (by simp)).trans ((hfr_cp 0xff4a38#64 (by simp)).trans
            (hzero 0xff4a38#64 (by decide) (by decide)))
        rw [hpad]; unfold FoldGen.w32 MachineState.getWord32
        rw [hz4]
        have hlen487 : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
          rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen487, Nat.sub_self]
        rfl
    have hodd_len : (paddedFoldTable (Fold91.row91 1)).length = 1552 := by decide +kernel
    exact NttBoot.joinData hodd heven (by rw [hodd_len]) (by rw [hodd_len])
  -- Step 7: sgG5 (4 steps) + dpGen_run (77057 steps)
  have hcG5 : CodeAt p.image 0x7ea4#64 ((sgGlue.drop 25).take 4) := CodeAt.sub hcGlue 25 4 (by decide)
  have rG5 := symRun_sound sgG5Block hcG5 u5 hu5_pc' trivial
  let u5b := sgG5Block.res.toState u5
  have hu5b_mem : ∀ a, u5b.getMem a = u5.getMem a := SymState.memEq_of_nil rfl _ _
  have hu5b_x20 : u5b.getReg .x20 = w 0xfff9b8 := by
    change u5.getReg .x2 + 4#64 = _; rw [hu5_x2]; rfl
  have hd_dp_u5b : DataAt PairedDpGen.dpDesc 0xfff9b8 u5b :=
    fun i hi => (hu5b_mem _).trans ((hfr_u5 _ (by
      rw [PairedDpGen.dpDesc_length] at hi; simp; omega)).trans (d_dp i hi))
  have hscr_u5b : ∀ a : Word, 0xfe0600 ≤ a.toNat → a.toNat < 0xfe9600 → u5b.getMem a = 0#64 := by
    intro a hlo hhi
    exact (hu5b_mem a).trans ((hfr_u5 a (by simp; omega)).trans (hzero a (by omega) (by omega)))
  obtain ⟨u6, rDp, hu6_pc, hd_blk_u6, hd_tab_u6, hu6_fr⟩ :=
    PairedDpGen.dpGen_run hcDp (s := u5b) (descAddr := 0xfff9b8) (retPC := 0x81c0#64)
      rfl hu5b_x20 rfl rfl (by decide) (by decide) (by decide) hd_dp_u5b hscr_u5b
  -- Step 8: RankBoot.sg_install at 0x81c0 (24367 steps)
  have hd_rk_u6 : DataAt RankBoot.sgCompact 0xfffb20 u6 := by
    intro i hi; rw [RankBoot.sgCompact_len] at hi
    exact (hu6_fr _ (by simp [PairedDpGen.dpFrame]; omega)).trans
      ((hu5b_mem _).trans ((hfr_u5 _ (by simp; omega)).trans
      (d_rk i (by rw [RankBoot.sgCompact_len]; exact hi))))
  obtain ⟨u7, rRk, hu7_pc, hd_tail_u7, hu7_fr⟩ := RankBoot.sg_install hcRk hu6_pc hd_rk_u6
  have hu7_pc' : u7.pc = 0x8394#64 := hu7_pc
  -- Step 9: sgExit (3 steps) + NttGen.gen_run at 0x1604 (k ≤ 13300000 steps, k+3 cycles)
  have rEx := symRun_sound sgExitBlock hcExit u7 hu7_pc' trivial
  let u7b := sgExitBlock.res.toState u7
  have hu7b_mem : ∀ a, u7b.getMem a = u7.getMem a := SymState.memEq_of_nil rfl _ _
  obtain ⟨u8, kNtt, rNtt, hkNtt, hu8_pc, hu8_x2, _, _, hd_ntt_u8, hu8_fr⟩ :=
    NttGen.gen_run p.convert_driver_at (jw := 0xcf1ff06f#32) (d := BitVec.ofNat 21 (2^21 - 784))
      rfl rfl 0xfd7940 (by decide) (by decide) u7b rfl rfl
  -- Step 10: boot_tail at 0x13dc (8 steps)
  obtain ⟨a, ua, ap, ar, stack, x18, am⟩ := p.boot_tail (s := u8) h hu8_pc
  -- Combined boot frame: everything written is inside [0xfd7940, 0x1000000)
  have hfr_all : MemEqOutside [generated] s a := by
    intro q hq
    have hout := hq generated (List.mem_cons_self ..)
    simp only [generated] at hout
    exact (am q).trans ((hu8_fr q (by simp; omega)).trans ((hu7b_mem q).trans
      ((hu7_fr q (by simp; omega)).trans ((hu6_fr q (by simp [PairedDpGen.dpFrame]; omega)).trans
      ((hu5b_mem q).trans ((hfr_u5 q (by simp; omega)).trans (hsUnp_fr_s q (by simp; omega))))))))
  -- Frame helper from u3 -> a for [0xfe9cc0, 0xfea4e0) and [0xff2568, 0xff3c90)
  have hkeep_u3_a : ∀ q : Word, (0xfe9cc0 ≤ q.toNat ∧ q.toNat < 0xfea4e0) ∨
      (0xff2568 ≤ q.toNat ∧ q.toNat < 0xff3c90) → a.getMem q = u3.getMem q := by
    intro q hq
    exact (am q).trans ((hu8_fr q (by simp; omega)).trans ((hu7b_mem q).trans
      ((hu7_fr q (by simp; omega)).trans ((hu6_fr q (by simp [PairedDpGen.dpFrame]; omega)).trans
      ((hu5b_mem q).trans ((hfr_f2 q (by simp; omega)).trans (hfr_f1 q (by simp; omega))))))))
  -- Reconstruct DataAt p.runtime.data 0xfd7940 a
  have hd_ntt_a : DataAt Ntt.data 0xfd7940 a := fun i hi => (am _).trans (hd_ntt_u8 i hi)
  have hd_z8_a : DataAt (List.replicate 8 (0#8)) 0xfe9cb8 a :=
    zero_dataAt (by decide) (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      exact (am 0xfe9cb8#64).trans ((hu8_fr 0xfe9cb8#64 (by simp)).trans ((hu7b_mem _).trans
        ((hu7_fr _ (by simp)).trans ((hu6_fr _ (by simp [PairedDpGen.dpFrame])).trans
        ((hu5b_mem _).trans ((hfr_u5 _ (by simp)).trans (hzero 0xfe9cb8#64 (by decide) (by decide)))))))))
  have hd_c0_a : DataAt (Mid.dataBytes ++ WDp.Dual.metadata) 0xfe9cc0 a := by
    intro i hi; rw [hc0_len] at hi
    have hq := hkeep_u3_a (w (0xfe9cc0 + 8 * i)) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    exact hq.trans ((hu3_fr _ (by simp; omega)).trans
      ((hu2b_mem _).trans ((hu2_fr _ (by simp; omega)).trans
      ((hu1b_mem _).trans (hd_c0_u1 i (by rw [hc0_len]; exact hi))))))
  have hd_blk_a : DataAt PairedDisk.block 0xfea4e0 a := by
    intro i hi; rw [PairedDisk.block_len] at hi
    exact (am _).trans ((hu8_fr _ (by simp; omega)).trans
      ((hu7b_mem _).trans ((hu7_fr _ (by simp; omega)).trans
      (hd_blk_u6 i (by rw [PairedDisk.block_len]; exact hi)))))
  have hd_c1_a : DataAt (Mid.Pack.literals ++ Mid.Clip.constants) 0xff2568 a := by
    intro i hi; rw [hc1_len] at hi
    have hq := hkeep_u3_a (w (0xff2568 + 8 * i)) (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    exact hq.trans ((hu3_fr _ (by simp; omega)).trans
      ((hu2b_mem _).trans (hd_c1_u2 i (by rw [hc1_len]; exact hi))))
  have hd_z984_a : DataAt (List.replicate 984 (0#8)) 0xff2598 a :=
    zero_dataAt (by decide) (fun i hi => by
      have hq := hkeep_u3_a (w (0xff2598 + 8 * i)) (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
      exact hq.trans ((hu3_fr _ (by simp; omega)).trans
        ((hu2b_mem _).trans ((hu2_fr _ (by simp; omega)).trans
        ((hu1b_mem _).trans ((hu1_fr _ (by simp; omega)).trans
        ((hu0_mem _).trans (hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))))))))
  have hd_extra_a : DataAt p.extra 0xfe9cc0 a := by
    rw [h.concrete]
    have hpool : Mid.Pack.pool =
        (Mid.dataBytes ++ WDp.Dual.metadata) ++
        (PairedDisk.block ++ ((Mid.Pack.literals ++ Mid.Clip.constants) ++ List.replicate 984 (0#8))) := by
      have hb : WDp.Dual.tables = WDp.Dual.metadata ++ PairedDisk.block := rfl
      simp only [Mid.Pack.pool, hb, List.append_assoc]
    rw [hpool]
    have h1 := NttBoot.joinData hd_c1_a hd_z984_a (by rw [hc1_len]) (by rw [hc1_len])
    have h2 := NttBoot.joinData hd_blk_a h1 (by rw [PairedDisk.block_len]) (by rw [PairedDisk.block_len])
    exact NttBoot.joinData hd_c0_a h2 (by rw [hc0_len]) (by rw [hc0_len])
  have hd_c2_a : DataAt ((Lower.books ++ fTables) ++ offerBytes) 0xff2970 a := by
    intro i hi; rw [hc2_len] at hi
    have hq := hkeep_u3_a (w (0xff2970 + 8 * i)) (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    exact hq.trans (hd_c2_u3 i (by rw [hc2_len]; exact hi))
  have hd_vd_a : DataAt verifyData 0xff3c90 a := by
    rw [DpBoot.original, List.append_assoc]
    have hf_a : DataAt DpBoot.folds 0xff3c90 a := by
      intro i hi; rw [DpBoot.folds_len] at hi
      exact (am _).trans ((hu8_fr _ (by simp; omega)).trans
        ((hu7b_mem _).trans ((hu7_fr _ (by simp; omega)).trans
        ((hu6_fr _ (by simp [PairedDpGen.dpFrame]; omega)).trans
        ((hu5b_mem _).trans (hd_folds_u5 i (by rw [DpBoot.folds_len]; exact hi)))))))
    have ht_a : DataAt DpBoot.tables 0xff4a40 a := by
      intro i hi; rw [DpBoot.table_bytes] at hi
      exact (am _).trans ((hu8_fr _ (by simp; omega)).trans
        ((hu7b_mem _).trans ((hu7_fr _ (by simp; omega)).trans
        (hd_tab_u6 i (by rw [DpBoot.table_bytes]; exact hi)))))
    have hk_a : DataAt DpBoot.fixedTail 0xffcf70 a := by
      intro i hi; rw [DpBoot.tail_len] at hi
      exact (am _).trans ((hu8_fr _ (by simp; omega)).trans
        ((hu7b_mem _).trans (hd_tail_u7 i (by rw [DpBoot.tail_len]; exact hi))))
    have h1 := NttBoot.joinData ht_a hk_a (by rw [DpBoot.table_bytes]) (by rw [DpBoot.table_bytes])
    exact NttBoot.joinData hf_a h1 (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len])
  have data : DataAt p.runtime.data (dataBase p.runtime) a := by
    rw [p.base_addr h]
    change DataAt (((Ntt.data ++ List.replicate 8 (0#8)) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) 0xfd7940 a
    have hre : (((Ntt.data ++ List.replicate 8 (0#8)) ++ ((p.extra ++ Lower.books) ++ fTables))
        ++ (offerBytes ++ verifyData)) =
        (Ntt.data ++ List.replicate 8 (0#8)) ++
        (p.extra ++ (((Lower.books ++ fTables) ++ offerBytes) ++ verifyData)) := by
      simp only [List.append_assoc]
    rw [hre]
    have h1 := NttBoot.joinData hd_ntt_a hd_z8_a (by rw [Ntt.data_length]) (by rw [Ntt.data_length])
    have h2 := NttBoot.joinData hd_c2_a hd_vd_a (by rw [hc2_len]) (by rw [hc2_len])
    have h3 := NttBoot.joinData hd_extra_a h2 (by rw [h.stored]) (by rw [h.stored])
    exact NttBoot.joinData h1 h3 (by rw [List.length_append, Ntt.data_length, List.length_replicate])
      (by rw [List.length_append, Ntt.data_length, List.length_replicate])
  obtain ⟨ntt, ro, book⟩ := p.data_at h data
  have link := p.link h
  have addr : a.getReg .x3 = w (dataBase p.runtime) := by
    rw [ar, hu8_x2, p.base_addr h]
  have hkey_a : ∀ i < 4, a.getMem (w (8 * i)) = sk.extractLsb' (64 * i) 64 := fun i hi =>
    (hfr_all _ (by simp [generated]; omega)).trans (key i hi)
  have hmsg_a : ∀ i < 4, a.getMem (w (48 + 8 * i)) = msg.extractLsb' (64 * i) 64 := fun i hi =>
    (hfr_all _ (by simp [generated]; omega)).trans (message i hi)
  have hlo_a : a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 :=
    (hfr_all 16 (by simp [generated])).trans lo
  have hhi_a : a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 :=
    (hfr_all 24 (by simp [generated])).trans hi
  have input : p.Inputs a sk msg := ⟨data, hkey_a, hmsg_a⟩
  have rTotal :=
    ((((((((((((((rEntry.trans rLzPre).trans rLz).trans rG0).trans rC0).trans rG1).trans rC1).trans rG2).trans rC2).trans
      rG3).trans rF1).trans rG4).trans rF2).trans rG5).trans rDp).trans
      ((rRk.trans rEx).trans (rNtt.trans ua))
  refine ⟨a, _, _, rTotal, ?_, ?_, stack, input, hfr_all,
    top_scatter (link.transform 3) link.topExit (p.layout h).1 ntt ro
      (book 3) ap addr x18 _ hlo_a hhi_a⟩
  · change _ ≤ preSteps
    have h0 : sgLzPreBlock.res.steps = 4 := rfl
    have h1 : sgG0Block.res.steps = 6 := rfl
    have h2 : sgG1Block.res.steps = 4 := rfl
    have h3 : sgG2Block.res.steps = 4 := rfl
    have h4 : sgG3Block.res.steps = 8 := rfl
    have h5 : sgG4Block.res.steps = 3 := rfl
    have h6 : sgG5Block.res.steps = 4 := rfl
    have h7 : sgExitBlock.res.steps = 3 := rfl
    have hc0 : PairedDpGen.copySteps 260 = 669 := by decide
    have hc1 : PairedDpGen.copySteps 6 = 41 := by decide
    have hc2 : PairedDpGen.copySteps 612 = 1549 := by decide
    have hf1 : FoldGen.tabSteps 43 = 5386 := by decide
    have hf2 : FoldGen.tabSteps 54 = 6772 := by decide
    unfold NttGen.genSteps at hkNtt
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hc0, hc1, hc2, hf1, hf2]
    unfold preSteps; omega
  · change _ ≤ preCycles
    have h0 : sgLzPreBlock.res.cycles = 4 := rfl
    have h1 : sgG0Block.res.cycles = 6 := rfl
    have h2 : sgG1Block.res.cycles = 4 := rfl
    have h3 : sgG2Block.res.cycles = 4 := rfl
    have h4 : sgG3Block.res.cycles = 8 := rfl
    have h5 : sgG4Block.res.cycles = 3 := rfl
    have h6 : sgG5Block.res.cycles = 4 := rfl
    have h7 : sgExitBlock.res.cycles = 3 := rfl
    have hc0 : PairedDpGen.copySteps 260 = 669 := by decide
    have hc1 : PairedDpGen.copySteps 6 = 41 := by decide
    have hc2 : PairedDpGen.copySteps 612 = 1549 := by decide
    have hf1 : FoldGen.tabCycles 43 = 7654 := by decide
    have hf2 : FoldGen.tabCycles 54 = 9634 := by decide
    unfold NttGen.genSteps at hkNtt
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hc0, hc1, hc2, hf1, hf2]
    unfold preCycles; omega

private theorem keep_frame {frames : List (Nat × Nat)} {a : MachineState}
    (first : MemEqOutside [generated] s a) (last : MemEqOutside frames a t) :
    MemEqOutside (generated :: frames) s t := by
  intro q hq
  apply (last q (fun r hr => hq r (List.mem_cons_of_mem _ hr))).trans
  apply first
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact hq _ (List.mem_cons_self ..)

def cacheSteps := preSteps + (steps 3+1+(10803233+3))

/-- The signer has executed all coefficient queries and all 412 saved leaves.
No search continuation is needed to reach this point. -/
theorem initial_leaves (h : p.Fits) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.leavesM (S2795.skSeedOf sk)) cacheSteps fun t ys k =>
      t.pc = 0x318c ∧ t.getReg .x2 = 0xfa0000 ∧ t.getReg .x3 = w (Lower.addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (Lower.addr 3) t ∧
      StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      MemEqOutside (generated :: SFit.treeFrame 3 false) s t ∧ k.blocks ≤ 380854 ∧ k.cycles ≤ preCycles+SFit.fresh 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,_,mem,pre⟩ := p.scatter_initial h lay code sk msg
  refine (SimRun.steps_then sa (Lower.leaves_run (p.link h).lower pre)).conseq (Nat.add_le_add_right hm _) ?_
  rintro t ys k ⟨c,⟨pos,reg,tree,book,staged,save,⟨sp,cap,fr⟩,blocks⟩,_,rfl⟩ _
  exact ⟨pos,sp.trans stack,reg,tree,book,staged,save,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩

open ShrincsGolfCandidate.S2795.Machine.Specs

/-- Both search outcomes preserve the key, message and private tables.
The shared child runs after the packed walk are supplied by RVK. -/
theorem driver_of_children (h : p.Fits)
    (children : Sr.TopE.Select.Children p.image 0x3488 sp) : Lower.Driver p.image sp :=
  Sr.TopE.Select.signer (p.link h).picker children

theorem sparseTree_spec (h : p.Fits) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3488 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (preSteps+(steps 3+1+(10803233+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x3484 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ MemEqOutside (generated :: (SFit.treeFrame 3 false ++ Lower.searchFrame)) s t ∧
        c.blocks ≤ 492598 ∧ c.cycles ≤ preCycles+SFit.layer 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,inp,mem,pre⟩ := p.scatter_initial h lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower link.route pre (by rw [stack]; exact p.driver_of_children h children)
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

/-- Signer entry to the packed lower search. The attached image supplies all
four books, the mask rows, and the shared unranking tables. The caller
provides the staged ends and parent parameters, with 64 bytes free below
the stack pointer and 144 above. The legacy mask interface remains in
Machine.IfaceSign for its existing consumers. -/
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
