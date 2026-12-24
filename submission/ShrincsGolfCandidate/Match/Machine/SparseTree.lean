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
import ShrincsGolfCandidate.Match.Machine.DpWaveBoot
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

/-- Compact data segment (43,424 B at 0xff5660):
    `p.extra` (36,016) ++ `Lower.books` (3,136) ++ `fTables` (1,728) ++ `offerBytes` (32) ++
    `FoldStream.src` (1,264) ++ `RankBoot.sgCompact` (1,248). -/
def compactSuffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ DpWaveBoot.signCompactData))

/-- Compact image: entry jumps to `signBootEntry` (`0x7de0`), appends `signBootCode` (220 words at
    `0x7dc8`), and stores `compactSuffix` (43,424 B at `0xff5660`). -/
def image : Image :=
  ⟨DpWaveBoot.signEntryJal :: (p.runtime.code.drop 1 ++ DpWaveBoot.signBootCode), p.compactSuffix⟩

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


theorem runtime_data_eq :
    p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
  change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
    ++ (offerBytes ++ verifyData)) = _
  rw [List.append_assoc]
  rfl

theorem lengths (h : p.Fits) :
    p.runtime.code.length = 7026 ∧ p.runtime.data.length = 165568 ∧
    p.suffix.length = 90944 := by
  have ss : p.suffix.length = 90944 := by
    simp only [suffix,List.length_append,h.stored,Lower.books_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
  have dd := p.runtime_data_eq
  have sz := p.runtime_size h
  have n : p.runtime.data.length = 165568 := by
    rw [dd,List.length_append,List.length_append,Ntt.data_length,List.length_replicate,ss]
  refine ⟨?_,n,ss⟩
  rw [Image.byteSize,n,h.words,h.stored] at sz
  exact (show ∀ k : Nat, 4*k+165568 = 140252+4*4351+36016 → k = 7026 by intro k; omega) _ sz

theorem compact_suffix_length (h : p.Fits) : p.compactSuffix.length = 43424 := by
  simp only [compactSuffix, List.length_append, h.stored, Lower.books_length, fTables_length,
    show offerBytes.length = 32 from rfl, DpWaveBoot.signCompactData_len]

theorem base_addr (h : p.Fits) : dataBase p.runtime = 0xfd7940 := by
  rw [dataBase,(p.lengths h).2.1]; rfl

theorem image_base_addr (h : p.Fits) : dataBase p.image = 0xff5660 := by
  rw [dataBase,show p.image.data = p.compactSuffix from rfl,p.compact_suffix_length h]; rfl

theorem image_code_length (h : p.Fits) : p.image.code.length = 7246 := by
  simp only [image,List.length_cons,List.length_append,List.length_drop,
    (p.lengths h).1,DpWaveBoot.signBootCode_len]

theorem byteSize (h : p.Fits) :
    p.image.byteSize = 18988+4*p.rest.length+p.extra.length := by
  have rsz := p.runtime_size h
  have ⟨cl,dl,_⟩ := p.lengths h
  rw [Image.byteSize,p.image_code_length h,show p.image.data = p.compactSuffix from rfl,
    p.compact_suffix_length h]
  rw [Image.byteSize,cl,dl] at rsz
  omega

theorem valid (h : p.Fits) : p.image.Valid ⟨2753⟩ layout69 := by
  refine ⟨by have := p.byteSize h; have := h.limit; omega,?_,by decide⟩
  intro b mem
  simp only [layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rw [p.image_base_addr h] <;> decide

theorem lift_at {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : 0x1004 ≤ a.toNat) : CodeAt p.image a block := by
  obtain ⟨al,hd,hb,pref⟩ := h
  refine ⟨al,hd,hb,?_⟩
  obtain ⟨j,hj⟩ : ∃ j, (a.toNat - 0x1000) / 4 = j + 1 := ⟨(a.toNat - 0x1000) / 4 - 1,by omega⟩
  change block <+: (DpWaveBoot.signEntryJal :: (p.runtime.code.drop 1 ++ DpWaveBoot.signBootCode)).drop _
  rw [hj, List.drop_succ_cons]
  by_cases hempty : block = []
  · subst hempty; exact List.nil_prefix
  have hpos : 0 < block.length := List.length_pos_of_ne_nil hempty
  have hlen : j ≤ (p.runtime.code.drop 1).length := by
    have hbase : block.length ≤ (p.runtime.code.drop ((a.toNat - 0x1000) / 4)).length := pref.length_le
    rw [List.length_drop] at hbase ⊢
    omega
  rw [List.drop_append_of_le_length hlen, List.drop_drop, show 1 + j = (a.toNat - 0x1000) / 4 by omega]
  obtain ⟨rest, hr⟩ := pref
  exact ⟨rest ++ DpWaveBoot.signBootCode, by
    have := congrArg (· ++ DpWaveBoot.signBootCode) hr
    simpa only [List.append_assoc] using this⟩

theorem entry_at : CodeAt p.image 0x1000#64 [DpWaveBoot.signEntryJal] :=
  ⟨by decide,by decide,by decide,⟨p.runtime.code.drop 1 ++ DpWaveBoot.signBootCode,rfl⟩⟩

theorem signBoot_at (h : p.Fits) : CodeAt p.image 0x7dc8#64 DpWaveBoot.signBootCode := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hidx : ((0x7dc8#64 : Word).toNat - 0x1000) / 4 = 7026 := by decide
  change DpWaveBoot.signBootCode <+:
    (DpWaveBoot.signEntryJal :: (p.runtime.code.drop 1 ++ DpWaveBoot.signBootCode)).drop _
  rw [hidx, show (7026 : Nat) = 7025 + 1 by decide, List.drop_succ_cons,
    List.drop_append_of_le_length (by rw [List.length_drop, (p.lengths h).1]),
    List.drop_eq_nil_of_le (by rw [List.length_drop, (p.lengths h).1]),
    List.nil_append]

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
  have front := p.lift_at (p.old_front h) (by decide)
  have hit : CodeAt p.image Sr.UO.hitPC [0x5480006f#32] := CodeAt.sub front 90 1 (by decide)
  have fail : CodeAt p.image Sr.UO.failPC [0x5480006f#32] := CodeAt.sub front 91 1 (by decide)
  refine ⟨⟨⟨p.lift_at u.offers.1.init (by decide),
            p.lift_at u.offers.1.offer (by decide),
            p.lift_at u.offers.1.word (by decide),
            ⟨p.lift_at u.offers.1.clipped.gate (by decide),
             ⟨p.lift_at u.offers.1.clipped.routines.divmod_128_64 (by decide),
              p.lift_at u.offers.1.clipped.routines.unrank_wots (by decide),
              p.lift_at u.offers.1.clipped.routines.unrank_half (by decide)⟩,
             p.lift_at u.offers.1.clipped.first (by decide)⟩,
            ⟨p.lift_at u.offers.1.unrank.divmod_128_64 (by decide),
             p.lift_at u.offers.1.unrank.unrank_wots (by decide),
             p.lift_at u.offers.1.unrank.unrank_half (by decide)⟩⟩,
           p.lift_at u.offers.2 (by decide)⟩,
          p.lift_at u.walk (by decide),
          p.lift_at u.start (by decide),
          p.lift_at u.stop (by decide),
          p.lift_at u.hit (by decide),
          p.lift_at u.again (by decide),
          p.lift_at u.won (by decide),
          p.lift_at u.lost (by decide),
          fun s => ⟨fun hp => Sr.UO.Retry.jump hit 0x548 rfl hp,
                    fun hp => Sr.UO.Retry.jump fail 0x548 rfl hp⟩⟩

theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime) : Lower.At p.image :=
  ⟨⟨⟨fun l => p.lift_at (u.folds.fold l) (by fin_cases l <;> decide),
     fun l => p.lift_at (u.folds.ret l) (by fin_cases l <;> decide),
     p.lift_at u.folds.bank (by decide)⟩,
    p.lift_at u.folds.flush (by decide),
    p.lift_at u.folds.done (by decide)⟩,
   ⟨⟨p.lift_at u.search.enter (by decide),
     p.lift_at u.search.body (by decide),
     p.lift_at u.search.sort (by decide)⟩,
    p.lift_retry h u.search.retry,
    p.lift_at u.search.clear (by decide),
    p.lift_at u.search.setup (by decide)⟩,
   p.lift_at u.init (by decide),
   p.lift_at u.call (by decide),
   p.lift_at u.cache (by decide),
   p.lift_at u.args (by decide),
   p.lift_at u.top (by decide),
   p.lift_at u.walk (by decide),
   p.lift_at u.miss (by decide)⟩

theorem lift_transform (l : Fin 4) (u : Placed p.runtime l) : Placed p.image l :=
  ⟨p.lift_at u.core (by decide),
   p.lift_at u.prf (by decide),
   p.lift_at u.ret (by decide),
   p.lift_at u.conv (by fin_cases l <;> decide),
   p.lift_at u.fixed (by decide),
   p.lift_at u.sharedDigit (by decide),
   p.lift_at u.back (by decide),
   p.lift_at u.start (by fin_cases l <;> decide),
   p.lift_at u.call (by fin_cases l <;> decide),
   p.lift_at u.reset (by fin_cases l <;> decide),
   p.lift_at u.arg (by fin_cases l <;> decide),
   p.lift_at u.copy (by fin_cases l <;> decide),
   p.lift_at u.move (by fin_cases l <;> decide),
   p.lift_at u.next (by fin_cases l <;> decide)⟩

theorem link (h : p.Fits) : p.LinkAt p.image := by
  have u := p.runtime_link h
  exact ⟨p.lift_lower h u.lower,
    p.lift_at u.route (by decide),
    p.lift_at u.picker (by decide),
    p.lift_at u.children (by decide),
    fun l => p.lift_transform l (u.transform l),
    fun l => p.lift_at (u.lowerExit l) (by fin_cases l <;> decide),
    p.lift_at u.topExit (by decide),
    p.lift_at u.entry (by decide),
    p.lift_at u.beginAt (by decide),
    p.lift_at u.rest (by decide)⟩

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

shrincs_block bootBlock := symRun {} boot 0x39bc#64 4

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

abbrev preSteps : Nat := 13528773
abbrev preCycles : Nat := 13528776
abbrev generated : Nat × Nat := (0xfd0000,0x1000000)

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
  have imgBase : dataBase p.image = 0xff5660 := p.image_base_addr h
  have imgLen : p.image.data.length = 43424 := p.compact_suffix_length h
  have imgEnd : dataBase p.image + p.image.data.length = MEMORY_BYTES := by
    rw [imgBase, imgLen]; rfl
  obtain ⟨hp,sp,d,lo,hi,key,message⟩ :=
    read_initial (im:=p.image) (by rw [imgBase]; decide) imgEnd sub sk msg lay code
  have init_eq : initialState sub .sign (sk,msg) =
      (((dataSt (dataBase p.image) p.image.data).writeBytesAsWords (w 0) (bytes sk)).writeBytesAsWords
        (w 48) (bytes msg)).setReg .x2 (w (dataBase p.image)) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]; rfl
  have zero_range : ∀ q : Word, 80 ≤ q.toNat → q.toNat < 0xff5660 →
      (initialState sub .sign (sk,msg)).getMem q = 0#64 := by
    intro q hlo hhi
    rw [init_eq]
    refine (load_ne _ 48 32 _ q (len_bytes msg) (by decide) (Or.inr (by omega))).trans ?_
    refine (load_ne _ 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by omega))).trans ?_
    exact load_ne initialMachine (dataBase p.image) _ _ q rfl
      (by rw [imgBase, imgLen]; decide) (.inl (by rw [imgBase]; omega))
  let s := initialState sub .sign (sk,msg)
  -- Sub-blocks of signBootCode at 0x7dc8 (220 words)
  have hboot := p.signBoot_at h
  have hcopy : CodeAt p.image 0x7dc8#64 DpWaveBoot.copyHelper :=
    CodeAt.sub hboot 0 6 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hpre1 : CodeAt p.image 0x7de0#64 (DpWaveBoot.signPre.take 5) :=
    CodeAt.sub hboot 6 5 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hpre2 : CodeAt p.image 0x7df4#64 (DpWaveBoot.signPre.drop 5) :=
    CodeAt.sub hboot 11 3 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hfold : CodeAt p.image 0x7e00#64 FoldStream.bodyCode :=
    CodeAt.sub hboot 14 8 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hjmp : CodeAt p.image 0x7e20#64 DpWaveBoot.signJumpRt :=
    CodeAt.sub hboot 22 1 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hrt : CodeAt p.image 0x7e24#64 DpBoot.runtimeCode :=
    CodeAt.sub hboot 23 26 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hsched : CodeAt p.image 0x7e8c#64 DpWaveBoot.dpSchedReloc :=
    CodeAt.sub hboot 49 44 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hcont : CodeAt p.image 0x7e8c#64 DpWaveBoot.contReloc :=
    CodeAt.sub hsched 0 6 (by rw [DpWaveBoot.dpSchedReloc_len]; decide)
  have hrank : CodeAt p.image 0x7f3c#64 RankBoot.sgCode :=
    CodeAt.sub hboot 93 117 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hpost1 : CodeAt p.image 0x8110#64 (DpWaveBoot.signPost.take 6) :=
    CodeAt.sub hboot 210 6 (by rw [DpWaveBoot.signBootCode_len]; decide)
  have hpost2 : CodeAt p.image 0x8128#64 (DpWaveBoot.signPost.drop 6) :=
    CodeAt.sub hboot 216 4 (by rw [DpWaveBoot.signBootCode_len])
  -- Split compactSuffix = prefix40912 ++ FoldStream.src ++ RankBoot.sgCompact
  let prefixData := (((p.extra ++ Lower.books) ++ fTables) ++ offerBytes)
  have hpref_len : prefixData.length = 40912 := by
    simp only [prefixData, List.length_append, h.stored, Lower.books_length, fTables_length,
      show offerBytes.length = 32 from rfl]
  change DataAt (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ DpWaveBoot.signCompactData))
    (dataBase p.image) s at d
  rw [imgBase, ← List.append_assoc (((p.extra ++ Lower.books) ++ fTables)) offerBytes _] at d
  change DataAt (prefixData ++ DpWaveBoot.signCompactData) 0xff5660 s at d
  obtain ⟨d_pref0, d_comp0⟩ := DpBoot.split_data (b := 0xfff630) d
    (by rw [hpref_len]) (by rw [hpref_len])
  rw [DpWaveBoot.signCompactData] at d_comp0
  obtain ⟨d_fold0, d_rank0⟩ := DpBoot.split_data (b := 0xfffb20) d_comp0
    (by rw [FoldStream.src_len]) (by rw [FoldStream.src_len])
  -- 0. Entry jal 0x1000 -> 0x7de0 (1 step)
  have s0 : Steps p.image s 1 1 (s.setPC 0x7de0#64) :=
    Sr.UO.Retry.jump p.entry_at 28128 rfl hp
  -- 1. signPreCall1 (5 steps) + copy1: 40,912 B from 0xff5660 to 0xfd0000 (25,571 steps)
  let s1 := DpWaveBoot.signPreCall1.res.toState (s.setPC 0x7de0#64)
  have st1 := symRun_sound DpWaveBoot.signPreCall1 hpre1 (s.setPC 0x7de0#64) rfl trivial
  obtain ⟨s2, st2, p2, s2_8, _, _, w_copy1, m2⟩ :=
    DpWaveBoot.copyHelper_run hcopy 5114 (s := s1) (src := 0xff5660) (dst := 0xfd0000)
      rfl (by rw [show s1.getReg .x8 = (s.setPC 0x7de0#64).getReg .x2 from rfl,
        MachineState.getReg_setPC, sp, imgBase])
      rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d_pref2 : DataAt prefixData 0xfd0000 s2 := fun i hi =>
    (w_copy1 i (by rw [hpref_len] at hi; omega)).trans (d_pref0 i hi)
  -- 2. signPreFold (3 steps) + FoldStream.run (3,504 steps)
  let s3 := DpWaveBoot.signPreFold.res.toState s2
  have st3 := symRun_sound DpWaveBoot.signPreFold hpre2 s2 (by
    rw [p2, show s1.getReg .x1 = 0x7df4#64 from rfl]; decide) trivial
  have d_fold3 : DataAt FoldStream.src 0xfff630 s3 :=
    DpBoot.keep_data d_fold0 (fun a ha _ => m2 a (by simp; omega))
      (by rw [FoldStream.src_len]; decide)
  obtain ⟨s4, st4, p4, s4_9, _, d_fold4, m4⟩ :=
    FoldStream.run (s := s3) hfold rfl (show s3.getReg .x8 = NttBoot.W FoldStream.tape from s2_8) rfl
      (by change s2.getReg .x8 + 438#64 = _; rw [s2_8]; rfl) d_fold3
  -- 3. signJumpRt (1 step) + contBlockR (6 steps) + tables_run_reloc_spec (149,720 steps)
  let s5 := DpWaveBoot.signJumpRtBlock.res.toState s4
  have st5 := symRun_sound DpWaveBoot.signJumpRtBlock hjmp s4 (by rw [p4]; rfl) trivial
  let s6 := DpWaveBoot.contBlockR.res.toState s5
  have st6 := symRun_sound DpWaveBoot.contBlockR hcont s5 rfl trivial
  have hs6_pad : DpBoot.Pad s6 := by
    intro k hk j hj1 hj2
    have hq : (w (DpBoot.scratch k - 8 * j)).toNat = DpBoot.scratch k - 8 * j :=
      bv_ofNat_toNat_of_lt (by unfold DpBoot.scratch; omega)
    have hne : w (DpBoot.scratch k - 8 * j) ≠ w (DpBoot.scratch 0) := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [hq, bv_ofNat_toNat_of_lt (by unfold DpBoot.scratch; omega)] at this
      unfold DpBoot.scratch at this; omega
    have hmem6 : s6.getMem (w (DpBoot.scratch k - 8 * j)) = s5.getMem (w (DpBoot.scratch k - 8 * j)) := by
      change (DpWaveBoot.contBlockR.res.toState s5).getMem (w (DpBoot.scratch k - 8 * j)) = _
      rw [Result.toState_getMem]
      simp only [DpWaveBoot.contBlockR.res, memEval, Addr.eval, E.eval]
      exact if_neg (by intro he; exact hne he)
    rw [hmem6]
    have hq_lt : (w (DpBoot.scratch k - 8 * j)).toNat = DpBoot.scratch k - 8 * j := hq
    exact (m4 _ (by simp [FoldStream.start, hq_lt]; unfold DpBoot.scratch; omega)).trans
      ((m2 _ (by simp [hq_lt]; unfold DpBoot.scratch; omega)).trans
        (zero_range _ (by rw [hq_lt]; unfold DpBoot.scratch; omega) (by rw [hq_lt]; unfold DpBoot.scratch; omega)))
  have hs6_row : ∀ wp pp, DpBoot.CellRow s6 wp pp 0 := by
    intro wp pp i hi
    cases i with
    | zero =>
      rw [show DpBoot.scratch 0 + 8 * 0 = DpBoot.scratch 0 by omega]
      change s6.getMem (w (DpBoot.scratch 0)) = w (WDp.count wp pp 0 0)
      rw [WDp.count, Nat.zero_sub]
      rfl
    | succ i =>
      have hne : w (DpBoot.scratch 0 + 8 * (i + 1)) ≠ w (DpBoot.scratch 0) := by
        intro heq
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by unfold DpBoot.scratch; omega),
            bv_ofNat_toNat_of_lt (by unfold DpBoot.scratch; omega)] at this
        omega
      have hq_lt : (w (DpBoot.scratch 0 + 8 * (i + 1))).toNat = DpBoot.scratch 0 + 8 * (i + 1) :=
        bv_ofNat_toNat_of_lt (by unfold DpBoot.scratch; omega)
      have hmem6 : s6.getMem (w (DpBoot.scratch 0 + 8 * (i + 1))) =
          s5.getMem (w (DpBoot.scratch 0 + 8 * (i + 1))) := by
        change (DpWaveBoot.contBlockR.res.toState s5).getMem (w (DpBoot.scratch 0 + 8 * (i + 1))) = _
        rw [Result.toState_getMem]
        simp only [DpWaveBoot.contBlockR.res, memEval, Addr.eval, E.eval]
        exact if_neg (by intro he; exact hne he)
      rw [hmem6]
      refine (m4 _ (by simp [FoldStream.start, hq_lt]; unfold DpBoot.scratch; omega)).trans
        ((m2 _ (by simp [hq_lt]; unfold DpBoot.scratch; omega)).trans ?_)
      have hz0 := zero_range (w (DpBoot.scratch 0 + 8 * (i + 1)))
        (by rw [hq_lt]; unfold DpBoot.scratch; omega) (by rw [hq_lt]; unfold DpBoot.scratch; omega)
      rw [show s1.getMem (w (DpBoot.scratch 0 + 8 * (i + 1))) = s.getMem _ from rfl,
          show s.getMem (w (DpBoot.scratch 0 + 8 * (i + 1))) = 0#64 from hz0,
          WDp.count, Nat.zero_sub]
      rfl
  obtain ⟨s7, st7, p7, d_tab7, m7⟩ :=
    DpWaveBoot.tables_run_reloc_spec hrt hsched rfl rfl rfl hs6_row hs6_pad
  have h6_ne : ∀ a : Word, a.toNat ≠ DpBoot.scratch 0 → s6.getMem a = s4.getMem a := by
    intro a ha
    change (DpWaveBoot.contBlockR.res.toState s5).getMem a = _
    rw [Result.toState_getMem]
    simp only [DpWaveBoot.contBlockR.res, memEval, Addr.eval, E.eval]
    exact if_neg (by intro he; subst he; exact ha (by decide))
  -- 4. RankBoot.sg_install (24,367 steps)
  have d_rank7 : DataAt RankBoot.sgCompact 0xfffb20 s7 :=
    DpBoot.keep_data d_rank0
      (fun a ha hb =>
        have : a.toNat < 16777216 := by rw [RankBoot.sgCompact_len] at hb; omega
        (m7 a (by simp; unfold DpBoot.scratch; omega)).trans
          ((h6_ne a (by unfold DpBoot.scratch; omega)).trans
            ((m4 a (by simp [FoldStream.start]; omega)).trans (m2 a (by simp; omega)))))
      (by rw [RankBoot.sgCompact_len]; decide)
  obtain ⟨s8, st8, p8, d_tail8, m8⟩ :=
    RankBoot.sg_install hrank p7 d_rank7
  -- 5. signPostCall2 (6 steps) + copy2: 40,912 B from 0xfd0000 to 0xfe9cc0 (25,571 steps)
  let s9 := DpWaveBoot.signPostCall2.res.toState s8
  have st9 := symRun_sound DpWaveBoot.signPostCall2 hpost1 s8 p8 trivial
  obtain ⟨s10, st10, p10, _, _, _, w_copy2, m10⟩ :=
    DpWaveBoot.copyHelper_run hcopy 5114 (s := s9) (src := 0xfd0000) (dst := 0xfe9cc0)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- 6. signPostExit (4 steps): x2 = 0xfe9cc0, sd x0, -8(x2), jal 0x1604
  let s11 := DpWaveBoot.signPostExit.res.toState s10
  have st11 := symRun_sound DpWaveBoot.signPostExit hpost2 s10 (by
    rw [p10, show s9.getReg .x1 = 0x8128#64 from rfl]; decide) trivial
  have h11_ne : ∀ a : Word, a.toNat ≥ 0xfe9cc0 → s11.getMem a = s10.getMem a := by
    intro a ha
    change (DpWaveBoot.signPostExit.res.toState s10).getMem a = _
    rw [Result.toState_getMem]
    simp only [DpWaveBoot.signPostExit.res, memEval, Addr.eval, E.eval]
    exact if_neg (by intro he; subst he; simp at ha)
  -- Reconstruct p.suffix = prefixData ++ verifyData at 0xfe9cc0
  have d_pref11 : DataAt prefixData 0xfe9cc0 s11 := by
    intro i hi
    have hi_lt : i < 5114 := by rw [hpref_len] at hi; omega
    have ha_src : (w (0xfd0000 + 8 * i)).toNat = 0xfd0000 + 8 * i :=
      bv_ofNat_toNat_of_lt (by omega)
    rw [h11_ne _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact (w_copy2 i hi_lt).trans
      ((m8 _ (by simp [ha_src]; omega)).trans
        ((m7 _ (by simp [ha_src]; unfold DpBoot.scratch; omega)).trans
          ((h6_ne _ (by rw [ha_src]; unfold DpBoot.scratch; omega)).trans
            ((m4 _ (by simp [FoldStream.start, ha_src]; omega)).trans (d_pref2 i hi)))))
  have d_fold11 : DataAt FoldStream.dst 0xff3c90 s11 :=
    DpBoot.keep_data d_fold4
      (fun a ha hb => by
        rw [FoldStream.dst_len] at hb
        rw [h11_ne a (by omega)]
        exact (m10 a (by simp; omega)).trans
          ((m8 a (by simp; omega)).trans
            ((m7 a (by simp; unfold DpBoot.scratch; omega)).trans
              (h6_ne a (by unfold DpBoot.scratch; omega)))))
      (by rw [FoldStream.dst_len]; decide)
  have d_tab11 : DataAt DpBoot.tables 0xff4a40 s11 :=
    DpBoot.keep_data d_tab7
      (fun a ha hb => by
        rw [DpBoot.table_bytes] at hb
        rw [h11_ne a (by omega)]
        exact (m10 a (by simp; omega)).trans (m8 a (by simp; omega)))
      (by rw [DpBoot.table_bytes]; decide)
  have d_tail11 : DataAt DpBoot.fixedTail 0xffcf70 s11 :=
    DpBoot.keep_data d_tail8 (fun a ha hb => by
      rw [h11_ne a (by omega)]
      exact m10 a (by simp; omega))
      (by rw [DpBoot.tail_len]; decide)
  have d_vd11 : DataAt verifyData 0xff3c90 s11 := by
    rw [DpBoot.original]
    have hft := NttBoot.joinData d_fold11 d_tab11 (by rw [FoldStream.dst_len]) (by rw [FoldStream.dst_len])
    exact NttBoot.joinData hft d_tail11
      (by rw [List.length_append, show DpBoot.folds.length = 3504 from FoldStream.dst_len, DpBoot.table_bytes])
      (by rw [List.length_append, show DpBoot.folds.length = 3504 from FoldStream.dst_len, DpBoot.table_bytes])
  have ss' : DataAt p.suffix (0xfd7940 + 74624) s11 := by
    change DataAt (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData)) 0xfe9cc0 s11
    rw [← List.append_assoc ((p.extra ++ Lower.books) ++ fTables) offerBytes verifyData]
    exact NttBoot.joinData d_pref11 d_vd11 (by rw [hpref_len]) (by rw [hpref_len])
  have sp' : s11.getReg .x2 = w (0xfd7940 + 74624) := rfl
  have pad' : s11.getMem (w (0xfd7940 + 74616)) = 0#64 := rfl
  -- 7. NttBoot.install (0x1604) -> boot_tail
  obtain ⟨g,gs,gc,genRun,hgs,hgc,gp,gr,gdata,gmem⟩ :=
    NttBoot.install (s := s11) (a := 0xfd7940) (suffix := p.suffix)
      p.convert_driver_at ⟨0x1ffcf0, rfl, rfl⟩ rfl sp' (by decide)
      (by rw [(p.lengths h).2.2]; decide) pad' ss'
  obtain ⟨a,ua,ap,ar,stack,x18,am⟩ := p.boot_tail (s := g) h gp
  have mem : MemEqOutside [generated] s a := by
    intro q hq
    rw [am q]
    have hg := gmem q (by simp only [generated, List.forall_mem_singleton] at hq ⊢; omega)
    rw [hg]
    simp only [generated, List.forall_mem_singleton] at hq
    have hs6_eq : s6.getMem q = s4.getMem q := by
      change (DpWaveBoot.contBlockR.res.toState s5).getMem q = _
      rw [Result.toState_getMem]
      simp only [DpWaveBoot.contBlockR.res, memEval, Addr.eval, E.eval]
      exact if_neg (by intro he; subst he; simp at hq)
    have hs11_eq : s11.getMem q = s10.getMem q := by
      change (DpWaveBoot.signPostExit.res.toState s10).getMem q = _
      rw [Result.toState_getMem]
      simp only [DpWaveBoot.signPostExit.res, memEval, Addr.eval, E.eval]
      exact if_neg (by intro he; subst he; simp at hq)
    exact hs11_eq.trans ((m10 q (by simp; omega)).trans
      ((m8 q (by simp; omega)).trans
        ((m7 q (by simp; unfold DpBoot.scratch; omega)).trans
          (hs6_eq.trans ((m4 q (by simp [FoldStream.start]; omega)).trans (m2 q (by simp; omega)))))))
  have data : DataAt p.runtime.data (dataBase p.runtime) a := by
    rw [p.base_addr h, p.runtime_data_eq]
    intro i hi
    exact (am _).trans (gdata i hi)
  obtain ⟨ntt,ro,book⟩ := p.data_at h data
  have link := p.link h
  have addr : a.getReg .x3 = w (dataBase p.runtime) := by
    rw [p.base_addr h]; exact ar.trans gr
  have lowEq (q : Word) (hq : q.toNat < 80) : a.getMem q = s.getMem q :=
    mem q (by simp only [generated, List.forall_mem_singleton]; omega)
  have input : p.Inputs a sk msg :=
    ⟨data,fun i ii => (lowEq _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (key i ii),
          fun i ii => (lowEq _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (message i ii)⟩
  have hst_sum := DpWaveBoot.signPreCall1.res.steps + DpWaveBoot.signPreFold.res.steps +
    DpWaveBoot.signJumpRtBlock.res.steps + DpWaveBoot.contBlockR.res.steps +
    DpWaveBoot.signPostCall2.res.steps + DpWaveBoot.signPostExit.res.steps
  have _ : DpWaveBoot.signPreCall1.res.steps = 5 := rfl
  have _ : DpWaveBoot.signPreFold.res.steps = 3 := rfl
  have _ : DpWaveBoot.signJumpRtBlock.res.steps = 1 := rfl
  have _ : DpWaveBoot.contBlockR.res.steps = 6 := rfl
  have _ : DpWaveBoot.signPostCall2.res.steps = 6 := rfl
  have _ : DpWaveBoot.signPostExit.res.steps = 4 := rfl
  have _ : DpWaveBoot.signPreCall1.res.cycles = 5 := rfl
  have _ : DpWaveBoot.signPreFold.res.cycles = 3 := rfl
  have _ : DpWaveBoot.signJumpRtBlock.res.cycles = 1 := rfl
  have _ : DpWaveBoot.contBlockR.res.cycles = 6 := rfl
  have _ : DpWaveBoot.signPostCall2.res.cycles = 6 := rfl
  have _ : DpWaveBoot.signPostExit.res.cycles = 4 := rfl
  exact ⟨a, 228759 + gs + 8, 228759 + gc + 8,
    ((((((((((s0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6).trans st7).trans
      st8).trans (st9.trans st10)).trans (st11.trans genRun)).trans ua |>
      (fun h => Steps.of_eq h (by omega) (by omega)),
    by unfold preSteps; omega, by unfold preCycles; omega, stack, input, mem,
    top_scatter (link.transform 3) link.topExit (p.layout h).1 ntt ro
      (book 3) ap addr x18 _
      ((lowEq 16 (by decide)).trans lo) ((lowEq 24 (by decide)).trans hi)⟩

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
