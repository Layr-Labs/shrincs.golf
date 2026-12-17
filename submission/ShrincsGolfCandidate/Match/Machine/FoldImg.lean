-- Modified 2026-12-17 (Yukon, link V1): verifier fold rolled into counted pair/mask loops (829 -> 214 words), after ty-perbole's PR 1006 (submission d31e404c); fold code and proofs adapted from their files; base Yukon link U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-16. Count pairs in the verifier and share the three root calls.
-- Modified 2026-12-16 by ty-perbole. Relink the fold after mask loops and shared pair stores.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Enter the two-stream fold layout through x8.
-- Modified 2026-12-16 by PiHiker. Link the shared trace routines and count the call and return at each chain.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Adjust address loads to the shared data layout. Relocate absolute addresses for shared width-43 tables. Reassemble the fold-table addresses. Relocate the fold table addresses.
import ShrincsGolfCandidate.Match.Machine.FoldCalls
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.S54F.Fold

/-! # Shared fold tables, verifier loop sites and signer leaf calls

The legacy image links remain at the end for the old tree callers. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base

namespace Survive

private theorem eq_of_slices {xs ys : List Byte} {width count : Nat}
    (rows : ∀ i : Fin count, (xs.drop (i.val * width)).take width =
      (ys.drop (i.val * width)).take width)
    (tail : xs.drop (count * width) = ys.drop (count * width)) : xs = ys := by
  induction count generalizing xs ys with
  | zero => simpa using tail
  | succ n ih =>
    have head : xs.take width = ys.take width := by simpa using rows ⟨0, by omega⟩
    have rest : xs.drop width = ys.drop width := by
      apply ih
      · intro i
        simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using rows i.succ
      · simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using tail
    calc
      xs = xs.take width ++ xs.drop width := (List.take_append_drop _ _).symm
      _ = ys.take width ++ ys.drop width := by rw [head, rest]
      _ = ys := List.take_append_drop _ _

private theorem evenTable_link :
    dataSections.getD 1 (0, []) = (RO_FOLD_EVEN, paddedFoldTable (S54F.package91 0)) := by
  refine Prod.ext rfl (eq_of_slices (width := 216) (count := 9) ?_ ?_)
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel

private theorem oddTable_link :
    dataSections.getD 0 (0, []) = (RO_FOLD_ODD, paddedFoldTable (S54F.package91 1)) := by
  refine Prod.ext rfl (eq_of_slices (width := 172) (count := 9) ?_ ?_)
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel

private theorem paddedFoldTable_congr {r s : S54F.Row}
    (hm : r.m = s.m) (hw : htW r.layer = htW s.layer) :
    paddedFoldTable r = paddedFoldTable s := by
  have hschedule (i d : Nat) : r.schedule (r.plain + i) d = s.schedule (s.plain + i) d := by
    simp [S54F.Row.schedule, S54F.Row.offset, hm]
  have hprefix (i d : Nat) :
      foldPrefixMask r (r.plain + i) d = foldPrefixMask s (s.plain + i) d := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [foldPrefixMask, ih, hschedule]
  have hrow (i : Nat) : foldTableRow r i = foldTableRow s i := by
    simp only [foldTableRow, hw, hschedule, hprefix]
  simp only [paddedFoldTable, foldTable, funext hrow]

/-- Verifier's two embedded sections, with one table shared by each parity. -/
theorem foldTable_link (l : Fin 4) :
    dataSections.getD (1 - l.val % 2) (0, []) =
      ((if l.val % 2 = 0 then RO_FOLD_EVEN else RO_FOLD_ODD), paddedFoldTable (S54F.package91 l)) := by
  fin_cases l
  · exact evenTable_link
  · exact oddTable_link
  · change dataSections.getD 1 (0, []) = (RO_FOLD_EVEN, paddedFoldTable (S54F.package91 2))
    rw [← paddedFoldTable_congr (r := S54F.package91 0) (by decide) (by decide)]
    exact evenTable_link
  · change dataSections.getD 0 (0, []) = (RO_FOLD_ODD, paddedFoldTable (S54F.package91 3))
    rw [← paddedFoldTable_congr (r := S54F.package91 1) (by decide) (by decide)]
    exact oddTable_link

namespace Fold91

/-- The caller may use the scattered start matrix or the 528-byte selected
leaf buffer. The output is always the three-root slot for the same leaf. -/
theorem Space.fresh {l : Fin 4} {lf : Nat} (hl : lf < htN l) :
    Space (0x50000+24*(row91 l).size*lf) (0xd4000+72*lf) := by
  have n : htN l ≤ 992 := by fin_cases l <;> decide
  have count : (row91 l).size ≤ 22 := by have := (row91 l).shape.1; unfold S54F.Row.size; omega
  have limit := Nat.mul_le_mul (Nat.mul_le_mul_left 24 count) (show lf ≤ 991 by omega)
  constructor
  · omega
  · omega
  · rw [Nat.mul_assoc]; omega
  · omega
  · omega
  · omega

theorem Space.selected {l : Fin 4} {lf : Nat} (hl : lf < htN l) :
    Space 0x3c000 (0xd4000+72*lf) := by
  have h := Space.fresh hl
  exact ⟨by decide,by decide,by decide,h.dstLo,h.dstHi,h.dst8⟩

/-- A common relocation rule for the keygen and signer body blocks. -/
theorem placed {image : Image} {entry : Word} {before after : List (BitVec 32)} {l : Fin 4}
    (link : CodeAt image entry (before ++ (leafCode l ++ after))) :
    CodeAt image (next entry before) (leafCode l) :=
  (split_code (split_code link).2).1

theorem leaf_length (l : Fin 4) :
    (leafCode l).length = if l.val % 2 = 0 then 681 else 711 := by
  fin_cases l <;> decide +kernel

/-- Exact execution charges, from the first start load to the last root store. -/
theorem leaf_charge (l : Fin 4) :
    total l (row91 l).size =
      if l.val % 2 = 0 then ⟨22191,168975,1112,1112⟩
      else if l.val = 1 then ⟨18387,140091,922,922⟩ else ⟨18423,140391,924,924⟩ := by
  fin_cases l <;> decide +kernel

theorem section_mem (l : Fin 4) : (tabBase l, paddedFoldTable (row91 l)) ∈ dataSections := by
  have ht : 1-l.val%2 < dataSections.length := by fin_cases l <;> decide +kernel
  have eq := foldTable_link l
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] at eq
  exact (show dataSections[1-l.val%2] = _ from eq) ▸ List.getElem_mem ht

theorem sign_section (l : Fin 4) :
    (tabBase l, paddedFoldTable (row91 l)) ∈ signDataSections :=
  List.mem_cons_of_mem _ (section_mem l)

theorem loaded {s : MachineState} (ro : RodataAt s) (l : Fin 4) :
    DataAt (paddedFoldTable (row91 l)) (tabBase l) s :=
  ro.section (section_mem l)

/-- The loop entry depends only on whether a chain absorbs siblings. -/
def verifyIndex (l : Fin 4) (c : Nat) :=
  if c < (row91 l).plain then 170 else 191

private def LoopMatch (l : Fin 4) (c : Nat) :=
  let words := loopCode (plainAt l c)
  verifyIndex l c + words.length ≤ 214 ∧
    (foldWords.drop (verifyIndex l c)).take words.length = words

set_option maxHeartbeats 800000 in
private theorem loop_match (l : Fin 4) (c : Nat) : LoopMatch l c := by
  by_cases h : c < (row91 l).plain
  · have hp : plainAt l c = true := by simp [plainAt,h]
    simp only [LoopMatch,verifyIndex,if_pos h,hp]
    decide +kernel
  · have hp : plainAt l c = false := by simp [plainAt,h]
    simp only [LoopMatch,verifyIndex,if_neg h,hp]
    decide +kernel

theorem verify_loop (l : Fin 4) (c : Nat) (_hc : c < (row91 l).size) :
    CodeAt verifyImage (VF_PC_fold + BitVec.ofNat 64 (4 * verifyIndex l c)) (loopCode (plainAt l c)) := by
  have m := loop_match l c
  obtain ⟨b,e⟩ := m
  have h := CodeAt.sub codeAt_fold (verifyIndex l c) (loopCode (plainAt l c)).length
    (by rw [foldWords_length]; exact b)
  rw [e] at h
  exact h

theorem verify_chain (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) :
    RunChain verifyImage (VF_PC_fold + BitVec.ofNat 64 (4 * verifyIndex l c)) l c :=
  run_chain l c (verify_loop l c hc)


namespace Trace

theorem placed {image : Image} {entry : Word} {before after : List (BitVec 32)} {l : Fin 4}
    (link : CodeAt image entry (before ++ (Compact.leafCode l ++ after))) :
    CodeAt image (next entry before) (Compact.leafCode l) :=
  (split_code (split_code link).2).1

theorem leaf_length (l : Fin 4) :
    (Compact.leafCode l).length = if l.val%2 = 0 then 150 else 156 := by
  fin_cases l <;> decide +kernel

theorem active_charge (l : Fin 4) (hl : l.val < 3) (lf : Nat) :
    Compact.price l (first l lf) (row91 l).size =
      if l.val = 1 then ⟨22340,144044,922,922⟩ else ⟨26892,173676,1112,1112⟩ := by
  have low : isTop l = false := decide_eq_false (by omega)
  simp only [Compact.price,Compact.bodyPrice,first,putCost,low,Bool.false_eq_true,if_false,count,Fold91.leaf_charge]
  fin_cases l <;> first | rfl | contradiction

/-- Body cost before the caller's header and loop control. The bitmap
term telescopes across leaf boundaries, with one final store after T3. -/
def topCharge (n : Nat) : ExecCost :=
  let d := putCost 3 (946*n)
  ⟨18600*n+d,140568*n+d,924*n,924*n⟩

theorem top_charge (lf : Nat) :
    (topCharge lf).add (Compact.price 3 (first 3 lf) (row91 3).size) = topCharge (lf+1) := by
  have mono := put_mono 3 (show lf*946 ≤ lf*946+946 by omega)
  rw [Compact.price,Compact.bodyPrice,Fold91.leaf_charge,count,show (row91 3).size = 22 from rfl]
  rw [show first 3 lf = lf*946 from rfl,show (3 : Fin 4).val = 3 from rfl,show SFit.activeCount 3 = 946 from rfl]
  simp only [topCharge,show 3%2 = 1 from rfl,
    show (1 : Nat) ≠ 0 by decide,show (3 : Nat) ≠ 1 by decide,if_false,
    ExecCost.add,ExecCost.mk.injEq,show 946*(lf+1) = lf*946+946 by omega,show 946*lf = lf*946 by omega]
  omega

theorem top_complete :
    (topCharge 412).add ⟨1,1,0,0⟩ = ⟨10799484,61050300,380688,380688⟩ := by decide

open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (seqM)
open SFit (bitmap cacheEnd points)
set_option maxRecDepth 8000
variable {image : Image} {base : Word} {s t : MachineState} {co : List Nat}

/-- The signer appends a return instruction to each saved leaf body. -/
theorem leaf_return {l : Fin 4} {tree lf src dst : Nat} (sp : Space src dst) (hlo : lf < htN l)
    (bank : Compact.Sites image) (origin : base = Compact.saved l)
    (link : CodeAt image (Compact.core l) (Compact.leafCode l))
    (back : CodeAt image (next (Compact.core l) (Compact.leafCode l)) [0x00008067#32]) (pc : s.pc = base)
    (mode : s.getReg .x8 = base)
    (g : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s)
    (cur : Cursor l (first l lf) s) :
    SimRun image s (htLeafM l tree lf co true) ((Compact.price l (first l lf) (row91 l).size).steps+1)
      fun t y k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ y.1.length = 3 ∧
        (∀ i < 3, NodeAt t (W (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ Compact.Move l dst (first l lf) (afterLeaf l lf) s t ∧
        Recorded l lf y.2 t ∧ k = (Compact.price l (first l lf) (row91 l).size).add ⟨1,1,0,0⟩ := by
  have pre := Compact.enter_mode (l := l) (tr := true) (Or.inl rfl) bank (pc.trans origin)
  let v := s.setPC (Compact.core l)
  have gv : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) v :=
    Compact.leave_gen _ g
  have cv : Cursor l (first l lf) v := by simpa [Cursor,v] using cur
  have run := Compact.leaf_run sp hlo bank rfl (show v.getReg .x8 = Compact.saved l from mode.trans origin)
    link rfl gv cv
  refine (SimRun.steps_then pre run).then_steps_var ?_
  rintro u y k ⟨_,⟨p,len,out,b,m,r,rfl⟩,_,rfl⟩ _
  refine ⟨1,1,_,le_rfl,Steps.of_ret back 0 rfl u (by simpa using p),?_,len,out,?_,?_,?_,rfl⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [m.regs .x1 (by decide)]; rfl
  · exact b.keep ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · exact ⟨m.regs,m.mem,by simpa [Cursor] using m.cursor,
      fun a ha y h => by simpa [Point,acc,lowAt,NodeAt] using m.keep a ha y h,m.le⟩
  · exact ⟨r.len,r.size,fun c hc j hj => by simpa [Point,acc,lowAt,NodeAt] using r.point c hc j hj⟩

namespace TopLoop

/-! The 48-word driver is relocatable. Its two absolute targets are the
saved T3 body and final bitmap store in the signer. No stack is needed.
x8 and x18 hold the targets, x19 the leaf index and x20 the limit. -/
def setup : List (BitVec 32) :=
  [0x00003437#32,0xa1440413#32,0x00003937#32,0x00890913#32,0x00000993#32,
   0x19c00a13#32,0x000d44b7#32,0x00050ab7#32,0x00003b37#32,0x600b0b13#32,
   0x00ff4bb7#32,0xc90b8b93#32,0x00100fb7#32,0x006f2737#32,0x78070713#32,
   0x00000793#32,0x04000593#32,0x01b59c93#32,0x00001d37#32,0x040d0613#32,
   0x08700d93#32,0x00000293#32,0x000d3423#32,0x020d3023#32,0x020d3423#32,
   0x020d3823#32,0x020d3c23#32,0x000b3823#32,0x040b3c23#32,0x0a0b3023#32,
   0x0e0b3423#32,0x120b3823#32,0x160b3c23#32,0x1c0b3023#32,0x200b3423#32,
   0x240b3823#32,0x280b3c23#32,0x1e0b3423#32,0x1e0b3823#32]
def header := [0x01099c13#32,0x00003337#32,0x01836c33#32]
def advance := [0x04848493#32,0x210a8a93#32,0x00198993#32,0xff4992e3#32]
def code := setup ++ (header ++ ([0x000400e7#32] ++ (advance ++ [0x000900e7#32])))

structure Sites (im : Image) : Prop where
  bank : Compact.Sites im
  body : CodeAt im 0x2d94 (Compact.leafCode 3)
  back : CodeAt im (next 0x2d94 (Compact.leafCode 3)) [0x00008067#32]
  flush : CodeAt im 0x3008 flushCode
  done : CodeAt im 0x300c [0x00008067#32]

def src (i : Nat) := 0x50000+528*i
def dst (i : Nat) := 0xd4000+72*i
def rows (i : Nat) := (dst i,dst 412) :: slab 3 :: chRng
def Starts (co : List Nat) (s : MachineState) : Prop :=
  ∀ i < 412, ∀ c < 22, NodeAt s (W (src i+24*c)) (startOf 3 co i c)
def resume (base : Word) (i : Nat) := if i = 412 then base+188 else base+156

structure State (co : List Nat) (base : Word) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = resume base i
  x8 : s.getReg .x8 = 0x2a14
  x18 : s.getReg .x18 = 0x3008
  x19 : s.getReg .x19 = W i
  x20 : s.getReg .x20 = W 412
  x5 : s.getReg .x5 = 0
  x9 : s.getReg .x9 = W (dst i)
  x11 : s.getReg .x11 = 64
  x12 : s.getReg .x12 = ADDR_HOUT
  x21 : s.getReg .x21 = W (src i)
  x22 : s.getReg .x22 = 0x3600
  x23 : s.getReg .x23 = W (tabBase 3)
  x25 : s.getReg .x25 = 1#64 <<< 33
  x26 : s.getReg .x26 = 0x1000
  x27 : s.getReg .x27 = 135
  cur : Cursor 3 (i*946) s
  input : Starts co s
  buf : Buffers 3 0 0 (fun _ _ => 0) s

shrincs_block initStep := symRun {} setup 0x1000#64 39
shrincs_block hdrStep := symRun {} header 0x1000#64 3
shrincs_block nextStep := symRun {} advance 0x1000#64 4

variable {i : Nat}
theorem Starts.keep (h : Starts co s)
    (m : ∀ a : Word, 0x50000 ≤ a.toNat → a.toNat < 0xd4000 → t.getMem a = s.getMem a) :
    Starts co t := by
  intro j hj c hc
  apply node_keep (by unfold src; omega) (h j hj c hc)
  intro a ha hb
  unfold src at ha hb
  exact m a (by omega) (by omega)

private theorem init_frame (pc : Word) (s : MachineState) :
    MemEqOutside chRng s (initStep.res.st.toState s pc) := by
  apply SymState.memEqOutside
  have avoid (a b : Word) (ha : ∀ r ∈ chRng, a.toNat < r.1 ∨ r.2 ≤ a.toNat)
      (hb : (0x1000 ≤ b.toNat ∧ b.toNat < 0x1060) ∨ (0x3600 ≤ b.toNat ∧ b.toNat < 0x38d0)) :
      a ≠ b := by
    rintro rfl
    simp [chRng] at ha
    omega
  intro kv hk a ha
  apply avoid a _ ha
  simp only [initStep.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  repeat' rcases hk with rfl | hk
  all_goals simp only [Addr.eval]; decide

theorem init_run (hc : CodeAt image base setup) (pc : s.pc = base)
    (start : Starts co s) (ro : DataAt (paddedFoldTable (row91 3)) (tabBase 3) s) :
    ∃ t, Steps image s 39 39 t ∧ State co base 0 t ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside chRng s t := by
  have step := symRun_reloc initStep rfl hc s pc (by
    simp only [Result.obligs,initStep.res,Oblig.all])
  have m := init_frame (initStep.res.pc.eval s + (base-0x1000#64)) s
  refine ⟨_,step,?_,rfl,m⟩
  refine ⟨bv_reloc_eq base _ 156 rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [Cursor,if_pos (by decide)]
    exact ⟨rfl,rfl,fun b _ => by change (0#64).getLsbD b = false; simp⟩
  · exact start.keep fun a ha hb => m a (by simp [chRng]; omega)
  apply Buffers.init
  · exact table_keep_high ro (fun a ha => m a (by simp [chRng]; omega))
  · rfl
  · intro j hj
    interval_cases j <;> rfl
  · intro j hj
    change j < 10 at hj
    interval_cases j <;> rfl
  · intro j _ pad
    change j < 7 ∧ 13 ≤ 2*j+1 at pad
    rw [show j = 6 by omega]
    exact ⟨rfl,rfl⟩

private theorem call_run {r : Reg} {op : BitVec 32} {addr : Word}
    (hc : CodeAt image base [op]) (pc : s.pc = base)
    (decode : decodeInstruction op = some (.base (.JALR .x1 r 0)))
    (target : s.getReg r = addr) (aligned : addr &&& ~~~1#64 = addr) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = addr ∧ t.getReg .x1 &&& ~~~1#64 = base+4 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf := (CodeAt.fetch_at hc 0 op rfl s (by simpa using pc)).trans decode
  have step : ordinaryStep s (.base (.JALR .x1 r 0)) = some ((s.setReg .x1 (s.pc+4)).setPC addr) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,target]
    exact congrArg _ aligned
  refine ⟨_,Steps.step hf step (Steps.refl _),rfl,?_,?_,fun _ => rfl⟩
  · change (s.pc+4) &&& ~~~1#64 = _
    rw [pc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add]
    change (base.toNat + 4) % 2^64 % 2 = 0
    omega
  · intro j hj
    cases j <;> first | rfl | contradiction

private theorem next_run (hc : CodeAt image (base+172) advance) (pc : s.pc = base+172)
    (idx : s.getReg .x19 = W i) (limit : s.getReg .x20 = W 412) (hi : i < 412) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = resume base (i+1) ∧
      t.getReg .x19 = W (i+1) ∧ t.getReg .x9 = s.getReg .x9 + 72 ∧
      t.getReg .x21 = s.getReg .x21 + 528 ∧ RegsPreserved [.x9,.x19,.x21] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have step := symRun_reloc nextStep rfl hc s pc trivial
  have inc : s.getReg .x19 + 1#64 = W (i+1) := by rw [idx,W,W,BitVec.ofNat_add]
  refine ⟨_,step,?_,inc,rfl,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  have eq : W (i+1) = W 412 ↔ i+1 = 412 := by
    rw [W,W,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
  rw [SymState.toState_pc]
  simp only [resume,nextStep.res,E.eval,BinOp.eval,CmpOp.eval,inc,limit,bne_iff_ne,ne_eq,eq,ite_not]
  split
  · exact bv_reloc_off base 172 4112 188 rfl
  · exact bv_reloc_off base 172 4080 156 rfl

private theorem point_same {rs : List Reg} (reg : RegsPreserved rs s t) (h15 : Reg.x15 ∉ rs)
    (mem : ∀ a, t.getMem a = s.getMem a) {j : Nat} {y : Node} (p : Point 3 i j s y) :
    Point 3 i j t y := by
  simp only [Point,show isTop 3 = true by decide,if_true,lowAt,acc,mem,reg _ h15]
  exact p

private theorem cursor_same {rs : List Reg} (reg : RegsPreserved rs s t)
    (h14 : Reg.x14 ∉ rs) (h15 : Reg.x15 ∉ rs) (h31 : Reg.x31 ∉ rs) (h : Cursor 3 i s) :
    Cursor 3 i t := by
  simp only [Cursor,reg _ h14,reg _ h15,reg _ h31]
  exact h

private theorem buf_same (b : Buffers 3 0 0 (fun _ _ => 0) s)
    (mem : ∀ a, t.getMem a = s.getMem a) : Buffers 3 0 0 (fun _ _ => 0) t := by
  refine Buffers.init (table_keep_high b.ro fun a _ => mem a) ((mem _).trans b.treeWord)
    (fun j hj => (mem _).trans (b.zeros (by decide) j hj))
    (fun j hj => (mem _).trans (b.pairs j hj).treeWord) ?_
  intro j hj pad
  have low := (b.pairs j hj).snd (.inl pad)
  rw [S54F.Row.pair,if_pos pad] at low
  exact ⟨(mem _).trans low.1,(mem _).trans low.2⟩

private abbrev regs := [.x1,.x6,.x24] ++ Compact.clob

theorem enter (hc : CodeAt image base code) (hi : i < 412) (h : State co base i s) :
    ∃ u, Steps image s 4 4 u ∧ u.pc = 0x2a14 ∧ u.getReg .x1 &&& ~~~1#64 = base+172 ∧
      RegsPreserved [.x1,.x6,.x24] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      GenAt 3 0 i (src i) (dst i) (startOf 3 co i) 0 (fun _ _ => 0) u ∧ Cursor 3 (i*946) u := by
  obtain ⟨a,b⟩ := split_code (split_code hc).2
  have hd : CodeAt image (base+156) header := a
  have pc := h.pc
  rw [resume,if_neg hi.ne] at pc
  have step := symRun_reloc hdrStep rfl hd s pc trivial
  let p := hdrStep.res.pc.eval s + (base+156-0x1000#64)
  let v := hdrStep.res.st.toState s p
  have vp : v.pc = base+168 := bv_reloc_off base 156 4108 168 rfl
  have link : CodeAt image (base+168) [0x000400e7#32] := by
    have link := (split_code b).1
    change CodeAt image (base+156+12) _ at link
    rw [BitVec.add_assoc] at link
    exact link
  obtain ⟨u,vu,up,ra,ur,um⟩ := call_run link vp rfl (show v.getReg .x8 = 0x2a14 from h.x8) rfl
  have r : RegsPreserved [.x1,.x6,.x24] s u :=
    (show RegsPreserved [.x6,.x24] s v from SymState.regsPreserved rfl s p).trans ur (by decide) (by decide)
  have m : ∀ a, u.getMem a = s.getMem a := fun a => (um a).trans (SymState.memEq_of_nil rfl s p a)
  have b := buf_same h.buf m
  refine ⟨_,step.trans vu,up,?_,r,m,?_,cursor_same r (by decide) (by decide) (by decide) h.cur⟩
  · rw [ra,BitVec.add_assoc]; rfl
  refine ⟨(h.input.keep (t := u) fun a _ _ => m a) i hi,b,b.zeros (by decide),fun j hj => by omega,
    (r _ (by decide)).trans h.x5,(r _ (by decide)).trans h.x9,(r _ (by decide)).trans h.x11,
    (r _ (by decide)).trans h.x12,(r _ (by decide)).trans h.x21,(r _ (by decide)).trans h.x22,
    (r _ (by decide)).trans h.x23,?_,(r _ (by decide)).trans h.x25,
    (r _ (by decide)).trans h.x26,(r _ (by decide)).trans h.x27⟩
  rw [ur .x24 (by decide),← show s.getReg .x19 = BitVec.ofNat 64 i from h.x19]
  rfl

abbrev Leaf := List Node × Active

def Roots (i : Nat) (s : MachineState) (xs : List Node) : Prop :=
  xs.length = 3 ∧ ∀ j < 3, NodeAt s (W (dst i+24*j)) (xs.getD j 0)

def index (i c j : Nat) := (i*22+c)*43+j

structure ResultAt (co : List Nat) (base : Word) (i : Nat) (s t : MachineState) (y : Leaf) : Prop where
  state : State co base (i+1) t
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (frame 3 (dst i)) s t
  roots : Roots i t y.1
  keep : ∀ a < i*946, ∀ z, Point 3 (i*946) a s z → Point 3 ((i+1)*946) a t z
  save : ∀ c < 22, ∀ j < 43, Point 3 ((i+1)*946) (index i c j) t (Sparse.read y.2 c j)

def unitCost (i : Nat) :=
  (ExecCost.mk 4 4 0 0).add (((Compact.price 3 (first 3 i) (row91 3).size).add ⟨1,1,0,0⟩).add ⟨4,4,0,0⟩)

theorem turn (sites : Sites image) (hc : CodeAt image base code) (hi : i < 412) (h : State co base i s) :
    SimRun image s (Sparse.leafM i co) (unitCost i).steps fun t y k =>
      ResultAt co base i s t y ∧ k = unitCost i := by
  obtain ⟨u,su,pu,ra,ru,mu,g,cur⟩ := enter hc hi h
  have sp : Space (src i) (dst i) := by unfold src dst; constructor <;> omega
  have run := leaf_return (l := 3) (lf := i) (base := 0x2a14) sp hi sites.bank rfl sites.body sites.back pu ((ru .x8 (by decide)).trans h.x8) g cur
  have link : CodeAt image (base+172) advance := by
    have link := (split_code (split_code (split_code (split_code hc).2).2).2).1
    change CodeAt image (base+156+12+4) _ at link
    rw [BitVec.add_assoc,BitVec.add_assoc] at link
    exact link
  have step : SimRun image u (Sparse.leafM i co) (((Compact.price 3 (first 3 i) (row91 3).size).steps+1)+4)
      (fun t y k => ResultAt co base i s t y ∧
        k = ((Compact.price 3 (first 3 i) (row91 3).size).add ⟨1,1,0,0⟩).add ⟨4,4,0,0⟩) := by
    refine run.then_steps_var ?_
    rintro v y k ⟨pv,len,roots,b,m,r,rfl⟩ _
    have rv : RegsPreserved regs s v := ru.trans m.regs (by decide) (by decide)
    obtain ⟨t,vt,pt,it,dt,st,rt,mt⟩ := next_run link (pv.trans ra)
      ((rv _ (by decide)).trans h.x19) ((rv _ (by decide)).trans h.x20) hi
    have mem : MemEqOutside (frame 3 (dst i)) s t :=
      fun a ha => (mt a).trans ((m.mem a ha).trans (mu a))
    have reg : RegsPreserved ([.x9,.x19,.x21] ++ regs) s t := rv.trans rt (by decide) (by decide)
    have eq : afterLeaf 3 i = (i+1)*946 := by change i*946+946 = _; omega
    refine ⟨4,4,t,le_rfl,vt,⟨?_,reg _ (by decide),mem,⟨len,?_⟩,?_,?_⟩,rfl⟩
    · refine ⟨pt,(reg _ (by decide)).trans h.x8,(reg _ (by decide)).trans h.x18,it,
        (reg _ (by decide)).trans h.x20,(reg _ (by decide)).trans h.x5,?_,
        (reg _ (by decide)).trans h.x11,(reg _ (by decide)).trans h.x12,?_,
        (reg _ (by decide)).trans h.x22,(reg _ (by decide)).trans h.x23,
        (reg _ (by decide)).trans h.x25,(reg _ (by decide)).trans h.x26,
        (reg _ (by decide)).trans h.x27,?_,?_,buf_same b mt⟩
      · rw [dt,rv .x9 (by decide),h.x9]
        change W _ + W 72 = _
        rw [W,W,W,bv_ofNat_add,show dst i+72 = dst (i+1) by unfold dst; omega]
      · rw [st,rv .x21 (by decide),h.x21]
        change W _ + W 528 = _
        rw [W,W,W,bv_ofNat_add,show src i+528 = src (i+1) by unfold src; omega]
      · rw [← eq]
        exact cursor_same rt (by decide) (by decide) (by decide) m.cursor
      · apply h.input.keep
        intro a ha hb
        apply mem
        simp [frame,slab,isTop,genRange,dst,chRng]; omega
    · intro j hj
      exact node_keep (by unfold dst; omega) (roots j hj) (fun a _ _ => mt a)
    · intro a ha z p
      rw [← eq]
      exact point_same rt (by decide) mt (m.keep a ha z (point_same ru (by decide) mu p))
    · intro c hc j hj
      exact point_same rt (by decide) mt (r.top hc hj)
  refine (SimRun.steps_then su step).conseq le_rfl ?_
  rintro t y k ⟨k',⟨out,rfl⟩,_,rfl⟩ _
  exact ⟨out,rfl⟩

def Complete (i : Nat) (t : MachineState) (y : Leaf) : Prop :=
  Roots i t y.1 ∧ ∀ c < 22, ∀ j < 43, Cached t (index i c j) (Sparse.read y.2 c j)

structure Finished (base : Word) (i n : Nat) (s t : MachineState) (ys : List Leaf) : Prop where
  pc : t.pc = base + 192
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (rows i) s t
  keep : ∀ a < i*946, ∀ z, Point 3 (i*946) a s z → Cached t a z
  pad : ∀ b ≥ 56, (t.getMem (W (cacheEnd-8))).getLsbD b = false
  len : ys.length = n
  get : ∀ j < n, Complete (i+j) t (ys.getD j ([],[]))

theorem finish (sites : Sites image) (hc : CodeAt image base code) (h : State co base 412 s) :
    ∃ t, Steps image s 3 3 t ∧ Finished base 412 0 s t [] := by
  have link : CodeAt image (base+188) [0x000900e7#32] := by
    have link := (split_code (split_code (split_code (split_code hc).2).2).2).2
    change CodeAt image (base+156+12+4+16) _ at link
    simp only [BitVec.add_assoc] at link
    exact link
  obtain ⟨u,su,pu,ra,ru,mu⟩ := call_run link h.pc rfl h.x18 rfl
  have cur : Cursor 3 points u := cursor_same ru (by decide) (by decide) (by decide) h.cur
  obtain ⟨v,uv,pv,rv,mv,keep,pad⟩ := flush_run sites.flush pu cur
  have step := Steps.of_ret sites.done 0 rfl v (by simpa using (show v.pc = 0x300c from pv))
  refine ⟨_,(su.trans uv).trans step,?_,(rv .x2 (by decide)).trans (ru .x2 (by decide)),?_,?_,pad,rfl,by simp⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [rv .x1 (by decide),ra,BitVec.add_assoc]; rfl
  · intro a ha
    refine (mv a ?_).trans (mu a)
    have := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    change a.toNat < 0x100000 ∨ 0x6fe5d0 ≤ a.toNat at this
    simp only [List.forall_mem_singleton]
    change a.toNat < 0x6fe5d0-8 ∨ 0x6fe5d0 ≤ a.toNat
    omega
  · intro a ha z p
    have cp := keep a ha z (point_same ru (by decide) mu p)
    exact ⟨cp.1,cp.2⟩

theorem Finished.cons {u : MachineState} {n : Nat} {ys : List Leaf} {y : Leaf}
    (tail : Finished base (i+1) n t u ys) (hi : i < 412) (head : ResultAt co base i s t y) :
    Finished base i (n+1) s u (y::ys) := by
  refine ⟨tail.pc,tail.sp.trans head.sp,?_,?_,tail.pad,by simp [tail.len],?_⟩
  · intro a ha
    have d := ha _ (List.mem_cons_self ..)
    have rest := fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have dt : a.toNat < dst (i+1) ∨ dst 412 ≤ a.toNat := by
      simp only [dst] at d ⊢
      omega
    refine (tail.mem a ?_).trans (head.mem a ?_)
    · exact List.forall_mem_cons.mpr ⟨dt,rest⟩
    · refine List.forall_mem_cons.mpr ⟨rest _ (List.mem_cons_self ..),List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
      · simp only [dst] at d ⊢
        omega
      · exact fun b hb => rest b (List.mem_cons_of_mem _ hb)
  · intro a ha z p
    exact tail.keep a (by omega) z (head.keep a ha z p)
  · rintro (_|j) hj
    · rw [Nat.add_zero,List.getD_cons_zero]
      refine ⟨⟨head.roots.1,?_⟩,?_⟩
      · intro k hk
        apply node_keep (by unfold dst; omega) (head.roots.2 k hk)
        intro a ha hb
        apply tail.mem
        unfold dst at ha hb
        simp [rows,dst,slab,isTop,chRng]; omega
      · intro c hc j hj
        exact tail.keep _ (by unfold index; omega) _ (head.save c hc j hj)
    · rw [List.getD_cons_succ,show i+(j+1) = i+1+j by omega]
      exact tail.get j (by omega)

/-- The suffix includes the final call, store and return. The number of
bitmap writes depends on the global cursor, including partial words. -/
def costToEnd (i n : Nat) : ExecCost :=
  let d := putCost 3 points - putCost 3 (i*946)
  ⟨18609*n+d+3,140577*n+d+3,924*n,924*n⟩

theorem cost_step {n : Nat} (h : i+(n+1) = 412) :
    costToEnd i (n+1) = (unitCost i).add (costToEnd (i+1) n) := by
  have a := put_mono 3 (show i*946 ≤ (i+1)*946 by omega)
  have b := put_mono 3 (show (i+1)*946 ≤ points by change _ ≤ 389752; omega)
  rw [unitCost,Compact.price,Compact.bodyPrice,count,leaf_charge,show (row91 3).size = 22 from rfl]
  rw [show first 3 i = i*946 from rfl,show (3 : Fin 4).val = 3 from rfl,show SFit.activeCount 3 = 946 from rfl,
    show i*946+946 = (i+1)*946 by omega]
  simp only [costToEnd,show 3%2 = 1 from rfl,
    show (1 : Nat) ≠ 0 by decide,show (3 : Nat) ≠ 1 by decide,if_false,ExecCost.add,ExecCost.mk.injEq]
  omega

theorem loop (sites : Sites image) (hc : CodeAt image base code) (n : Nat)
    (hi : i+n = 412) (h : State co base i s) :
    SimRun image s (seqM (fun j => Sparse.leafM j co) n i) (costToEnd i n).steps fun t ys k =>
      Finished base i n s t ys ∧ k = costToEnd i n := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    obtain ⟨t,run,out⟩ := finish sites hc h
    rw [seqM,show costToEnd 412 0 = ⟨3,3,0,0⟩ by decide]
    exact (SimRun.of_steps_val [] run).conseq le_rfl (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact ⟨out,rfl⟩)
  | succ n ih =>
    rw [seqM,cost_step hi]
    have lt : i < 412 := by omega
    refine ((turn sites hc lt h).bind
      (fun t y _ ht _ => simMapBind (ih (i := i+1) (by omega) ht.1.state)
        (fun ys => y :: ys))).conseq le_rfl ?_
    rintro u _ k ⟨t,y,k1,k2,⟨head,rfl⟩,_,⟨ys,⟨tail,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨tail.cons lt head,rfl⟩

/-- The cache contains the entire stride-one trace of each chain.
The bound at the last leaf includes the final partial bitmap word. -/
def CacheAt (t : MachineState) (cache : Sparse.Cache) : Prop :=
  cache.length = 412 ∧ ∀ i < 412, ∀ c < 22, ∀ j < 43,
    Cached t (index i c j) (Sparse.read (cache.getD i []) c j)

def EndsAt (t : MachineState) (ends : List (List Node)) : Prop :=
  ends.length = 412 ∧ ∀ i < 412, Roots i t (ends.getD i [])

theorem Finished.results {ys : List Leaf} (h : Finished base 0 412 s t ys) :
    EndsAt t (ys.map Prod.fst) ∧ CacheAt t (ys.map Prod.snd) := by
  have item (i : Nat) (hi : i < 412) : Complete i t (ys[i]'(by rw [h.len]; exact hi)) := by
    simpa only [Nat.zero_add,List.getD_eq_getElem _ _ (show i < ys.length by rw [h.len]; exact hi)] using h.get i hi
  constructor
  · refine ⟨by rw [List.length_map,h.len],fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map,h.len]; exact hi),List.getElem_map]
    exact (item i hi).1
  · refine ⟨by rw [List.length_map,h.len],fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map,h.len]; exact hi),List.getElem_map]
    exact (item i hi).2

/-- All 412 top folds, starting at the scattered matrix, through the
return from the final bitmap store. Includes the 39 setup instructions. -/
theorem run (sites : Sites image) (hc : CodeAt image base code) (pc : s.pc = base)
    (start : Starts co s) (ro : DataAt (paddedFoldTable (row91 3)) (tabBase 3) s) :
    SimRun image s (seqM (fun j => Sparse.leafM j co) (htN 3) 0) 10803233 fun t ys k =>
      t.pc = base+192 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside (rows 0) s t ∧
      EndsAt t (ys.map Prod.fst) ∧ CacheAt t (ys.map Prod.snd) ∧
      (∀ b ≥ 56, (t.getMem (W (cacheEnd-8))).getLsbD b = false) ∧
      k = ⟨10803233,61054049,380688,380688⟩ := by
  obtain ⟨a,sa,ha,sp,m⟩ := init_run (split_code hc).1 pc start ro
  refine (SimRun.steps_then sa (loop sites hc 412 rfl ha)).conseq (by decide) ?_
  rintro t ys k ⟨c,⟨h,rfl⟩,_,rfl⟩ _
  exact ⟨h.pc,h.sp.trans sp,(m.mono (fun _ ha _ hr => ha _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))).trans h.mem,
    h.results.1,h.results.2,h.pad,by decide⟩

theorem tree_post {u : MachineState} {cycles : Nat} (sp : t.getReg .x2 = s.getReg .x2)
    (pre : MemEqOutside (SFit.treeFrame 3 false) s t) (cap : cycles + 61054049 ≤ SFit.fresh 3)
    (back : u.getReg .x2 = t.getReg .x2) (m : MemEqOutside (rows 0) t u) :
    SFit.treePost 3 false s u (cycles+61054049) := by
  refine ⟨back.trans sp,cap,pre.trans (m.mono ?_)⟩
  intro a ha
  simp [rows,dst,slab,isTop,chRng,SFit.treeFrame] at ha ⊢
  omega


theorem CacheAt.keep {cache : Sparse.Cache} (h : CacheAt s cache)
    (fr : ∀ a : Word, 0x100000 ≤ a.toNat → a.toNat < cacheEnd → t.getMem a = s.getMem a) :
    CacheAt t cache := by
  refine ⟨h.1,?_⟩
  intro lf hl c hc j hj
  let k := index lf c j
  have bound : k < points := by change (lf*22+c)*43+j < 389752; omega
  obtain ⟨d,b,_,_⟩ := SFit.cache_room k bound
  have e : cacheEnd = 0x6fe5d0 := rfl
  have m : bitmap = 0x6f2780 := rfl
  have eq (a : Nat) (lo : 0x100000 ≤ a) (hi : a < cacheEnd) :
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    apply fr <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> assumption
  change Cached t k _
  rw [Cached,lowAt,W,eq (dataAddr k) (by unfold dataAddr; omega) (by unfold dataAddr; omega),
    eq (dataAddr k+8) (by unfold dataAddr; omega) (by unfold dataAddr; omega),
    eq (bitAddr k) (by unfold bitAddr; omega) (by unfold bitAddr; omega)]
  exact h.2 lf hl c hc j hj

/-- The selected word uses the same slot as Sparse.openM, including
the two boundary digits 0 (endpoint) and 42 (start). -/
theorem CacheAt.opening {cache : Sparse.Cache} (h : CacheAt s cache) (hi : i < 412)
    (ds : List Nat) {c : Nat} (hc : c < 22) :
    let j := 42 - ds.getD c 0
    let x := Sparse.read (cache.getD i []) c (htWidth 3 c - 1 - ds.getD c 0)
    let k := index i c j
    lowAt s (dataAddr k) x ∧ ((s.getMem (W (bitAddr k)) >>> (k%64)) &&& 1#64) = W (nodeHiBit x) := by
  have w : htWidth 3 c = 43 := by simp [htWidth,htCut,htW]
  rw [w]
  let j := 42 - ds.getD c 0
  have p := h.2 i hi c hc j (by unfold j; omega)
  refine ⟨p.1,?_⟩
  change (s.getMem (W (bitAddr (index i c j))) >>> (index i c j % 64) &&& 1#64) =
    W (nodeHiBit (Sparse.read (cache.getD i []) c j))
  rw [nodeHiBit,← p.2]
  generalize s.getMem _ = a
  generalize index i c j % 64 = b
  apply BitVec.eq_of_getLsbD_eq
  rintro (_|n) hn
  · cases e : a.getLsbD b <;> simp [W,e]
  · split <;> simp [W,hn]

end TopLoop
end Trace

end Fold91

end Survive

/-! ### Legacy keygen -/

private theorem foldAt_KG : FoldAt keygenImage KG_PC_run_fold KG_PC_run_chain := ⟨codeAt_KG_run_fold, ⟨_, _, codeAt_KG_fold_go, rfl, by decide⟩, codeAt_KG_run_chain⟩
theorem foldGo_KG : FoldGo keygenImage KG_PC_run_fold KG_PC_run_chain := foldGo_of foldAt_KG
theorem runFoldLow_KG : RunFoldLow keygenImage KG_PC_run_fold := runFoldLow_of foldAt_KG
theorem runFoldHigh_KG : RunFoldHigh keygenImage KG_PC_run_fold := runFoldHigh_of codeAt_KG_run_fold
theorem foldBuf_KG : FoldBuf keygenImage KG_PC_fold_buf := foldBuf_of codeAt_KG_fold_buf

/-! ### Legacy sign -/

private theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain := ⟨codeAt_SG_run_fold, ⟨_, _, codeAt_SG_fold_go, rfl, by decide⟩, codeAt_SG_run_chain⟩
theorem foldGo_SG : FoldGo signImage SG_PC_run_fold SG_PC_run_chain := foldGo_of foldAt_SG
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := runFoldLow_of foldAt_SG
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := runFoldHigh_of codeAt_SG_run_fold
theorem foldBuf_SG : FoldBuf signImage SG_PC_fold_buf := foldBuf_of codeAt_SG_fold_buf
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_of codeAt_SG_fold_ok

/-! ### Legacy verify -/

theorem foldAt_VF : FoldAt legacyVerifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, ⟨_, _, codeAt_VF_fold_go, rfl, by decide⟩, codeAt_VF_run_chain⟩
theorem foldGo_VF : FoldGo legacyVerifyImage VF_PC_run_fold VF_PC_run_chain := foldGo_of foldAt_VF
theorem runFoldLow_VF : RunFoldLow legacyVerifyImage VF_PC_run_fold := runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh legacyVerifyImage VF_PC_run_fold := runFoldHigh_of codeAt_VF_run_fold
theorem foldBuf_VF : FoldBuf legacyVerifyImage VF_PC_fold_buf := foldBuf_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOk legacyVerifyImage VF_PC_fold_ok := foldOk_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine
