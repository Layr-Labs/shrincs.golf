-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-17. Use the 144-word verifier fold from yukonautominer PR 1012 (a058aedc, submission 775fe7aa) at 0x2cdc.
-- Modified 2026-12-16. Count pairs in the verifier and share the three root calls.
-- Modified 2026-12-16 by ty-perbole. Relink the fold after mask loops and shared pair stores.
-- Modified 2026-12-16. Share verifier chain setup across both schedules and relink both loops.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Enter the two-stream fold layout through x8.
-- Modified 2026-12-16 by PiHiker. Link the shared trace routines and count the call and return at each chain.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
import ShrincsGolfCandidate.Match.Machine.FoldLoopS
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.S54F.Fold
set_option debug.skipKernelTC true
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
theorem placed {image : Image} {entry : Word} {before after : List (BitVec 32)} {l : Fin 4}
    (link : CodeAt image entry (before ++ (leafCode l ++ after))) :
    CodeAt image (next entry before) (leafCode l) :=
  (split_code (split_code link).2).1
theorem leaf_length (l : Fin 4) :
    (leafCode l).length = if l.val % 2 = 0 then 681 else 711 := by
  fin_cases l <;> decide +kernel
theorem leaf_charge (l : Fin 4) :
    total l (row91 l).size =
      if l.val = 0 then ⟨21993,167325,1101,1101⟩ else if l.val % 2 = 0 then ⟨22191,168975,1112,1112⟩
      else if l.val = 1 then ⟨18387,140091,922,922⟩ else ⟨18423,140391,924,924⟩ := by
  fin_cases l <;> decide +kernel
theorem section_mem (l : Fin 4) : (tabBase l, paddedFoldTable (row91 l)) ∈ dataSections := by
  have ht : 1-l.val%2 < dataSections.length := by fin_cases l <;> decide +kernel
  rw [paddedFoldTable_congr (r := row91 l) (s := S54F.package91 l)
    (by fin_cases l <;> decide) (by fin_cases l <;> decide)]
  have eq := foldTable_link l
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] at eq
  exact (show dataSections[1-l.val%2] = _ from eq) ▸ List.getElem_mem ht
theorem sign_section (l : Fin 4) :
    (tabBase l, paddedFoldTable (row91 l)) ∈ signDataSections :=
  List.mem_cons_of_mem _ (section_mem l)
theorem loaded {s : MachineState} (ro : RodataAt s) (l : Fin 4) :
    DataAt (paddedFoldTable (row91 l)) (tabBase l) s :=
  ro.section (section_mem l)
theorem loadedVf {s : MachineState} (ro : VfRodataAt s) (l : Fin 4) :
    DataAt (paddedFoldTable (row91 l)) (tabBase l) s :=
  ro.section (section_mem l) (by fin_cases l <;> decide)
namespace Trace
theorem placed {image : Image} {entry : Word} {before after : List (BitVec 32)} {l : Fin 4}
    (link : CodeAt image entry (before ++ (Compact.leafCode l ++ after))) :
    CodeAt image (next entry before) (Compact.leafCode l) :=
  (split_code (split_code link).2).1
theorem leaf_length (l : Fin 4) :
    (Compact.leafCode l).length = 74 := by
  fin_cases l <;> decide +kernel
theorem active_charge (l : Fin 4) (hl : l.val < 3) (lf : Nat) :
    Compact.price l (first l lf) (row91 l).size =
      if l.val = 0 then ⟨31694,177143,1101,1101⟩
      else if l.val = 1 then ⟨26658,148485,922,922⟩ else ⟨31959,178860,1112,1112⟩ := by
  have low : isTop l = false := decide_eq_false (by omega)
  simp only [Compact.price,Compact.bodyPrice,Compact.putCostW,first,putCost,low,Bool.false_eq_true,if_false,count,Fold91.leaf_charge]
  fin_cases l <;> first | decide | contradiction
def topCharge (n : Nat) : ExecCost :=
  let d := Compact.putCostW 3 (946*n)
  ⟨21980*n+d,144071*n+d,924*n,924*n⟩
theorem top_charge (lf : Nat) :
    (topCharge lf).add (Compact.price 3 (first 3 lf) (row91 3).size) = topCharge (lf+1) := by
  have mono := Compact.putW_mono 3 (show lf*946 ≤ lf*946+946 by omega)
  rw [Compact.price,Compact.bodyPrice,Fold91.leaf_charge,count,show (row91 3).size = 22 from rfl]
  rw [show first 3 lf = lf*946 from rfl,show (3 : Fin 4).val = 3 from rfl,show SFit.activeCount 3 = 946 from rfl]
  simp only [topCharge,show (3 : Nat) ≠ 0 by decide,show Compact.extraS 3 22 = 3556 from rfl,show Compact.extraC 3 22 = 3679 from rfl,show 3%2 = 1 from rfl,
    show (1 : Nat) ≠ 0 by decide,show (3 : Nat) ≠ 1 by decide,if_false,
    ExecCost.add,ExecCost.mk.injEq,show 946*(lf+1) = lf*946+946 by omega,show 946*lf = lf*946 by omega]
  omega
theorem top_complete :
    (topCharge 412).add ⟨1,1,0,0⟩ = ⟨12581796,62883288,380688,380688⟩ := by decide
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (seqM)
open SFit (bitmap cacheEnd points)
set_option maxRecDepth 8000
variable {image : Image} {base : Word} {s t : MachineState} {co : List Nat}
theorem leaf_return {l : Fin 4} {tree lf src dst : Nat} (sp : Space src dst) (hlo : lf < htN l)
    (bank : Compact.Sites image) (origin : base = Compact.saved l)
    (link : CodeAt image (Compact.core l) (Compact.leafCode l))
    (back : CodeAt image (next (Compact.core l) (Compact.leafCode l)) [0x00008067#32]) (pc : s.pc = base)
    (mode : s.getReg .x8 = base)
    (g : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s)
    (cur : Cursor l (first l lf) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co true) ((Compact.price l (first l lf) (row91 l).size).steps+1)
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

namespace SharedInit

def head : List (BitVec 32) :=
  [0x00003b37#32,0x600b0b13#32,0x04000593#32,0x01b59c93#32,0x00001d37#32,0x040d0613#32,
   0x08700d93#32,0x00000293#32,0x012d3423#32,0x020d3023#32,0x020d3423#32,0x020d3823#32,
   0x020d3c23#32,0x2d0b0313#32]
def body : List (BitVec 32) := [0xfb830313#32,0x01233823#32,0xff631ce3#32]
def tail : List (BitVec 32) := [0x1e0b3423#32,0x1e0b3823#32]
def code := head ++ (body ++ tail)
def whole := code ++ [0x00008067#32]
def initPC : Word := 0x4de8#64

theorem code_length : code.length = 19 := rfl

shrincs_block headStep := symRun {} head 0x1000#64 14
shrincs_block bodyStep := symRun {} body 0x1000#64 3
shrincs_block tailStep := symRun {} tail 0x1000#64 2

structure Out (s t : MachineState) : Prop where
  regs : RegsPreserved [.x5,.x6,.x11,.x12,.x22,.x25,.x26,.x27] s t
  x5 : t.getReg .x5 = 0
  x11 : t.getReg .x11 = 64
  x12 : t.getReg .x12 = ADDR_HOUT
  x22 : t.getReg .x22 = 0x3600
  x25 : t.getReg .x25 = 1#64 <<< 33
  x26 : t.getReg .x26 = 0x1000
  x27 : t.getReg .x27 = 135
  frame : MemEqOutside chRng s t
  treeWord : t.getMem 0x1008#64 = s.getReg .x18
  zeros : ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1020+8*i)) = 0#64
  trees : ∀ i < 10, t.getMem (BitVec.ofNat 64 (pairA i+16)) = s.getReg .x18
  pad : lowAt t (pairA 6+56) 0

private theorem pairW_ne {i j : Nat} (hi : i ≤ 9) (hj : j ≤ 9) (h : i ≠ j) :
    BitVec.ofNat 64 (pairA i + 16) ≠ BitVec.ofNat 64 (pairA j + 16) :=
  Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)

private theorem bv_down (F n m k : Nat) (h : n + m = 2 ^ 64 + k) :
    (BitVec.ofNat 64 (F + n) + BitVec.ofNat 64 m : Word) = BitVec.ofNat 64 (F + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, Nat.add_assoc, h, Nat.add_left_comm, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

private theorem body_step {im : Image} {pc : Word} {s : MachineState} {k : Nat}
    (hc : CodeAt im pc body) (hk : k ≤ 9) (hp : s.pc = pc)
    (h22 : s.getReg .x22 = 0x3600#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 (pairA (k+1))) :
    ∃ t, Steps im s 3 3 t ∧ t.getReg .x6 = BitVec.ofNat 64 (pairA k) ∧
      t.pc = (if k = 0 then pc+12 else pc) ∧ RegsPreserved [.x6] s t ∧
      t.getMem (BitVec.ofNat 64 (pairA k + 16)) = s.getReg .x18 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (pairA k + 16) → t.getMem a = s.getMem a) := by
  have a6 : s.getReg .x6 + 18446744073709551544#64 = BitVec.ofNat 64 (pairA k) := by
    rw [h6, show pairA (k+1) = pairA k + 72 by unfold pairA; omega]
    exact bv_down (pairA k) 72 18446744073709551544 0 (by decide)
  have aS : s.getReg .x6 + 18446744073709551560#64 = BitVec.ofNat 64 (pairA k + 16) := by
    rw [h6, show pairA (k+1) = (pairA k + 16) + 56 by unfold pairA; omega]
    exact bv_down (pairA k + 16) 56 18446744073709551560 0 (by decide)
  have step := symRun_reloc bodyStep rfl hc s hp (by
    simp only [Result.obligs, bodyStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, aS]
    exact Fold91.ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
  refine ⟨_, step, ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
  · change s.getReg .x6 + 18446744073709551544#64 = _
    exact a6
  · simp only [SymState.toState_pc, bodyStep.res, E.eval, BinOp.eval, CmpOp.eval, a6, h22]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_neg (by decide)]
      exact bv_reloc_eq pc _ 12 rfl
    · have ne : BitVec.ofNat 64 (pairA k) ≠ 0x3600#64 :=
        Fold91.ofNat_ne (b := 0x3600) (by unfold pairA; omega) (by decide) (by unfold pairA; omega)
      rw [if_neg hk0, if_pos (by simp [bne_iff_ne, ne])]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · simp only [SymState.toState_getMem, bodyStep.res, memEval, Addr.eval, E.eval, aS, if_true]
  · intro a ha
    simp only [SymState.toState_getMem, bodyStep.res, memEval, Addr.eval, E.eval, aS, if_neg ha]

private theorem body_loop {im : Image} {pc : Word} (hc : CodeAt im pc body) :
    ∀ k, k ≤ 9 → ∀ {s : MachineState}, s.pc = pc → s.getReg .x22 = 0x3600#64 →
    s.getReg .x6 = BitVec.ofNat 64 (pairA (k+1)) →
    ∃ t, Steps im s (3*(k+1)) (3*(k+1)) t ∧ t.pc = pc+12 ∧ t.getReg .x6 = 0x3600#64 ∧
      RegsPreserved [.x6] s t ∧
      (∀ i ≤ k, t.getMem (BitVec.ofNat 64 (pairA i + 16)) = s.getReg .x18) ∧
      (∀ a, (∀ i ≤ k, a ≠ BitVec.ofNat 64 (pairA i + 16)) → t.getMem a = s.getMem a)
  | 0, _, s, hp, h22, h6 => by
    obtain ⟨t, st, t6, tp, tr, tm, tf⟩ := body_step hc (k := 0) (by decide) hp h22 h6
    refine ⟨t, st, by rw [tp, if_pos rfl], t6, tr, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact tm
    · intro a ha
      exact tf a (ha 0 le_rfl)
  | k+1, hk, s, hp, h22, h6 => by
    obtain ⟨t, st, t6, tp, tr, tm, tf⟩ := body_step hc (k := k+1) (by omega) hp h22 h6
    rw [if_neg (by omega)] at tp
    obtain ⟨u, su, up, u6, ur, um, uo⟩ := body_loop hc k (by omega) tp ((tr _ (by decide)).trans h22) t6
    have t18 : t.getReg .x18 = s.getReg .x18 := tr _ (by decide)
    refine ⟨u, Steps.of_eq (st.trans su) (by omega) (by omega), up, u6,
      tr.trans ur (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro i hi
      by_cases e : i = k+1
      · subst e
        rw [uo _ (fun j hj => pairW_ne (by omega) (by omega) (by omega))]
        exact tm
      · exact (um i (by omega)).trans t18
    · intro a ha
      rw [uo a (fun j hj => ha j (by omega)), tf a (ha (k+1) le_rfl)]

private theorem head_frame (s : MachineState) (pc : Word) :
    MemEqOutside chRng s (headStep.res.st.toState s pc) := by
  apply SymState.memEqOutside
  have avoid (a b : Word) (ha : ∀ r ∈ chRng, a.toNat < r.1 ∨ r.2 ≤ a.toNat)
      (hb : (0x1000 ≤ b.toNat ∧ b.toNat < 0x1060) ∨ (0x3600 ≤ b.toNat ∧ b.toNat < 0x38d0)) :
      a ≠ b := by
    rintro rfl
    simp [chRng] at ha
    omega
  intro kv hk a ha
  apply avoid a _ ha
  simp only [headStep.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  repeat' rcases hk with rfl | hk
  all_goals simp only [Addr.eval]; decide

private theorem tail_mem {v : MachineState} {q : Word} (h22 : v.getReg .x22 = 0x3600#64) (a : Word)
    (h1 : a ≠ BitVec.ofNat 64 (pairA 6 + 56)) (h2 : a ≠ BitVec.ofNat 64 (pairA 6 + 56 + 8)) :
    (tailStep.res.st.toState v q).getMem a = v.getMem a := by
  have e1 : v.getReg .x22 + 488#64 = BitVec.ofNat 64 (pairA 6 + 56) := by rw [h22]; rfl
  have e2 : v.getReg .x22 + 496#64 = BitVec.ofNat 64 (pairA 6 + 56 + 8) := by rw [h22]; rfl
  simp only [SymState.toState_getMem, tailStep.res, memEval, Addr.eval, E.eval, e1, e2,
    if_neg h1, if_neg h2]

private theorem tail_pad {v : MachineState} {q : Word} (h22 : v.getReg .x22 = 0x3600#64) :
    lowAt (tailStep.res.st.toState v q) (pairA 6 + 56) 0 := by
  have e1 : v.getReg .x22 + 488#64 = BitVec.ofNat 64 (pairA 6 + 56) := by rw [h22]; rfl
  have e2 : v.getReg .x22 + 496#64 = BitVec.ofNat 64 (pairA 6 + 56 + 8) := by rw [h22]; rfl
  have ne : BitVec.ofNat 64 (pairA 6 + 56) ≠ BitVec.ofNat 64 (pairA 6 + 56 + 8) := by decide
  constructor <;>
  simp only [SymState.toState_getMem, tailStep.res, memEval, Addr.eval, E.eval, e1, e2, ne,
    Ne.symm ne, if_true, if_false] <;> rfl

set_option maxHeartbeats 1600000 in
theorem run {im : Image} {pc : Word} {s : MachineState} (hc : CodeAt im pc code) (hp : s.pc = pc) :
    ∃ t, Steps im s 46 46 t ∧ t.pc = pc+76 ∧ Out s t := by
  obtain ⟨hh,r⟩ := split_code hc
  have hb : CodeAt im (pc+56) body := (split_code r).1
  have ht : CodeAt im (pc+68) tail := by
    have b := (split_code r).2
    change CodeAt im (pc+56+12) _ at b
    rw [BitVec.add_assoc] at b
    exact b
  have s1 := symRun_reloc headStep rfl hh s hp (by simp only [Result.obligs,headStep.res,Oblig.all])
  let u := headStep.res.st.toState s (headStep.res.pc.eval s + (pc-0x1000#64))
  have pu : u.pc = pc+56 := bv_reloc_eq pc _ 56 rfl
  have r1 : RegsPreserved [.x5,.x6,.x11,.x12,.x22,.x25,.x26,.x27] s u := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside chRng s u := head_frame s _
  obtain ⟨v,s2,vp,v6,r2,vm,vo⟩ := body_loop hb 9 le_rfl (s := u) pu rfl rfl
  have v22 : v.getReg .x22 = 0x3600#64 := (r2 _ (by decide)).trans rfl
  have vp' : v.pc = pc+68 := by rw [vp, BitVec.add_assoc]; rfl
  have s3 := symRun_reloc tailStep rfl ht v vp' (by
    simp only [Result.obligs, tailStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v22]
    decide)
  let q := tailStep.res.pc.eval v + (pc+68-0x1000#64)
  let w := tailStep.res.st.toState v q
  have pw : w.pc = pc+76 := bv_reloc_off pc 68 4104 76 rfl
  have r3 : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have k (r : Reg) (h : r ≠ .x6) : w.getReg r = u.getReg r :=
    (r3 r (by simp)).trans (r2 r (by simpa using h))
  have keepU (a : Word) (h1 : a ≠ BitVec.ofNat 64 (pairA 6 + 56)) (h2 : a ≠ BitVec.ofNat 64 (pairA 6 + 56 + 8))
      (h3 : ∀ i ≤ 9, a ≠ BitVec.ofNat 64 (pairA i + 16)) : w.getMem a = u.getMem a :=
    (tail_mem v22 a h1 h2).trans (vo a h3)
  have x18 : u.getReg .x18 = s.getReg .x18 := r1 _ (by decide)
  refine ⟨w, Steps.of_eq ((s1.trans s2).trans s3) (by rfl) (by rfl), pw, ?_⟩
  refine ⟨(r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    (k _ (by decide)).trans rfl,(k _ (by decide)).trans rfl,(k _ (by decide)).trans rfl,
    (k _ (by decide)).trans rfl,(k _ (by decide)).trans rfl,(k _ (by decide)).trans rfl,
    (k _ (by decide)).trans rfl,?_,?_,?_,?_,tail_pad v22⟩
  · intro a ha
    have out1 := ha (0x3600,0x38d0) (by simp)
    have ne (x : Nat) (hx : 0x3600 ≤ x ∧ x < 0x38d0) : a ≠ BitVec.ofNat 64 x := by
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at out1; omega
    rw [tail_mem v22 a (ne _ (by unfold pairA; omega)) (ne _ (by unfold pairA; omega)),
      vo a (fun i hi => ne _ (by unfold pairA; omega))]
    exact m1 a ha
  · rw [keepU _ (by decide) (by decide) (fun i hi => Fold91.ofNat_ne (by decide) (by unfold pairA; omega) (by unfold pairA; omega))]
    rfl
  · intro i hi
    rw [keepU _ (Fold91.ofNat_ne (by omega) (by decide) (by unfold pairA; omega)) (Fold91.ofNat_ne (by omega) (by decide) (by unfold pairA; omega))
      (fun j hj => Fold91.ofNat_ne (by omega) (by unfold pairA; omega) (by unfold pairA; omega))]
    interval_cases i <;> rfl
  · intro i hi
    rw [tail_mem v22 _ (Fold91.ofNat_ne (by unfold pairA; omega) (by decide) (by unfold pairA; omega))
      (Fold91.ofNat_ne (by unfold pairA; omega) (by decide) (by unfold pairA; omega)), vm i (by omega), x18]

/-- Yukon R3B: the init's buffers, for any later state whose memory agrees with the init's result. -/
theorem Out.buffers {l : Fin 4} {tree : Nat} {s t u : MachineState} (o : Out s t)
    (tr : s.getReg .x18 = BitVec.ofNat 64 tree)
    (ro : DataAt (paddedFoldTable (row91 l)) (tabBase l) s) (shape : (row91 l).m + 3 ≤ 10)
    (pad6 : ∀ i, (row91 l).pad i → i = 6) (mem : ∀ a, u.getMem a = t.getMem a) :
    Buffers l tree 0 (fun _ _ => 0) u := by
  refine Buffers.init (table_keep_high ro (fun q hq => (mem q).trans (o.frame q (by simp [chRng]; omega))))
    ((mem _).trans (o.treeWord.trans tr)) (fun i hi => (mem _).trans (o.zeros i hi))
    (fun i hi => (mem _).trans ((o.trees i (by omega)).trans tr)) ?_
  intro i _ p
  rw [pad6 i p]
  exact ⟨(mem _).trans o.pad.1,(mem _).trans o.pad.2⟩

end SharedInit

namespace TopLoop

/-- Yukon R3B (ours): the set-up calls the shared init (`SharedInit`, x18 = 0 there), then loads x18 = 0x3008. -/
def setupA : List (BitVec 32) :=
  [0x00003437#32,0xa1440413#32,0x00000993#32,0x19c00a13#32,0x000d44b7#32,0x00050ab7#32,
   0x00ff4bb7#32,0xc90b8b93#32,0x00100fb7#32,0x006f2737#32,0x78070713#32,0x00000793#32,
   0x00000913#32]
def setupB : List (BitVec 32) := [0x00003937#32,0x00890913#32]
def callWord : BitVec 32 := 0x4f5010ef#32
def callOff : BitVec 21 := 7412#21
def setup : List (BitVec 32) := setupA ++ ([callWord] ++ setupB)
def header := [0x01099c13#32,0x00003337#32,0x01836c33#32]
def advance := [0x04848493#32,0x210a8a93#32,0x00198993#32,0xff4992e3#32]
def code := setup ++ (header ++ ([0x000400e7#32] ++ (advance ++ [0x000900e7#32])))

structure Sites (im : Image) : Prop where
  bank : Compact.Sites im
  body : CodeAt im 0x2a20 (Compact.leafCode 3)
  back : CodeAt im (next 0x2a20 (Compact.leafCode 3)) [0x00008067#32]
  flush : CodeAt im 0x3008 flushCode
  done : CodeAt im 0x300c [0x00008067#32]

def src (i : Nat) := 0x50000+528*i
def dst (i : Nat) := 0xd4000+72*i
def rows (i : Nat) := (dst i,dst 412) :: slab 3 :: chRng
def Starts (co : List Nat) (s : MachineState) : Prop :=
  ∀ i < 412, ∀ c < 22, NodeAt s (W (src i+24*c)) (startOf 3 co i c)
def resume (base : Word) (i : Nat) := if i = 412 then base+96 else base+64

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

shrincs_block initStep := symRun {} setupA 0x1000#64 13
shrincs_block fixStep := symRun {} setupB 0x1000#64 2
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

set_option maxHeartbeats 1600000 in
theorem init_run (hc : CodeAt image base setup) (init : CodeAt image SharedInit.initPC SharedInit.whole)
    (place : base = 0x30c0#64) (pc : s.pc = base)
    (start : Starts co s) (ro : DataAt (paddedFoldTable (row91 3)) (tabBase 3) s) :
    ∃ t, Steps image s 63 63 t ∧ State co base 0 t ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside chRng s t := by
  obtain ⟨ha,r⟩ := split_code hc
  have hj : CodeAt image (base+52) [callWord] := (split_code r).1
  have hb : CodeAt image (base+56) setupB := by
    have b := (split_code r).2
    change CodeAt image (base+52+4) _ at b
    rw [BitVec.add_assoc] at b
    exact b
  have s1 := symRun_reloc initStep rfl ha s pc (by simp only [Result.obligs,initStep.res,Oblig.all])
  let u := initStep.res.st.toState s (initStep.res.pc.eval s + (base-0x1000#64))
  have pu : u.pc = base+52 := bv_reloc_eq base _ 52 rfl
  have jump := Steps.of_jal_ra ((CodeAt.fetch_at hj 0 callWord rfl u
    (pu.trans (BitVec.add_zero _).symm)).trans
    (show decodeInstruction callWord = some (.base (.JAL .x1 callOff)) from rfl))
  have target : u.pc + signExtend21 callOff = SharedInit.initPC := by rw [pu,place]; rfl
  have link : u.pc + 4#64 = base+56 := by rw [pu,BitVec.add_assoc]; rfl
  rw [target,link] at jump
  let v := (u.setReg .x1 (base+56)).setPC SharedInit.initPC
  change Steps image u 1 1 v at jump
  have code : CodeAt image SharedInit.initPC SharedInit.code := (split_code init).1
  obtain ⟨w,vw,pw,o⟩ := SharedInit.run code (s := v) rfl
  have back : CodeAt image (SharedInit.initPC+76) [0x00008067#32] := (split_code init).2
  have ret := Steps.of_ret back 0 rfl w (by rw [pw]; rfl)
  have x1 : w.getReg .x1 &&& ~~~1#64 = base+56 := by
    rw [o.regs .x1 (by decide)]
    change (base+56) &&& ~~~1#64 = base+56
    rw [place]; rfl
  rw [x1] at ret
  let w' := w.setPC (base+56)
  have s3 := symRun_reloc fixStep rfl hb w' rfl trivial
  let t := fixStep.res.st.toState w' (fixStep.res.pc.eval w' + (base+56-0x1000#64))
  have pt : t.pc = base+64 := bv_reloc_off base 56 4104 64 rfl
  have kB (r : Reg) (h : r ≠ .x18) : t.getReg r = w.getReg r :=
    (SymState.regsPreserved (clob := [.x18]) rfl w' _ r (by simpa using h)).trans MachineState.getReg_setPC
  have kV (r : Reg) (h1 : r ≠ .x1) : v.getReg r = u.getReg r := by
    change ((u.setReg .x1 (base+56)).setPC _).getReg r = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne u .x1 r _ (fun e => h1 e.symm)]
  have kI (r : Reg) (h1 : r ≠ .x1) (h18 : r ≠ .x18) (hO : r ∉ [.x5,.x6,.x11,.x12,.x22,.x25,.x26,.x27]) :
      t.getReg r = u.getReg r :=
    (kB r h18).trans ((o.regs r hO).trans (kV r h1))
  have mT (a : Word) : t.getMem a = w.getMem a :=
    SymState.memEq_of_nil (st := fixStep.res.st) rfl w' (fixStep.res.pc.eval w' + (base+56-0x1000#64)) a
  have mU (a : Word) : v.getMem a = s.getMem a :=
    SymState.memEq_of_nil (st := initStep.res.st) rfl s (initStep.res.pc.eval s + (base-0x1000#64)) a
  have m : MemEqOutside chRng s t := fun a ha => (mT a).trans ((o.frame a ha).trans (mU a))
  have x18 : v.getReg .x18 = BitVec.ofNat 64 0 := (kV .x18 (by decide)).trans rfl
  refine ⟨t,Steps.of_eq ((((s1.trans jump).trans vw).trans ret).trans s3) (by rfl) (by rfl),?_,
    (kI .x2 (by decide) (by decide) (by decide)).trans rfl,m⟩
  refine ⟨by rw [resume,if_neg (by decide)]; exact pt,
    (kI .x8 (by decide) (by decide) (by decide)).trans rfl,rfl,
    (kI .x19 (by decide) (by decide) (by decide)).trans rfl,
    (kI .x20 (by decide) (by decide) (by decide)).trans rfl,
    (kB .x5 (by decide)).trans o.x5,
    (kI .x9 (by decide) (by decide) (by decide)).trans rfl,
    (kB .x11 (by decide)).trans o.x11,(kB .x12 (by decide)).trans o.x12,
    (kI .x21 (by decide) (by decide) (by decide)).trans rfl,
    (kB .x22 (by decide)).trans o.x22,
    (kI .x23 (by decide) (by decide) (by decide)).trans rfl,
    (kB .x25 (by decide)).trans o.x25,(kB .x26 (by decide)).trans o.x26,(kB .x27 (by decide)).trans o.x27,
    ?_,?_,?_⟩
  · rw [Cursor,if_pos (by decide),kI .x31 (by decide) (by decide) (by decide),
      kI .x14 (by decide) (by decide) (by decide),kI .x15 (by decide) (by decide) (by decide)]
    exact ⟨rfl,rfl,fun b _ => by change (0#64).getLsbD b = false; simp⟩
  · exact start.keep fun a ha hb => m a (by simp [chRng]; omega)
  · exact o.buffers x18 (table_keep_high ro (fun q _ => mU q)) (by decide)
      (fun j pad => by change j < 7 ∧ 13 ≤ 2*j+1 at pad; omega) mT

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

private theorem next_run (hc : CodeAt image (base+80) advance) (pc : s.pc = base+80)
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
  · exact bv_reloc_off base 80 4112 96 rfl
  · exact bv_reloc_off base 80 4080 64 rfl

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
    ∃ u, Steps image s 4 4 u ∧ u.pc = 0x2a14 ∧ u.getReg .x1 &&& ~~~1#64 = base+80 ∧
      RegsPreserved [.x1,.x6,.x24] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      GenAt 3 0 i (src i) (dst i) (startOf 3 co i) 0 (fun _ _ => 0) u ∧ Cursor 3 (i*946) u := by
  obtain ⟨a,b⟩ := split_code (split_code hc).2
  have hd : CodeAt image (base+64) header := a
  have pc := h.pc
  rw [resume,if_neg hi.ne] at pc
  have step := symRun_reloc hdrStep rfl hd s pc trivial
  let p := hdrStep.res.pc.eval s + (base+64-0x1000#64)
  let v := hdrStep.res.st.toState s p
  have vp : v.pc = base+76 := bv_reloc_off base 64 4108 76 rfl
  have link : CodeAt image (base+76) [0x000400e7#32] := by
    have link := (split_code b).1
    change CodeAt image (base+64+12) _ at link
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
  have link : CodeAt image (base+80) advance := by
    have link := (split_code (split_code (split_code (split_code hc).2).2).2).1
    change CodeAt image (base+64+12+4) _ at link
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
  pc : t.pc = base + 100
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (rows i) s t
  keep : ∀ a < i*946, ∀ z, Point 3 (i*946) a s z → Cached t a z
  pad : ∀ b ≥ 56, (t.getMem (W (cacheEnd-8))).getLsbD b = false
  len : ys.length = n
  get : ∀ j < n, Complete (i+j) t (ys.getD j ([],[]))

theorem finish (sites : Sites image) (hc : CodeAt image base code) (h : State co base 412 s) :
    ∃ t, Steps image s 3 3 t ∧ Finished base 412 0 s t [] := by
  have link : CodeAt image (base+96) [0x000900e7#32] := by
    have link := (split_code (split_code (split_code (split_code hc).2).2).2).2
    change CodeAt image (base+64+12+4+16) _ at link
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

def costToEnd (i n : Nat) : ExecCost :=
  let d := Compact.putCostW 3 points - Compact.putCostW 3 (i*946)
  ⟨21989*n+d+3,144080*n+d+3,924*n,924*n⟩

theorem cost_step {n : Nat} (h : i+(n+1) = 412) :
    costToEnd i (n+1) = (unitCost i).add (costToEnd (i+1) n) := by
  have a := Compact.putW_mono 3 (show i*946 ≤ (i+1)*946 by omega)
  have b := Compact.putW_mono 3 (show (i+1)*946 ≤ points by change _ ≤ 389752; omega)
  rw [unitCost,Compact.price,Compact.bodyPrice,count,leaf_charge,show (row91 3).size = 22 from rfl,
    show Compact.extraS 3 22 = 3556 by decide,show Compact.extraC 3 22 = 3679 by decide]
  rw [show first 3 i = i*946 from rfl,show (3 : Fin 4).val = 3 from rfl,show SFit.activeCount 3 = 946 from rfl,
    show i*946+946 = (i+1)*946 by omega]
  simp only [costToEnd,show (3 : Nat) ≠ 0 by decide,show 3%2 = 1 from rfl,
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

theorem run (sites : Sites image) (init : CodeAt image SharedInit.initPC SharedInit.whole)
    (hc : CodeAt image base code) (place : base = 0x30c0#64) (pc : s.pc = base)
    (start : Starts co s) (ro : DataAt (paddedFoldTable (row91 3)) (tabBase 3) s) :
    SimRun image s (seqM (fun j => Sparse.leafM j co) (htN 3) 0) 12585569 fun t ys k =>
      t.pc = base+100 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside (rows 0) s t ∧
      EndsAt t (ys.map Prod.fst) ∧ CacheAt t (ys.map Prod.snd) ∧
      (∀ b ≥ 56, (t.getMem (W (cacheEnd-8))).getLsbD b = false) ∧
      k = ⟨12585569,62887061,380688,380688⟩ := by
  obtain ⟨a,sa,ha,sp,m⟩ := init_run (split_code hc).1 init place pc start ro
  refine (SimRun.steps_then sa (loop sites hc 412 rfl ha)).conseq (by decide) ?_
  rintro t ys k ⟨c,⟨h,rfl⟩,_,rfl⟩ _
  exact ⟨h.pc,h.sp.trans sp,(m.mono (fun _ ha _ hr => ha _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))).trans h.mem,
    h.results.1,h.results.2,h.pad,by decide⟩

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
private theorem foldAt_KG : FoldAt keygenImage KG_PC_run_fold KG_PC_run_chain := ⟨codeAt_KG_run_fold, ⟨_, _, codeAt_KG_fold_go, rfl, by decide⟩, codeAt_KG_run_chain⟩
theorem foldGo_KG : FoldGo keygenImage KG_PC_run_fold KG_PC_run_chain := foldGo_of foldAt_KG
theorem runFoldLow_KG : RunFoldLow keygenImage KG_PC_run_fold := runFoldLow_of foldAt_KG
theorem runFoldHigh_KG : RunFoldHigh keygenImage KG_PC_run_fold := runFoldHigh_of codeAt_KG_run_fold
theorem foldBuf_KG : FoldBuf keygenImage KG_PC_fold_buf := foldBuf_of codeAt_KG_fold_buf
private theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain := ⟨codeAt_SG_run_fold, ⟨_, _, codeAt_SG_fold_go, rfl, by decide⟩, codeAt_SG_run_chain⟩
theorem foldGo_SG : FoldGo signImage SG_PC_run_fold SG_PC_run_chain := foldGo_of foldAt_SG
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := runFoldLow_of foldAt_SG
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := runFoldHigh_of codeAt_SG_run_fold
theorem foldBuf_SG : FoldBuf signImage SG_PC_fold_buf := foldBuf_of codeAt_SG_fold_buf
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_of codeAt_SG_fold_ok
theorem foldAt_VF : FoldAt legacyVerifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, ⟨_, _, codeAt_VF_fold_go, rfl, by decide⟩, codeAt_VF_run_chain⟩
theorem foldGo_VF : FoldGo legacyVerifyImage VF_PC_run_fold VF_PC_run_chain := foldGo_of foldAt_VF
theorem runFoldLow_VF : RunFoldLow legacyVerifyImage VF_PC_run_fold := runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh legacyVerifyImage VF_PC_run_fold := runFoldHigh_of codeAt_VF_run_fold
theorem foldBuf_VF : FoldBuf legacyVerifyImage VF_PC_fold_buf := foldBuf_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOk legacyVerifyImage VF_PC_fold_ok := foldOk_of codeAt_VF_fold_ok
end ShrincsGolfCandidate.S2769.Machine
