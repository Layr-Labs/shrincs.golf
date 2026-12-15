import ShrincsGolfCandidate.Match.Machine.HtSignTools
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.HtSignSearch


namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- The nonzero output argument selects all states of the active leaf.
The three unsealed ends still go to the common staging area. -/
def ActiveLeafSpec : Prop := ∀ (s : MachineState) (_ : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (_ : l < 3) (_ : lf < htN l) (_ : CBuf cb)
    (_ : CoefAt s cb cs)
    (_ : StackMS s 160) (_ : s.getReg .x10 = BitVec.ofNat 64 l) (_ : s.getReg .x11 = BitVec.ofNat 64 tree)
    (_ : s.getReg .x12 = BitVec.ofNat 64 lf) (_ : s.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l))) (_ : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (_ : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (_ : s.getReg .x16 = cb),
    SimRun signImage s (htLeafM l tree lf cs true) 90000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*lf, 0x70000 + 96*lf + 96), (activeBase l, activeBase (l+1)), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt t l r.2 ∧
      Cost c 90000 (htL l * (htW l - 1)))

namespace TreeT.Live

theorem bounds {l : Nat} (hl : l < 3) :
    0x620000 ≤ activeBase l ∧ activeBase (l+1) ≤ 0x640000 ∧
    activeBase l + 32 * htL l * htW l = activeBase (l+1) := by
  interval_cases l <;> decide

theorem preserve {s t : MachineState} {l : Nat} {xs : Active} (hl : l < 3)
    (h : ActiveAt s l xs) (m : ∀ a : Word, activeBase l ≤ a.toNat →
    a.toNat < activeBase (l+1) → t.getMem a = s.getMem a) : ActiveAt t l xs := by
  obtain ⟨_, hi, eq⟩ := bounds hl
  refine ⟨h.len, h.size, fun i h1 j h2 => ?_⟩
  have b := Nat.mul_le_mul_right (htW l) h1
  rw [Nat.succ_mul] at b
  rw [Nat.mul_assoc 32] at eq
  obtain ⟨x,y,z⟩ := h.mem i h1 j h2
  refine ⟨(m _ ?_ ?_).trans x, (m _ ?_ ?_).trans y, (m _ ?_ ?_).trans z⟩ <;>
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega

/-- Only one leaf of a tree incurs the extra trace stores. -/
def price (opn i : Nat) := 74044 * i + if opn < i then 16000 else 0
theorem delta (opn i : Nat) :
    price opn (i+1) - price opn i = (if opn = i then 90044 else 74044) := by
  unfold price
  split_ifs <;> omega

/-- What holds at the entry of `ht_tree`; `s` is the state there, `F` the new frame. -/
structure TreeCtx (s : MachineState) (F l tree H M opn : Nat) (pr op : Word) (seed : BitVec 128) : Prop where
  hl : l < 4
  F8 : F % 8 = 0
  Flo : 0xdd30a0 ≤ F
  Fhi : F + 112 ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F + 112 ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  hH : H = 0x50000 ∨ H = 0x100000
  row : MetaR s M l
  seedm : SkSeedInMem s seed
  hpr : ∀ i < 1000, BitVec.ofNat 64 i ≠ pr
  hprg : ∀ g < 1000, BitVec.ofNat 64 g ≠ rv64_divu pr 12#64
  low : l < 3
  live : opn < htN l
  target : op = BitVec.ofNat 64 opn

def treeW (F l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x70000, 0x87400), (activeBase l, activeBase (l+1)), (F - 160, F + 112)]

/-- Before leaf `i`; `xs` are the leaves that are done. -/
structure LeavesInv (F l tree H M opn : Nat) (pr op : Word) (s : MachineState) (i : Nat) (xs : List (List Node × Active)) (t : MachineState) : Prop where
  regs : TreeRegs t F l tree H M pr op i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (treeW F l) s t
  saved : Saved treeSave F s t
  tab : t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16
  len : xs.length = i
  nodes : ∀ j < i, staged t j (xs.getD j ([], [])).1 ∧ ∀ x ∈ (xs.getD j ([], [])).1, InChain x
  trace : if opn < i then ActiveAt t l (xs.flatMap Prod.snd) else xs.flatMap Prod.snd = []

section
variable (active : ActiveLeafSpec) {s : MachineState} {F l tree H M opn : Nat} {pr op : Word} {seed : BitVec 128}
  (C : TreeCtx s F l tree H M opn pr op seed)
include C

/-- What the context says stays true in the loop. -/
theorem TreeCtx.still {t : MachineState} (hm : MemEqOutside (treeW F l) s t) : MetaR t M l ∧ SkSeedInMem t seed := by
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi
  obtain ⟨alo, ahi, _⟩ := bounds C.low
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ F + 112 ≤ a.toNat) → t.getMem a = s.getMem a :=
    fun a ha => hm a (by simp only [treeW]; rngs; omega)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2


include active

theorem getLeaf_spec (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Active)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M opn pr op s i xs t) (hpc : t.pc = SG_PC_ht_tree + 0x7c#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun signImage t (htLeafM l tree i co (some opn == some i)) ((if opn = i then 90000 else 74000) + 12) (fun u a c => u.pc = SG_PC_ht_tree + 0xa8#64 ∧ staged u i a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*i, 0x70000 + 96*i+96), (activeBase l, activeBase (l+1)), (F - 160, F)] t u ∧
      (∀ x ∈ a.1, InChain x) ∧ (if opn < i+1 then ActiveAt u l ((xs ++ [a]).flatMap Prod.snd) else (xs ++ [a]).flatMap Prod.snd = []) ∧
      Cost c ((if opn = i then 90000 else 74000) + 12) (htL l * (htW l - 1))) := by
  have hT := treeAt_SG
  have S1 := (C.still I.mem).1
  have hN := htN_bd C.hl
  obtain ⟨t1, a1, p1, r1, m1⟩ := trD_spec hT t hpc I.regs
  rw [if_neg (C.hpr i (by omega))] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_spec hT t1 p1 R1
  have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
    ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
  have M3 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have R3 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)

  have eq : BitVec.ofNat 64 i = op ↔ opn = i := by
    rw [C.target]
    have := C.live
    exact ⟨fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega, fun h => by rw [h]⟩
  rw [if_congr eq rfl rfl] at p2
  obtain ⟨t3,k,hk,a3,p3,r3,m3,y13⟩ : ∃ t3 k, k ≤ 1 ∧ Steps signImage t2 k k t3 ∧
      t3.pc = entSG.ht_tree + 0x88#64 ∧ RegsPreserved [.x13] t2 t3 ∧ (∀ b, t3.getMem b = t2.getMem b) ∧
      t3.getReg .x13 = (if opn = i then BitVec.ofNat 64 (slotA (1 + htChainOff l)) else 0#64) := by
    split_ifs at p2 ⊢ with h
    · obtain ⟨u,a,p,r,m,x⟩ := trG_spec hT t2 p2 (I.regs.keep R3 (by decide)) (mk M3) C.M8 C.Mhi
      exact ⟨u,1,le_rfl,a,p,r,m,x⟩
    · exact ⟨_,0,by decide,Steps.refl _,p2,fun _ _ => rfl,fun _ => rfl,x13⟩
  have M3' : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans (M3 a)
  have R3' := R3.trans r3 (c := [.x13]) (fun _ h => h) (fun _ h => h)
  obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_spec hT t3 p3 (I.regs.keep R3' (by decide)) (mk M3') C.hl C.M8 C.Mhi
  obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step treeCode_SG.ht_tree_c1 t4 p4
  have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3' a))
  have R5 : RegsPreserved callerClob t t5 := (R3'.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
  have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
  have hF := C.Flo; have hFh := C.Fhi; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega

  have co5 := coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp)
  have sp : StackMS t5 160 := by
    unfold StackMS MS_TAB_END
    rw [sp5]
    exact ⟨hF8, by omega, by omega⟩
  have y := (k5 _ (by decide : Reg.x13 ≠ .x1)).trans ((r4 _ (by decide)).trans y13)
  have z := (k5 _ (by decide : Reg.x16 ≠ .x1)).trans (x16.trans ((R3' _ (by decide)).trans h23))
  have pre := (((a1.trans a2).trans a3).trans a4).trans a5
  obtain ⟨al,ah,_⟩ := bounds C.low
  simp only [List.flatMap_append,List.flatMap_singleton]
  by_cases h : opn = i
  · rw [if_pos h] at y
    simp only [if_pos h, if_pos (show opn < i+1 by omega), beq_iff_eq.mpr (congrArg some h)]
    have run := active t5 p5 l tree i co cb C.low hi (cbuf hcb) co5 sp
      ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      y ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15) z
    refine steps_run pre (run.conseq (m₂ := 90000) le_rfl ?_) (by omega)
    rintro u a c ⟨⟨q1,q2,q3⟩,q4,q5,q6,q7⟩ _
    refine ⟨by rw [q1,ra5,BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, ?_,
      cost_mono (cost_add (cost_steps _ _) q7) (by omega) (by omega)⟩
    · rw [q3 b, M5]; rwa [stk,sp5]
    · have tr := I.trace
      rw [if_neg (by omega)] at tr
      rwa [tr, List.nil_append]
  · rw [if_neg h] at y
    simp only [if_neg h, beq_eq_false_iff_ne.mpr (show some opn ≠ some i by simpa)]
    have run := htLeaf_layout hT t5 p5 l tree i co cb C.hl (HtS.lowRoute C.low) hi (cbuf hcb) co5 sp.ok
      ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      y ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15) z
    refine steps_run pre (run.conseq (m₂ := 58000) le_rfl ?_) (by omega)
    rintro u a c ⟨⟨q1,q2,q3⟩,q4,q5,q6,q7⟩ _
    rw [stk,sp5] at q3
    refine ⟨by rw [q1,ra5,BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, ?_,
      cost_mono (cost_add (cost_steps _ _) q7) (by omega) (by omega)⟩
    · rw [q3 b, M5]; rngs at hb ⊢; omega
    · rw [q6, List.append_nil]
      have tr := I.trace
      split_ifs at tr ⊢ <;> first | omega | assumption | exact preserve C.low tr (fun b lo hi => (q3 b (by rngs; omega)).trans (M5 b))

/-- Leaf `i`, from `tr_have` to the next round. -/
theorem leaf_step (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Active)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M opn pr op s i xs t) (hpc : t.pc = SG_PC_ht_tree + 0x7c#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun signImage t (htLeafM l tree i co (some opn == some i)) ((if opn = i then 90000 else 74000) + 38) (fun u a c => u.pc = SG_PC_ht_tree + (if i + 1 < htN l then 0x50#64 else 0xf4#64) ∧
      LeavesInv F l tree H M opn pr op s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c ((if opn = i then 90000 else 74000) + 38) (htL l * (htW l - 1) + 1)) := by
  have hT := treeAt_SG
  obtain ⟨alo,ahi,_⟩ := bounds C.low
  have hN := htN_bd C.hl
  have hF := C.Flo; have hFh := C.Fhi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  refine (SimRun.then_steps_var (M := 26) (getLeaf_spec active C co cb hcb i xs t hi I hpc h23 hco) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, tr1, c1⟩ _
  have mem1 : MemEqOutside (treeW F l) s t1 := fun b hb => by
    rw [m1 b, I.mem b hb]
    simp only [treeW] at hb; rngs at hb ⊢
    omega
  obtain ⟨t2, a2, p2, r2, m2⟩ := trR_spec hT t1 p1
  obtain ⟨t5, a5, p5, r5, m5, z22⟩ := trS_spec hT t2 p2 ((I.regs.keep r1 (by decide)).keep r2 (by decide))
    (C.still (fun b hb => (m2 b).trans (mem1 b hb))).1 C.M8 C.Mhi (by omega) hN
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    (r1.trans r2 (c := callerClob) (fun _ h => h) (by decide)).trans r5 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000+96*i, 0x70000+96*i+96), (activeBase l,activeBase (l+1)), (F - 160, F)] t t5 :=
    fun b hb => (m5 b).trans ((m2 b).trans (m1 b hb))
  have hlen := I.len
  refine ⟨4, 4, t5, by decide, a2.trans a5, p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  · have S := I.regs
    refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
      (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R5 (fun _ h => h) (by decide), fun b hb => (m5 b).trans ((m2 b).trans (mem1 b hb)), fun p hp => ?_, ?_, by simp [hlen], fun j hj => ?_, ?_⟩
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [M5 _ (by rngs; natw; omega)]
      exact I.saved p hp
    · rw [M5 _ (by rngs; natw; omega)]
      exact I.tab
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j h
        refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
        have addr : 0x70000 + 96*j + 32*k < 2 ^ 64 := by omega
        have addr8 : 458752+96*j+32*k+8 < 18446744073709551616 := by omega
        have addr16 : 458752+96*j+32*k+16 < 18446744073709551616 := by omega
        refine (mem k hk).of_memEqOutside M5 ?_ ?_ ?_ <;> rngs <;> natw <;> simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16] <;> omega
      · obtain rfl : j = i := by omega
        refine ⟨⟨v1.1, fun k hk => ?_⟩, lt1⟩
        obtain ⟨e0, e8, e16⟩ := v1.2 k hk
        exact ⟨(m5 _).trans ((m2 _).trans e0), (m5 _).trans ((m2 _).trans e8), (m5 _).trans ((m2 _).trans e16)⟩
    · split_ifs at tr1 ⊢
      · exact preserve C.low tr1 (fun b _ _ => (m5 b).trans (m2 b))
      · exact tr1
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    rngs
    omega

omit active in
theorem group_head (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M opn pr op s (12 * g) xs t)
    (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    SimRun signImage t (coefsM seed l tree g) 210022 (fun u co c => u.pc = SG_PC_ht_tree + 0x7c#64 ∧ LeavesInv F l tree H M opn pr op s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 210022 13) := by
  have hT := treeAt_SG
  obtain ⟨alo,ahi,_⟩ := bounds C.low
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  -- the invariant only needs registers and untouched memory
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u → LeavesInv F l tree H M opn pr op s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, fun j hj => ?_, ?_⟩
    · have hb'' := hb
      simp only [treeW] at hb''; rngs at hb''
      rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]
      exact I.tab
    · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j hj
      refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
      obtain ⟨e0, e8, e16⟩ := mem k hk
      have addr : 0x70000 + 96*j + 32*k < 2 ^ 64 := by omega
      have addr8 : 458752+96*j+32*k+8 < 18446744073709551616 := by omega
      have addr16 : 458752+96*j+32*k+16 < 18446744073709551616 := by omega
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega) (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega)] <;> assumption
    · have tr := I.trace
      split_ifs at tr ⊢
      · exact preserve C.low tr (fun b lo hi => K b (by omega) (by omega))
      · exact tr
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trA_spec hT t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_spec hT t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  rw [if_neg (C.hprg g (by omega))] at p2
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_spec hT t2 p2 I2.regs (C.still I2.mem).1 C.M8 C.Mhi x23
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step treeCode_SG.ht_tree_c0 t3 p3
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
  have I4 := keepI t4 R4 (fun b _ => M4 b)
  have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
  have run := coefs_spec hT.field t4 p4 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
    ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (C.still I4.mem).2 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
    ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
  refine steps_run (((a1.trans a2).trans a3).trans a4) (run.conseq (m₂ := 210000) le_rfl ?_) (by decide)
  rintro u co c ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ _
  refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
    ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, cost_mono (cost_add (cost_steps _ _) q6) (by decide) (by decide)⟩
  rw [q3 b, M4]
  rngs at hb ⊢
  rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]
  omega


omit active C
theorem seqCost {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n B : Nat} (K : Nat → Nat) (inc : Monotone K)
    (hstep : ∀ i xs s, i < n → I i xs s → SimRun image s (f i) (K (i+1) - K i) (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c (K (i+1) - K i) B)) :
    ∀ k i xs s, i + k = n → I i xs s → SimRun image s (seqM f k i) (K n - K i) (fun t as c => I n (xs ++ as) t ∧ Cost c (K n - K i) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s hi hI
    refine (SimRun.of_steps_val [] (Steps.refl s)).conseq (by omega) ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    obtain rfl : i = n := by omega
    exact ⟨by simpa using hI, by simp [Cost]⟩
  | succ k ih =>
    intro i xs s hi hI
    have a1 := inc (show i ≤ i+1 by omega)
    have a2 := inc (show i+1 ≤ n by omega)
    rw [seqM]
    refine (VfCommonHelpers.SimRun.bind_flat (m₂ := K n - K (i+1)) (hstep i xs s (by omega) hI) (fun t a c ⟨h1, h2⟩ _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    have h3 := (ih (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
    rw [map_eq_bind_pure_comp] at h3
    refine h3.conseq le_rfl ?_
    rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
    refine ⟨by simpa using h4, cost_mono (cost_add h2 h5) ?_ ?_⟩ <;> first | omega | rw [Nat.succ_mul]; omega

theorem increasing (opn : Nat) : Monotone (price opn) := by
  intro i j h
  unfold price
  split_ifs <;> omega

def budget (l opn g : Nat) := 210022 * g + price opn (min (12*g) (htN l))

theorem groups_inc (l opn : Nat) : Monotone (budget l opn) := by
  intro i j h
  exact Nat.add_le_add (by omega) (increasing opn (by omega))

theorem room {l opn : Nat} (hl : l < 3) (ho : opn < htN l) :
    budget l opn (nGrps l) ≤ nGrps l * 1098550 := by
  unfold budget price
  interval_cases l <;> norm_num [htN, nGrps] at * <;> split_ifs <;> omega

include active C
theorem group_step (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M opn pr op s (12 * g) xs t)
    (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    SimRun signImage t (coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12*g+j))) (grpLeaves l g) 0) (budget l opn (g+1) - budget l opn g) (fun u ys c =>
      u.pc = SG_PC_ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0xf4#64) ∧ LeavesInv F l tree H M opn pr op s (12 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c (budget l opn (g+1) - budget l opn g) (12 * (htL l * (htW l - 1) + 1) + 13)) := by
  have hT := treeAt_SG
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  let K := fun j => price opn (12*g+j)
  have inc : Monotone K := fun _ _ h => increasing opn (Nat.add_le_add_left h _)
  have hK := inc (Nat.zero_le (grpLeaves l g))
  have eq : budget l opn (g+1) - budget l opn g = 210022 + (K (grpLeaves l g) - K 0) := by
    unfold budget
    rw [show min (12*(g+1)) (htN l) = 12*g + grpLeaves l g by omega, Nat.min_eq_left (by omega : 12*g ≤ htN l)]
    simp only [K, Nat.add_zero] at hK ⊢
    omega
  rw [eq]
  refine (VfCommonHelpers.SimRun.bind_flat (m₂ := K (grpLeaves l g) - K 0) (group_head C g xs t hg I hpc) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have loop := seqCost (image := signImage) K inc (f := fun j => htLeafM l tree (12 * g + j) co (some opn == some (12*g+j))) (n := grpLeaves l g) (B := htL l * (htW l - 1) + 1)
    (I := fun j ys u => u.pc = SG_PC_ht_tree + (if j < grpLeaves l g then 0x7c#64 else if 12 * g + j < htN l then 0x50#64 else 0xf4#64) ∧
      LeavesInv F l tree H M opn pr op s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · refine loop.conseq le_rfl ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 1) ≤ 12 * (htL l * (htW l - 1) + 1) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    simp only [K, ← Nat.add_assoc, delta]
    refine (SimRun.then_steps_var (M := 3) (leaf_step active C co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq (by split_ifs <;> omega) (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves l g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_spec hT v e1 e2.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, ⟨by rw [b2, if_pos hj']; rfl, ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        cost_mono (cost_add e5 (cost_steps _ _)) (by split_ifs <;> omega) (by omega)⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab,
        e2.len, fun j hj => ⟨⟨(e2.nodes j hj).1.1, fun k hk => nk ((e2.nodes j hj).1.2 k hk)⟩, (e2.nodes j hj).2⟩, by
          have tr := e2.trace
          split_ifs at tr ⊢
          · exact preserve C.low tr (fun b _ _ => b4 b)
          · exact tr⟩
    · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj'], e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by split_ifs <;> omega) (by omega)⟩

theorem leaves_run (t : MachineState) (I : LeavesInv F l tree H M opn pr op s 0 [] t) (hpc : t.pc = SG_PC_ht_tree + 0x50#64) :
    SimRun signImage t (htLeavesM seed l tree (some opn)) (nGrps l * 1098550) (fun u xs c => u.pc = SG_PC_ht_tree + 0xf4#64 ∧
      (∃ ys, LeavesInv F l tree H M opn pr op s (htN l) ys u ∧ xs.1 = ys.map Prod.fst ∧ ActiveAt u l xs.2) ∧ Cost c (nGrps l * 1098550) (nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13))) := by
  let collect := fun gs : List (List (List Node × Active)) => (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)
  have e : htLeavesM seed l tree (some opn) = collect <$> seqM (fun g => coefsM seed l tree g >>= fun co =>
      seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12*g+j))) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have loop := seqCost (image := signImage) (budget l opn) (groups_inc l opn) (n := nGrps l) (B := 12 * (htL l * (htW l - 1) + 1) + 13)
    (f := fun g => coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12*g+j))) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = SG_PC_ht_tree + (if 12 * g < htN l then 0x50#64 else 0xf4#64) ∧ LeavesInv F l tree H M opn pr op s (min (12 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    have cap := room C.low C.live
    refine (loop.map collect).conseq (by omega) ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    have tr := q2.trace
    rw [if_pos C.live] at tr
    exact ⟨q1, ⟨_, q2, rfl, tr⟩, cost_mono q3 (by omega) le_rfl⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_step active C g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
    · rw [e1]
      by_cases h : 12 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]
      exact e2

end

/-- Memory that the leaf loop and the search change. -/
def treeUW (F l : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x70000,0x87400), (activeBase l,activeBase (l+1)), (0x100000 + 64, 0x100000 + 64 * tip0 l), (MS_STATE, RETRY_END), (F - 192, F + 112)]

theorem treeU_run (active : ActiveLeafSpec) (hMs : MsUSpec) {s : MachineState} {F l tree M tr lf cr opn : Nat} {pr op mu tab : Word} {seed : BitVec 128}
    (C : TreeCtx s F l tree 0x100000 M opn pr op seed) (hl3 : l < 3) (hFs : MS_TAB_END + 192 ≤ F) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64) (hlf : lf < htN (l + 1))
    (hcr : cr < htCarryT (l + 1)) (hub : UBAt s l tr lf cr mu) (hup : UpAt s l mu)
    (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 0x100000) (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    SimRun signImage s (htTreeU fullUP seed l tree opn tr lf cr) (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (treeUW F l) ∧
      Cost c (trCyc l + msCyc l + PC * mTop l) (trBl l + mTop l) ∧ ActiveAt t l r.active ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x100000) (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
  have hT := treeAt_SG
  obtain ⟨H, hHdef⟩ : ∃ H, H = 0x100000 := ⟨_, rfl⟩
  rw [← hHdef] at C ha2 ⊢
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨alo,ahi,_⟩ := bounds hl3
  have ht := (staging_room.1 l C.hl).2
  have hn3 : l ≠ 3 := by omega
  simp only [MS_TAB_END] at hFs
  obtain ⟨Y, hY⟩ : ∃ Y, Y = PC * mTop l := ⟨_, rfl⟩
  rw [← hY]
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_spec hT s hpc hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : LeavesInv F l tree H M opn pr op s 0 [] t1 := ⟨R1, r1, fun b hb => m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, fun j hj => absurd hj (by omega), by simp⟩
  unfold htTreeU
  refine steps_run (m := nGrps l * 1098550 + (4 + (msCyc l + Y + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) + 13))) a1 ?_ (by unfold trCyc trBl; rw [if_neg hn3]; omega)
  refine VfCommonHelpers.SimRun.bind_flat (leaves_run active C t1 I1 p1) ?_
  rintro t2 lv c2 ⟨p2, ⟨xs,I2,hnds,act⟩, hc2⟩ _
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec hT t2 p2 I2.regs C.F8 C.Fhi
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step treeCode_SG.ht_tree_c3 t3 p3
  have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
  have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
  have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  have ends : EndsAt t4 l lv.1 := by
    have HN : ∀ i < htN l, staged t2 i (lv.1.getD i []) ∧ ∀ x ∈ lv.1.getD i [], InChain x := by
      intro i hi
      rw [hnds, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
      have h := I2.nodes i hi
      rw [List.getD_eq_getElem _ _ (by omega)] at h
      exact h
    refine ⟨by rw [hnds, List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
    obtain ⟨a,b,c⟩ := (HN i hi).1.2 j hj
    exact ⟨(M4 _).trans a, (M4 _).trans b, (M4 _).trans c⟩
  have hHn : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat]; omega
  have htab4 : MsTabAt t4 tab l := fun i hi => by
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [M4, I2.mem _ (by
      simp only [treeW]; rngs; rw [hn]
      omega)]
    exact htab i hi
  have hmu := hup.lo
  rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hmu
  have hmh := hup.hi
  have out : ∀ b : Word, (0x4900 ≤ b.toNat ∧ b.toNat < 0x49b8 ∨ 0x10000 ≤ b.toNat ∧ b.toNat < 0x50000 ∨ F + 112 ≤ b.toNat) → t4.getMem b = s.getMem b := fun b hb => by
    rw [M4, I2.mem _ (by
      simp only [treeW]; rngs
      omega)]
  have ub : ∀ i < 0xb8, t4.getMem (ubA i) = s.getMem (ubA i) := fun i hi => out _ (by rw [ubA, BitVec.toNat_ofNat]; simp only [ADDR_UB]; omega)
  have hub4 : UBAt t4 l tr lf cr mu := ⟨(ub _ (by decide)).trans hub.hdr, (ub _ (by decide)).trans hub.tree, (ub _ (by decide)).trans hub.z0, (ub _ (by decide)).trans hub.z1,
    (ub _ (by decide)).trans hub.carry, (ub _ (by decide)).trans hub.row, (ub _ (by decide)).trans hub.offers, (ub _ (by decide)).trans hub.refused, (ub _ (by decide)).trans hub.state⟩
  have hup4 : UpAt t4 l mu := ⟨fun i hi => (out _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (hup.row i hi), hup.al, by rw [sp4n]; omega, hmh, fun k hk x hx => by
    have := HtS.dp_addr (l := l + 1) (by omega) hk hx
    exact (out _ (by rw [BitVec.toNat_ofNat]; omega)).trans (hup.dp k hk x hx)⟩
  have run := hMs t4 l tree tr lf cr lv.1 mu tab (BitVec.ofNat 64 H) p4 hl3 htr hrt hlf hcr hub4 hup4 htab4 ht8 (by rw [sp4n]; omega) hthi
    (by rw [hHdef]) ends
    ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; simp only [MS_TAB_END]; omega, by rw [sp4n]; omega⟩
    ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
  refine steps_run (m := msCyc l + Y + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) + 13) (a3.trans a4) ?_ (by omega)
  have run' := run.map (fun t => (⟨lv.2, t⟩ : TreeU))
  rw [map_eq_bind_pure_comp] at run'
  rw [← hY] at run'
  refine (SimRun.then_steps_var (M := 13) run' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  rw [hHn, stk, sp4n] at m5
  obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_spec hT t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 C.Fhi
  -- memory since the end of the leaf loop
  have M6 : MemEqOutside (uMem ++ [(H + 64, H + 64 * tip0 l), (MS_STATE, RETRY_END), (F - 192, F)]) t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
  simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, RETRY_END] at M6 ⊢
  have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
    exact I2.saved p hp
  refine ⟨13, 13, t6, le_rfl, a6, ⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ?_, ?_⟩
  · rw [p6, sv (.x1, 0) (by decide)]
  · by_cases h2 : r = .x2
    · rw [h2, z2, hsp]
    by_cases hs : r ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
      rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]
  · have hb' := hb
    simp only [treeUW, uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, RETRY_END, ← hHdef] at hb'
    rngs at hb'
    rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; omega)]
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) ?_ ?_ <;> (try unfold trCyc) <;> (try unfold trBl; rw [if_neg hn3]) <;> omega
  · exact preserve hl3 act (fun b lo hi => M6 b (by rngs; omega))
  · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
    cases top with
    | none => exact x6.trans q5
    | some p => exact ⟨x6.trans q5.1, q5.2.1.congr m6, fun k hk => (m6 _).trans (q5.2.2 k hk)⟩

end TreeT.Live

/-- **`ht_tree` for trees 0 to 2.** -/
theorem htTreeU_spec (active : ActiveLeafSpec) (hMs : MsUSpec) : HtTreeUSpec := by
  intro s seed l tree tr lf cr opn m mu tab hpc hl3 htr hrt hlf hcr hub hup hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hop hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  simp only [MS_TAB_END] at hslo
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ (-1 : Word) := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show ((-1 : Word)).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.Live.TreeCtx s F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) seed := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, Or.inr rfl, ?_, hseed, hng, fun g hg => ?_, hl3, hop, rfl⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 from rfl] at this
      omega
  refine (TreeT.Live.treeU_run active hMs C hl3 (by simp only [MS_TAB_END]; omega) htr hrt hlf hcr hub hup hpc hx2 htab ht8 (by omega) hthi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 304 = F - 192 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine
