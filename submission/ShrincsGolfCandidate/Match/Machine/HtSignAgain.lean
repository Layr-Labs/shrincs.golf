import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.HtTreeU

section E1HtSignTreeR

/-!
# One tree of `ht_sign`, words 88 to 128: `MidSpec` from `HtTreeUSpec`

The word of the leaf above comes from the accepted answer (`treeU_inv`, `acc_word`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The accepted answer -/

theorem off_acc (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) : ∀ ps n j, PathInv (fun y => ∀ p a, y = .inl (some (p, a)) → A a = true) (offP c A k l r ps n j)
  | [], n, j => by rw [offP]; exact fun p a h => by cases h
  | q :: ps, n, j => by
    rw [offP]
    intro a
    change PathInv _ (if A a then pure (.inl (some (q, a))) else if A.stop j a || n == 1 then pure (.inl none) else offP c A k l r ps (n - 1) (A.left j a))
    by_cases h : A a = true
    · rw [if_pos h]; intro p b e; cases e; exact h
    · rw [if_neg h]
      split_ifs
      · exact fun p b e => by cases e
      · exact off_acc c A k l r ps _ _

theorem rest_acc (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k n j : Nat) (h : HalfP) : PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (restUP c A b tl tr k n j h) := by
  unfold restUP
  split_ifs
  · exact fun p a e => by cases e
  · refine (Out.all _).bind fun x _ => (Out.all _).bind fun y _ => (off_acc c A k _ _ _ n j).bind fun z hz => ?_
    rcases z with (_ | ⟨p, a⟩) | z
    · exact fun p a e => by cases e
    · exact fun p' a' e => by cases e; exact hz _ _ rfl
    · exact fun p a e => by cases e

theorem try_acc (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : ∀ f n j h, PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (tryP c A b tl tr k f n j h)
  | 0, _, _, _ => fun p a e => by cases e
  | f + 1, n, j, h => by
    rw [tryP]
    refine (Out.all _).bind fun x _ => ?_
    obtain ⟨ok, h⟩ := x
    cases ok
    · exact rest_acc c A b tl tr k n j h
    · refine (off_acc c A k _ _ _ n j).bind fun z hz => ?_
      rcases z with (_ | ⟨p, a⟩) | ⟨n', j'⟩
      · exact fun p a e => by cases e
      · change ∀ p' a', (if h.l.twins || h.r.twins then none else some ((h.l.pick p.1, h.r.pick p.2), a)) = some (p', a') → A a' = true
        intro p' a' e
        split_ifs at e
        cases e; exact hz _ _ rfl
      · exact try_acc c A b tl tr k f n' j' _

theorem full_acc (c : Ctx) (A : Judge) : ∀ t k, PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (fullUP c A t k)
  | .tip _, _ => fun p a e => by cases e
  | .join b n tl tr, k => try_acc c A b tl tr k _ _ _ _

/-- The known leaf is in the result, and the accepted answer has a word. -/
theorem treeU_inv (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l) (tr lf cr : Nat) :
    PathInv (fun r => r.nds.getD p.lf 0 = p.nd ∧ ∀ q a, r.top = some (q, a) → accU (skipOK (l + 1)) (l + 1) cr a = true) (htTreeU fullUP seed l tree (some p) ds tr lf cr) :=
  (leaves_pre seed hl tree p ds hp).bind fun _ h => (full_acc _ _ _ _).bind fun _ h' => ⟨h, h'⟩

theorem acc_word {l cr : Nat} {a : BitVec 256} (hl : l < 4) (h : accU (skipOK l) l cr a = true) : WotsOK l ((decodeHWotsTarget l cr a).getD []) := by
  change (decodeHWotsTarget l cr a).any (skipOK l) = true at h
  cases e : decodeHWotsTarget l cr a with
  | none => rw [e] at h; cases h
  | some ds => exact target_ok hl e

/-! ### Numbers -/

theorem rsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
theorem rsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
theorem hdr_or : ∀ l < 3, ∀ lf < 1024, BitVec.ofNat 64 ((l + 1) * 2 ^ 8) ||| 4#64 ||| BitVec.ofNat 64 (lf * 2 ^ 12) = BitVec.ofNat 64 (4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12) := by
  decide +kernel
theorem tree_lt (p : HTPos) (l : Nat) : htTree l p.nat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (posNat_lt p) (by decide))
theorem digs_lt {l : Nat} {ds : List Nat} (hl : l < 4) (h : WotsOK l ds) (c : Nat) : ds.getD c 0 < htW l := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge c ds.length with hc | hc
  · rw [List.getElem?_eq_getElem hc]; exact h.2.1 _ (List.getElem_mem hc)
  · rw [List.getElem?_eq_none hc]; interval_cases l <;> decide

/-! ### Blocks -/

shrincs_block t1 := symRun { noAlias := true } (hsC 88 17) (hsP 88) 60
shrincs_block t2 := symRun {} (hsC 105 13) (hsP 105) 60
shrincs_block t3 := symRun {} (hsC 118 3) (hsP 118) 60
shrincs_block t4 := symRun {} (hsC 121 4) (hsP 121) 60
shrincs_block t5 := symRun {} (hsC 125 4) (hsP 125) 60

/-- The block `UB`. -/
theorem t1_run {s : MachineState} {l tr lf cr : Nat} (hpc : s.pc = hsP 88) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h8 : s.getReg .x8 = BitVec.ofNat 64 cr) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1)))
    (hm : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1) + 56)) = BitVec.ofNat 64 (mTop l)) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = hsP 105 ∧ UBAt t l tr lf cr (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1))) ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      MemEqOutside [(0x4900, 0x49b8)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have e8 := shlN (a := l + 1) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or l hl lf hlf
  rw [hR] at h27 hm ⊢
  have q : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56) = BitVec.ofNat 64 n) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have q' : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 n = BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56)) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have ac : safeAccessValid (BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56)) 8 = true := accSafe0 (by omega) (by unfold VM_LO VM_HI; omega)
  have hs := hs_steps_cold' 88 17 t1 (by decide) s hpc (by
    ev [t1.res, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh]
    simp [q, q', ac]
    try decide)
  refine ⟨_, hs, by simp only [Result.toState_pc, t1.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · constructor <;> ev [t1.res, ubA, ADDR_UB, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh, hm] <;> simp [SKIP_K]
  · have k : ∀ n : Nat, 0x4900 ≤ n → n < 0x49b8 → a ≠ BitVec.ofNat 64 n := ha
    ev [t1.res, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh, hm]
    simp [k]

/-- The arguments of `ht_tree`. -/
theorem t2_run {s : MachineState} {F l tree lf : Nat} {m : Word} (hpc : s.pc = hsP 105) (hl : l < 3) (hlf : lf < 1024) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) (g1 : s.getMem (BitVec.ofNat 64 (F + 192)) = BitVec.ofNat 64 tree) (g2 : s.getMem (BitVec.ofNat 64 (F + 200)) = BitVec.ofNat 64 lf)
    (g3 : s.getMem (BitVec.ofNat 64 (F + 216)) = m) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = SG_PC_ht_tree ∧ t.getReg .x1 = hsP 118 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = ADDR_HT_HEAP ∧
      t.getReg .x13 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x14 = BitVec.ofNat 64 lf ∧ t.getReg .x15 = m ∧ t.getReg .x16 = BitVec.ofNat 64 (RO_MS + 640 * l) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨n1, n2, n3⟩ := hF.num
  have n4 := hF.f8
  refine ⟨_, hs_steps_cold 105 13 t2 (by decide) s hpc ?_, by simp only [Result.toState_pc, t2.res, E.eval], rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [t2.res, h2]
    exact ⟨accSafe0 (by omega) (by unfold VM_LO VM_HI; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI; omega), accSafe0 (by omega) (by unfold VM_LO VM_HI; omega)⟩
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, t2.res, h20]
    interval_cases l <;> decide
  · ev [t2.res, h2, g1]
  · ev [t2.res, h2, g2]; exact xor1N (by omega)
  · ev [t2.res, h2, g2]
  · ev [t2.res, h2, g3]
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, t2.res, h20]
    interval_cases l <;> decide

/-- Did the search fail? -/
theorem t3_run {s : MachineState} {v l : Nat} (hpc : s.pc = hsP 118) (hv : v < 2) (h10 : s.getReg .x10 = BitVec.ofNat 64 v) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if v = 0 then hsP 243 else hsP 121) ∧ t.getReg .x10 = BitVec.ofNat 64 (l + 1) ∧ RegsPreserved [.x5, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps_cold 118 3 t3 (by decide) s hpc trivial, ?_, by ev [t3.res, h20], SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, t3.res, E.eval, BinOp.eval, CmpOp.eval, h10]
  interval_cases v <;> decide

/-- The arguments of `hs_path`. -/
theorem t4_run {s : MachineState} {F l n : Nat} (hpc : s.pc = hsP 121) (hl : l < 3) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (g : s.getMem (BitVec.ofNat 64 (F + 208)) = BitVec.ofNat 64 n) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 125 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 0x100000 ∧ t.getReg .x12 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨n1, n2, n3⟩ := hF.num
  have n4 := hF.f8
  refine ⟨_, hs_steps_cold 121 4 t4 (by decide) s hpc ?_, by simp only [Result.toState_pc, t4.res, E.eval], rfl, ?_, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [t4.res, h2]
    exact accSafe0 (by omega) (by unfold VM_LO VM_HI; omega)
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, t4.res, h20]
    interval_cases l <;> decide
  · ev [t4.res, h2, g]

/-- Counter 0. -/
theorem t5_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 125) (hl : l < 3) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = hsP 129 ∧ t.getMem (BitVec.ofNat 64 (0x1070 + 8 * (l + 1))) = 0#64 ∧ RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x1070 + 8 * (l + 1), 0x1070 + 8 * (l + 1) + 8)] s t := by
  have e3 := shlN (a := l + 1) (k := 3) (by decide) (by omega)
  have a0 : (l + 1) * 2 ^ 3 + 4096 + 112 = 0x1070 + 8 * (l + 1) := by omega
  have a1 : (l + 1) * 2 ^ 3 + 4208 = 0x1070 + 8 * (l + 1) := by omega
  refine ⟨_, hs_steps_cold 125 4 t5 (by decide) s hpc ?_, by simp only [Result.toState_pc, t5.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [t5.res, h20, sh3, e3, a0, a1]
  · exact accSafe0 (by omega) (by unfold VM_LO VM_HI; omega)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

/-! ### Frames -/

section
variable {l : Nat}

theorem ctr_addr : ADDR_CTRS + BitVec.ofNat 64 (8 * l) = BitVec.ofNat 64 (0x1070 + 8 * l) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]
theorem non_addr : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + l)) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by
  rw [show ADDR_SMALL_DIGS = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add]; congr 1; omega

theorem w2_frame {rs : List (Nat × Nat)} {s t : MachineState} {x : Nat} (hl : l < 4) (hm : MemEqOutside rs s t) (h : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) x)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x10a0 + 16 * l ∨ 0x10a0 + 16 * l + 16 ≤ rng.1) : W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) x := by
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  unfold W2At at h ⊢
  rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at h ⊢
  exact ⟨(fr hm (by omega) fun r h => by have := hr r h; omega).trans h.1, (fr hm (by omega) fun r h => by have := hr r h; omega).trans h.2⟩

end

/-! ### The tree -/

/-- Words 88 to 128 in round `l + 1`. The two nodes of the accepted pair are still in the heap. -/
def MidSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l ctr : Nat) (pre up : Pre) (ds : List Nat), Fr F → l < 3 → s.pc = hsP 88 →
  Env s seed t3 gd → Wait s gd.pos F l ctr pre ds → Sib s gd.pos F (l + 1) up → s.getReg .x8 = BitVec.ofNat 64 (auth0Strip (l + 1) up.nd).2 →
  HybRun s (signTreeS fullUP seed gd.pos l ctr pre up ds) (trCycHyb l + msCyc l + PC_NAT * mTop l + 12000 + (trBl l + mTop l)) (fun t r c =>
    RegsPreserved allClob s t ∧ MemEqOutside (treeR gd.pos l F) s t ∧ Cost c (trCycHyb l + msCyc l + PC_NAT * mTop l + 12000) (trBl l + mTop l) ∧
    match r with
    | .inl k => k = l + 1 ∧ t.pc = hsP 243 ∧ t.getReg .x10 = BitVec.ofNat 64 k
    | .inr (o, d) => t.pc = hsP 129 ∧ LR t F (l + 1) (l + 1) (topH (l + 1)) gd.pos ∧ Got t (l + 1) 0 d ∧ LayerInMem t gd.pos l o ∧ PT t F (laySlot gd.pos (l + 1)) ∧
        (NodeAt t (BitVec.ofNat 64 0x100040) o.top.1 ∧ NodeAt t (BitVec.ofNat 64 0x100060) o.top.2) ∧ InMerkle o.top.1 ∧ InMerkle o.top.2)

/-- What `signTreeS` makes of the tree. -/
def treeRes (p : HTPos) (l ctr cr : Nat) (t : TreeU) : Nat ⊕ (LayerOut × List Nat) :=
  match t.top with
  | none => .inl (l + 1)
  | some (q, a) => .inr (⟨ctr, (authPath l (p.leafAt l) t.nds q).2, t.mids.getD (p.leafAt l) [], (authPath l (p.leafAt l) t.nds q).1, nodesOf q⟩, (decodeHWotsTarget (l + 1) cr a).getD [])

theorem signTree_map (U : WordFn) (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) : signTreeS U seed p l ctr pre up ds =
    treeRes p l ctr (auth0Strip (l + 1) up.nd).2 <$> htTreeU U seed l (htTree l p.nat) (some pre) ds (htTree (l + 1) p.nat) (p.leafAt (l + 1)) (auth0Strip (l + 1) up.nd).2 := by
  rw [signTreeS, map_eq_bind_pure_comp]
  refine bind_congr fun t => ?_
  rw [Function.comp, treeRes]
  rcases t.top with _ | ⟨q, a⟩ <;> rfl

theorem LR.keep {s t : MachineState} {F l i H : Nat} {p : HTPos} {c : List Reg} (h : LR s F l i H p) (hr : RegsPreserved c s t) (hc : ∀ r ∈ [Reg.x2, .x20, .x21, .x22, .x23, .x25, .x27], r ∉ c) :
    LR t F l i H p :=
  ⟨(hr _ (hc _ (by decide))).trans h.x2, (hr _ (hc _ (by decide))).trans h.x20, (hr _ (hc _ (by decide))).trans h.x21, (hr _ (hc _ (by decide))).trans h.x22, (hr _ (hc _ (by decide))).trans h.x23,
    (hr _ (hc _ (by decide))).trans h.x25, (hr _ (hc _ (by decide))).trans h.x27⟩

theorem fit_both : ∀ {t : Tr} {p : VT × VT}, FitPair t p → InMerkle p.1.val ∧ InMerkle p.2.val
  | .join _ _ _ _, _, h => ⟨fit_val h.1, fit_val h.2⟩
  | .tip _, _, h => h.elim

theorem mid_run (hT : HtTreeUSpecHyb) : MidSpec := by
  intro s seed t3 gd F l ctr pre up ds hF hl hpc env wt sb h8
  have hl4 : l < 4 := by omega
  have hl5 : l + 1 < 4 := by omega
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have hM : MS_STATE = 0x110000 := rfl
  have hE : MS_TAB_END = 0xdd3000 := rfl
  have hB : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨o1, o2, o3⟩ := off_nums hl4
  obtain ⟨hlfN, _, _, hus, h37, _, _, hnext, _, _⟩ := pos_nums gd.pos hl4
  obtain ⟨hlfU, _⟩ := pos_nums gd.pos hl5
  have hN : ∀ k < 4, htN k ≤ 1024 := by decide
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le hlfN (hN l hl4)
  have hlu : gd.pos.leafAt (l + 1) < 1024 := lt_of_lt_of_le hlfU (hN _ hl5)
  obtain ⟨hsb, hxN, _⟩ := sib_ok l hl4 _ hlfN
  have hne : gd.pos.leafAt l ^^^ 1 ≠ gd.pos.leafAt l := fun e => by
    have := congrArg (gd.pos.leafAt l ^^^ ·) e
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
    exact absurd this (by decide)
  have hL : htL l ≤ 22 := by interval_cases l <;> decide
  have hLu : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
  have hH : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
  have eM : ∀ k < 4, (BitVec.ofNat 64 (RODATA_LO + 128 * k)).toNat = RODATA_LO + 128 * k := fun k hk => bv_ofNat_toNat_of_lt (by omega)
  have eT : (BitVec.ofNat 64 (RO_MS + 640 * l)).toNat = RO_MS + 640 * l := bv_ofNat_toNat_of_lt (by omega)
  have hcr : (auth0Strip (l + 1) up.nd).2 < htCarryT (l + 1) := Nat.mod_lt _ (by interval_cases l <;> decide)
  have hcap := (metaV hl5 (meta_of_ro env.ro hl5)).cap
  rw [if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add] at hcap
  rw [signTree_map]
  generalize (auth0Strip (l + 1) up.nd).2 = cr at *
  -- the block of the message call, then the arguments
  obtain ⟨t1, s1, p1, ub, r1, m1⟩ := t1_run hpc hl hlu sb.lr.x20 sb.lr.x21 sb.lr.x22 h8 sb.lr.x27 hcap
  have e1 := env.frame m1 (by rng; unfold Free; simp only; omega)
  have k1 : ∀ n : Nat, 192 ≤ n → n < 224 → t1.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n _ _ => fr m1 (by omega) (by rng; omega)
  have l1 := LR.keep sb.lr r1 (by decide)
  obtain ⟨t2, s2, p2, v1, v10, v11, v12, v13, v14, v15, v16, r2, m2⟩ := t2_run p1 hl hlf hF l1.x2 l1.x20 ((k1 _ (by decide) (by decide)).trans wt.tree)
    ((k1 _ (by decide) (by decide)).trans wt.leaf) ((k1 _ (by decide) (by decide)).trans wt.row)
  have M2 : MemEqOutside [(0x4900, 0x49b8)] s t2 := fun a ha => (m2 a).trans (m1 a ha)
  have e2 := env.frame M2 (by rng; unfold Free; simp only; omega)
  have l2 := LR.keep l1 r2 (by decide)
  have R2 : RegsPreserved allClob s t2 := r1.trans r2 (by decide) (by decide)
  have x2 : (t2.getReg .x2).toNat = F := by rw [l2.x2, bv_ofNat_toNat_of_lt (by omega)]
  have ub2 : UBAt t2 l (htTree (l + 1) gd.pos.nat) (gd.pos.leafAt (l + 1)) cr (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1))) :=
    ⟨(m2 _).trans ub.hdr, (m2 _).trans ub.tree, (m2 _).trans ub.z0, (m2 _).trans ub.z1, (m2 _).trans ub.carry, (m2 _).trans ub.row, (m2 _).trans ub.offers, (m2 _).trans ub.refused,
      (m2 _).trans ub.state⟩
  have hrun := hT t2 seed l (htTree l gd.pos.nat) _ _ cr pre (gd.pos.leafAt l) ds _ _ _ p2 hl (tree_lt _ _) (tree_lt _ _) hlfU hcr ub2
    ⟨meta_of_ro e2.ro hl5, by rw [eM _ hl5]; omega, by rw [x2, eM _ hl5]; omega, by rw [eM _ hl5]; omega, e2.dp _ hl5⟩
    (meta_of_ro e2.ro hl4) (by rw [eM _ hl4]; omega) (by rw [x2, eM _ hl4]; omega) (by rw [eM _ hl4]; omega)
    (e2.ms l (by omega)) (by rw [eT]; omega) (by rw [x2, eT]; omega) (by rw [eT]; omega) e2.seed
    (by rw [wt.lf]; exact hxN) wt.mer (node_frame (a := 0x1360) M2 wt.nd (by decide) (by rng; omega)) (coefB_frame M2 (wt.co hl) (by rng; omega))
    hlfN (by rw [wt.lf]; exact hne.symm) (wdigs_frame M2 wt.got.wd hL (by rng; omega)) wt.got.lt (by unfold StackMS; rw [x2]; omega)
    v10 v11 v12 (by rw [v13, wt.lf]) v14 v15 v16
  have hrun := (show HybRun t2 (htTreeU fullUP seed l (htTree l gd.pos.nat) (some pre) ds (htTree (l + 1) gd.pos.nat) (gd.pos.leafAt (l + 1)) cr) _
      (fun g' r c => (Ret t2 g' callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), TreeT.opR l (some (gd.pos.leafAt l)),
        (0x100000 + 64, 0x100000 + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk t2 304]) ∧
        Cost c (trCycHyb l + msCyc l + PC_NAT * mTop l) (trBl l + mTop l) ∧ LeavesAt g' ADDR_HT_HEAP l r.nds ∧
        (∀ c < htL l, NodeAt g' (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD (gd.pos.leafAt l) []).getD c 0)) ∧
        match r.top with
        | none => g'.getReg .x10 = 0#64
        | some (p, a) => g'.getReg .x10 = 1#64 ∧ PairAt g' ADDR_HT_HEAP (htShape l) p ∧ WDigs g' ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) ∧
        (r.nds.getD pre.lf 0 = pre.nd ∧ ∀ p a, r.top = some (p, a) → accU (skipOK (l + 1)) (l + 1) cr a = true)) from
      fun h hm => ((hrun h hm).inv (treeU_inv seed hl4 _ pre ds (by rw [wt.lf]; exact hxN) _ _ cr)).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hi⟩ _ => ⟨g', hm', hp, hi⟩)
  have hrun := hrun.map (treeRes gd.pos l ctr cr)
  generalize trCycHyb l + msCyc l + PC_NAT * mTop l = T at *
  refine hsrun (s1.trans s2) (HybRun.then_steps_var (M := 150) hrun ?_) (by omega)
  rintro t3' res c ⟨r, ⟨⟨⟨p3, r3, m3⟩, hc, _, hch, htop⟩, hpre, hacc⟩, rfl⟩ _
  rw [v1, ret_hsP (by decide)] at p3
  simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, stk, x2, TreeT.opR, reduceCtorEq, ↓reduceIte, show ADDR_HT_HEAP.toNat = 0x100000 from rfl] at m3
  have l3 := LR.keep l2 r3 (by decide)
  have R3 : RegsPreserved allClob s t3' := R2.trans r3 (fun _ h => h) (by decide)
  have M3 : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x4900, 0x49b8), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
      (0x100000, 0x110000), (MS_STATE, MS_TAB_END), (F - 304, F)] s t3' := fun a ha => by
    rngat ha
    rw [m3 a (by rng; omega), M2 a (by rng; omega)]
  have k3 : ∀ n : Nat, 192 ≤ n → n < 224 → t3'.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n _ _ => fr M3 (by omega) (by rng; omega)
  unfold treeRes
  rcases hq : r.top with _ | ⟨q, a⟩
  · rw [hq] at htop
    obtain ⟨t4, s4, p4, w10, r4, m4⟩ := t3_run (v := 0) p3 (by decide) htop l3.x20
    refine ⟨3, 3, t4, by decide, s4, fun hk4 hc4 _ hcs4 c0 hc0 hb0 => ?_⟩
    have kc4 : Cost ⟨hk4, hc4, 0, 0⟩ (27 * 3) 0 := ⟨by simp; omega, by simp⟩
    refine ⟨R3.trans r4 (fun _ h => h) (by decide), fun a ha => ?_, cost_mono (cost_add (cost_cold (k := 30) (by omega) hb0) (cost_add hc kc4)) (by omega) (by omega), rfl, p4, w10⟩
    simp only [treeR, uMem, List.cons_append, List.nil_append, ADDR_UB] at ha
    rngat ha
    rw [m4, M3 a (by rng; omega)]
  · rw [hq] at htop
    obtain ⟨h1, hpair, hwd⟩ := htop
    obtain ⟨t4, s4, p4, _, r4, m4⟩ := t3_run (v := 1) p3 (by decide) h1 l3.x20
    rw [if_neg (by decide)] at p4
    have l4 := LR.keep l3 r4 (by decide)
    obtain ⟨t5, s5, p5, w1, w10, w11, w12, r5, m5⟩ := t4_run p4 hl hF l4.x2 l4.x20 (((m4 _).trans (k3 _ (by decide) (by decide))).trans wt.node)
    have l5 := LR.keep l4 r5 (by decide)
    have M5 : MemEqOutside [] t3' t5 := fun a _ => (m5 a).trans (m4 a)
    have hp5 : PairAt t5 (BitVec.ofNat 64 0x100000) (htShape l) q := pair_frame (H := 0x100000) hl4 (by omega) hpair M5 (by simp)
    have pt5 : PT t5 F (laySlot gd.pos l) := (wt.pt.frame M3 (by omega) (by rng; omega)).frame M5 (by omega) (by simp)
    obtain ⟨t6, k, hk, s6, p6, pp⟩ := path_run hF hl4 (by decide) (by decide) le_rfl p5 l5.x2 w10 w11 w12 pt5 hp5
    rw [w1, ret_hsP (by decide)] at p6
    have l6 := LR.keep l5 pp.regs (by decide)
    obtain ⟨t7, s7, p7, w7, r7, m7⟩ := t5_run p6 hl l6.x20
    have m6 := pp.mem
    have hmA : ∀ j, mnodeA j = 0x30a0 + 32 * j := fun _ => rfl
    have hpe : laySlot gd.pos l ≤ pEnd gd.pos l := Nat.le_add_right _ _
    have M7 : MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (mnodeA (laySlot gd.pos l), mnodeA (pEnd gd.pos l)), (F + 160, F + 168), (0x1070 + 8 * (l + 1), 0x1070 + 8 * (l + 1) + 8)] t3' t7 :=
      fun a ha => by
        rngat ha
        rw [m7 a (by rng; omega), m6 a (by rng; omega), M5 a (by simp)]
    have ha : authPath l (gd.pos.leafAt l) r.nds q = (pre.nd :: (openPair q (leafRoute l (gd.pos.leafAt l))).1, (openPair q (leafRoute l (gd.pos.leafAt l))).2) := by
      rw [authPath, hsb, ← wt.lf, hpre]
    simp only [hmA] at M7 m6
    refine ⟨3 + 4 + k + 4, 3 + 4 + k + 4, t7, by omega, ((s4.trans s5).trans s6).trans s7, fun hk7 hc7 _ hcs7 c0 hc0 hb0 => ?_⟩
    have kc7 : Cost ⟨hk7, hc7, 0, 0⟩ (27 * (3 + 4 + k + 4)) 0 := ⟨by simp; omega, by simp⟩
    refine ⟨(((R3.trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)).trans pp.regs (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide), fun a ha => ?_,
      cost_mono (cost_add (cost_cold (k := 30) (by omega) hb0) (cost_add hc kc7)) (by omega) (by omega), p7, LR.keep l6 r7 (by decide), ⟨?_, wdigs_frame M7 hwd hLu (by rng; omega), digs_lt hl5 (acc_word hl5 (hacc q a hq))⟩,
      ⟨?_, ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩, ?_, ⟨?_, ?_⟩, fit_both hpair.fit⟩
    · simp only [treeR, uMem, List.cons_append, List.nil_append, ADDR_UB, hmA] at ha
      rngat ha
      rw [M7 a (by rng; omega), M3 a (by rng; omega)]
    · rw [ctr_addr]; exact w7
    · rw [← wt.got.ctr, ctr_addr, fr M7 (by omega) (by rng; omega), fr M3 (by omega) (by rng; omega)]
    · rw [ha, NonceAt, non_addr, fr m7 (by omega) (by rng; omega)]; exact pp.non
    · rw [ha]
      exact w2_frame hl4 M7 (w2_frame hl4 M3 wt.rem (by rng; omega)) (by rng; omega)
    · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
      exact node_frame M7 (hch c hc) (by omega) (by rng; omega)
    · rw [ha, List.getD_cons_succ]
      have hj' : j < nP gd.pos l := hj
      have e : laySlot gd.pos l + j < pEnd gd.pos l := Nat.add_lt_add_left hj' _
      exact node_frame m7 (pp.path j hj) (by rw [hmA]; omega) (by rng; rw [hmA]; omega)
    · rw [hnext hl]; exact pp.pt.frame m7 (by omega) (by rng; omega)
    · exact node_frame (a := 0x100040) M7 (vt_val hpair.left) (by decide) (by rng; omega)
    · exact node_frame (a := 0x100060) M7 (vt_val hpair.right) (by decide) (by rng; omega)

end ShrincsGolfCandidate.S2769.Machine.HtS.TR

end E1HtSignTreeR

section E1HtSignAgain

/-!
# The end of a tree round: word 129 of `ht_sign` and `hs_again`

The program asks the message call of the accepted pair once more and drops the answer. With `mid_run` this gives `TreeRSpec`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The scheme side -/

/-- The repeated call, after a success. -/
def askTop (tr lf l : Nat) : Nat ⊕ (LayerOut × List Nat) → OracleComp HashSpec (Nat ⊕ (LayerOut × List Nat))
  | .inl k => pure (.inl k)
  | .inr x => do
    let _ ← hQuery (wireHWots (l + 1) tr lf 0 x.1.top.1 x.1.top.2)
    pure (.inr x)

/-- The repeated call is the last one of the tree. -/
theorem signTree_again (U : WordFn) (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) : signTreeS (againU U) seed p l ctr pre up ds =
    signTreeS U seed p l ctr pre up ds >>= askTop (htTree (l + 1) p.nat) (p.leafAt (l + 1)) l := by
  simp only [signTreeS, htTreeU, againU, bind_assoc]
  refine bind_congr fun lv => bind_congr fun r => ?_
  rcases r with _ | ⟨q, a⟩
  · simp only [pure_bind, askTop]
  · simp only [pure_bind, bind_assoc, askTop, nodesOf, upCtx, if_true]

/-! ### The program -/

shrincs_block a0 := symRun {} (hsC 129 1) (hsP 129) 60
shrincs_block a1 := symRun {} (CODE_hs_again.take 21) SG_PC_hs_again 60
shrincs_block a2 := symRun {} ((CODE_hs_again.drop 22).take 1) (SG_PC_hs_again + 88#64) 60

/-- The block of the call. -/
theorem a1_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = SG_PC_hs_again) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    ∃ t, ColdSteps s 21 21 t ∧ t.pc = SG_PC_hs_again + 84#64 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      (∀ j < 8, t.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  obtain ⟨a0', a1', _⟩ := ha
  obtain ⟨b0', b1', _⟩ := hb
  simp only [bv_ofNat_add, Nat.reduceAdd] at a0' a1' b0' b1'
  have e8 := shlN (a := l + 1) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or l hl lf hlf
  have ew : TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49 = 4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : l + 1 < 16), Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have hc : CodeAt signImage SG_PC_hs_again (CODE_hs_again.take 21) := by have := CodeAt.sub codeAt_SG_hs_again 0 21 (by decide); simpa using this
  refine ⟨_, symRun_cold_sound a1 hc s hpc ?_ (by decide) (by decide), by simp only [Result.toState_pc, a1.res, E.eval]; decide, rfl, rfl, rfl, rfl, fun j hj => ?_, SymState.regsPreserved rfl s _,
    memOne (by decide) fun x hx => ?_⟩
  · ev [a1.res]
  · rw [ew]
    interval_cases j <;> ev [a1.res, h20, h21, h22, rsh8, rsh12, e8, e12, eh] <;> simp [a0', a1', b0', b1']
  · have k : ∀ n : Nat, 0x1000 ≤ n → n < 0x1040 → x ≠ BitVec.ofNat 64 n := hx
    ev [a1.res, h20, h21, h22, rsh8, rsh12, e8, e12, eh]
    simp [k]

/-- Word 129 and `hs_again`. -/
theorem again_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = hsP 129) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    HybRun s (hQuery (wireHWots (l + 1) tr lf 0 a b)) 1000 (fun t _ c => t.pc = hsP 207 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 1000 1) := by
  have s0 : ColdSteps s 1 1 (a0.res.toState s) := hs_steps_cold 129 1 a0 (by decide) s hpc trivial
  have r0 : RegsPreserved [] s (a0.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ x, (a0.res.toState s).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have p0 : (a0.res.toState s).pc = SG_PC_hs_again := by simp only [Result.toState_pc, a0.res, E.eval]
  generalize a0.res.toState s = s' at *
  have M0 : MemEqOutside [] s s' := fun x _ => m0 x
  obtain ⟨u, s1, p1, v5, v10, v11, v12, hw, r1, m1⟩ := a1_run p0 hl hlf ((r0 _ (by simp)).trans h20) ((r0 _ (by simp)).trans h21) ((r0 _ (by simp)).trans h22)
    (node_frame M0 ha (by decide) (by simp)) (node_frame M0 hb (by decide) (by simp)) ka kb
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_hs_again 21 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots (l + 1) tr lf 0 a b := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide) hw
  have hsafe : SafeHash u := ⟨Or.inl (by rw [v10, v11]; decide), Or.inl (by rw [v12]; decide)⟩
  have hcold_ec : ColdPC u.pc := p1 ▸ (by simpa using coldRangeBool_spec (pc := SG_PC_hs_again + 84#64) (n := 1) (by decide) 0 (by decide))
  refine hsrun (m' := 24 + 21 * 1) (s0.trans s1) ?_ (by decide)
  refine (HybRun.of_hash hf v5 hva hsafe hcold_ec hq).then_steps_var (M := 1) ?_
  rintro _ ans c1 ⟨rfl, _, hc1c, hc1b, _⟩ _
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = SG_PC_hs_again + 88#64 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have s2 := symRun_cold_sound a2 (CodeAt.sub codeAt_SG_hs_again 22 1 (by decide)) z hzp trivial (by decide) (by decide)
  have r3 : RegsPreserved [] z (a2.res.toState z) := SymState.regsPreserved rfl z _
  have m3 : ∀ x, (a2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  refine ⟨1, 1, _, le_rfl, s2, fun hk2 hc2 _ hcs2 c0 hc0 hb0 => ⟨by simp only [Result.toState_pc, a2.res, E.eval]; decide, fun r hr => ?_, fun x hx => ?_, ?_⟩⟩
  · rw [r3 r (by simp), hzr, r1 r hr, r0 r (by simp)]
  · rngat hx
    rw [m3, hwo x (by rng; omega), m1 x (by rng; omega), m0]
  · have hbl : (wireHWots (l + 1) tr lf 0 a b).blocks = 1 := mkQuery_blocks _ _ _
    simp only [Cost, ExecCost.add, hb0, hc1b, hbl, Nat.zero_add, Nat.add_zero] at *
    omega

/-- **One tree of `ht_sign`.** -/
theorem tree_round (hT : HtTreeUSpecHyb) : TreeRSpec := by
  intro s seed t3 gd F l ctr pre up ds hF hl hpc env wt sb h8
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hlu : gd.pos.leafAt (l + 1) < 1024 := lt_of_lt_of_le (pos_nums gd.pos (l := l + 1) (by omega)).1 ((by decide : ∀ k < 4, htN k ≤ 1024) _ (by omega))
  have hLu : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
  obtain ⟨o1, o2, o3⟩ := off_nums (l := l) (by omega)
  obtain ⟨_, _, _, _, h37, _⟩ := pos_nums gd.pos (l := l) (by omega)
  have hmA : ∀ j, mnodeA j = 0x30a0 + 32 * j := fun _ => rfl
  rw [signTree_again]
  have hm := mid_run hT s seed t3 gd F l ctr pre up ds hF hl hpc env wt sb h8
  generalize trCycHyb l + msCyc l + PC_NAT * mTop l = T at *
  refine (HybRun.bind_flat (m₂ := 1000) hm ?_).conseq (by omega) fun _ _ _ h _ => h
  rintro t r c ⟨rt, mt, ct, hr⟩ _
  rcases r with k | ⟨o, d⟩
  · exact hsdone ⟨rt, mt, cost_mono (cost_add ct cost_zero) (by omega) (by omega), hr⟩
  obtain ⟨p1, lr, got, lim, pt, ⟨na, nb⟩, ka, kb⟩ := hr
  have q := (again_run p1 hl hlu lr.x20 lr.x21 lr.x22 na nb ka kb).map fun _ => (.inr (o, d) : Nat ⊕ (LayerOut × List Nat))
  rw [map_eq_bind_pure_comp] at q
  refine q.conseq (by omega) ?_
  rintro u _ c2 ⟨_, ⟨p2, r2, m2, c2'⟩, rfl⟩ _
  refine ⟨rt.trans r2 (fun _ h => h) (by decide), fun a ha => ?_, cost_mono (cost_add ct c2') (by omega) (by omega), p2, LR.keep lr r2 (by decide),
    ⟨?_, wdigs_frame m2 got.wd hLu (by rng; omega), got.lt⟩, ⟨?_, ?_, w2_frame (by omega) m2 lim.rem (by rng; omega), fun c hc => ?_, fun j hj => ?_⟩, pt.frame m2 (by omega) (by rng; omega)⟩
  · rw [m2 a, mt a ha]
    simp only [treeR, uMem, List.cons_append, List.nil_append] at ha
    rngat ha
    omega
  · rw [← got.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
  · rw [← lim.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
  · have := lim.nonce
    rw [NonceAt, non_addr] at this ⊢
    exact (fr m2 (by omega) (by rng; omega)).trans this
  · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
    exact node_frame m2 (lim.chains c hc) (by omega) (by rng; omega)
  · have e : laySlot gd.pos l + j < pEnd gd.pos l := Nat.add_lt_add_left hj _
    exact node_frame m2 (lim.path j hj) (by rw [hmA]; omega) (by rng; rw [hmA]; omega)

end ShrincsGolfCandidate.S2769.Machine.HtS.TR

end E1HtSignAgain
