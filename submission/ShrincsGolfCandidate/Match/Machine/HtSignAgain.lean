import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.HtSignPath

section E1HtSignTreeR

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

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

theorem rest_acc (h : HalfP) (A : Judge) :
    PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (restUP h) :=
  fun _ _ e => by cases e

theorem try_acc (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : ∀ f n j h, PathInv (fun y => ∀ p a, y = some (p, a) → A a = true) (tryP c A b tl tr k f n j h)
  | 0, _, _, _ => fun p a e => by cases e
  | f + 1, n, j, h => by
    rw [tryP]
    refine (Out.all _).bind fun x _ => ?_
    obtain ⟨ok, h⟩ := x
    cases ok
    · exact rest_acc h A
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

theorem treeU_inv (seed : BitVec 128) (l tree opn tr lf cr : Nat) :
    PathInv (fun r => ∀ q a, r.top = some (q, a) →
      accU (skipOK (l + 1)) (l + 1) cr a = true) (htTreeU fullUP seed l tree opn tr lf cr) :=
  (Out.all _).bind fun _ _ => (full_acc _ _ _ _).bind fun _ h => h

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

/-- The block `UB`. -/
theorem t1_run {s : MachineState} {l tr lf cr : Nat} (hpc : s.pc = hsP 88) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h8 : s.getReg .x8 = BitVec.ofNat 64 cr) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1)))
    (hm : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1) + 56)) = BitVec.ofNat 64 (mTop l)) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = hsP 105 ∧ UBAt t l tr lf cr (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1))) ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      MemEqOutside [(0x4900, 0x49b8)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have e8 := shlN (a := l + 1) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or l hl lf hlf
  rw [hR] at h27 hm ⊢
  have q : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56) = BitVec.ofNat 64 n) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have q' : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 n = BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56)) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have ac : accessValid (BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56)) 8 = true := accN0 (by omega) (by omega)
  have hs := hs_steps' 88 17 t1 (by decide) s hpc (by
    ev [t1.res, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh]
    simp [q, q', ac]
    try decide)
  refine ⟨_, hs, by simp only [Result.toState_pc, t1.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · constructor <;> ev [t1.res, ubA, ADDR_UB, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh, hm] <;> simp [SKIP_K]
  · have k : ∀ n : Nat, 0x4900 ≤ n → n < 0x49b8 → a ≠ BitVec.ofNat 64 n := ha
    ev [t1.res, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh, hm]
    simp [k]

theorem fit_both : ∀ {t : Tr} {p : VT × VT}, FitPair t p → InMerkle p.1.val ∧ InMerkle p.2.val
  | .join _ _ _ _, _, h => ⟨fit_val h.1, fit_val h.2⟩
  | .tip _, _, h => h.elim


/-- The extra read on a fresh success has no effect on the selected word. -/
def askTop (tr lf l : Nat) (r : TreeU) : OracleComp HashSpec TreeU :=
  match r.top with
  | none => pure r
  | some (q, _) => do
    let _ ← hQuery (wireHWots (l + 1) tr lf 0 q.1.val q.2.val)
    pure r

theorem tree_again (U : WordFn) (seed : BitVec 128) (l tree opn tr lf cr : Nat) :
    htTreeU (againU U) seed l tree opn tr lf cr =
    htTreeU U seed l tree opn tr lf cr >>= askTop tr lf l := by
  simp only [htTreeU, againU, bind_assoc]
  refine bind_congr fun lv => bind_congr fun r => ?_
  rcases r with _ | ⟨q, a⟩
  · simp only [pure_bind, askTop]
  · simp only [pure_bind, bind_assoc, askTop, upCtx, if_true]

shrincs_block a0 := symRun {} (hsC 129 1) (hsP 129) 60
shrincs_block a1 := symRun {} (CODE_hs_again.take 21) SG_PC_hs_again 60
shrincs_block a2 := symRun {} ((CODE_hs_again.drop 22).take 1) (SG_PC_hs_again + 88#64) 60

/-- The block of the call. -/
theorem a1_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = SG_PC_hs_again) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    ∃ t, Steps signImage s 21 21 t ∧ t.pc = SG_PC_hs_again + 84#64 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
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
  refine ⟨_, symRun_sound a1 hc s hpc ?_, by simp only [Result.toState_pc, a1.res, E.eval]; decide, rfl, rfl, rfl, rfl, fun j hj => ?_, SymState.regsPreserved rfl s _,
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
    SimRun signImage s (hQuery (wireHWots (l + 1) tr lf 0 a b)) 24 (fun t _ c => t.pc = hsP 207 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 24 1) := by
  have s0 : Steps signImage s 1 1 (a0.res.toState s) := hs_steps 129 1 a0 (by decide) s hpc (by simp [Result.obligs, a0.res, Oblig.all])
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
  refine srun (m := 2) (s0.trans s1) ?_ le_rfl
  refine (SimRun.of_hash hf v5 hva hq).then_steps_var (M := 1) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = SG_PC_hs_again + 88#64 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have s2 := symRun_sound a2 (CodeAt.sub codeAt_SG_hs_again 22 1 (by decide)) z hzp (by simp [Result.obligs, a2.res, Oblig.all])
  have r3 : RegsPreserved [] z (a2.res.toState z) := SymState.regsPreserved rfl z _
  have m3 : ∀ x, (a2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  refine ⟨1, 1, _, le_rfl, s2, by simp only [Result.toState_pc, a2.res, E.eval]; decide, fun r hr => ?_, fun x hx => ?_, ?_⟩
  · rw [r3 r (by simp), hzr, r1 r hr, r0 r (by simp)]
  · rngat hx
    rw [m3, hwo x (by rng; omega), m1 x (by rng; omega), m0]
  · have : (wireHWots (l + 1) tr lf 0 a b).blocks = 1 := mkQuery_blocks _ _ _
    simp only [Cost, ExecCost.add, this]; omega



/-- Frame slots prepared on a miss before entering the joint search. -/
structure Target (s : MachineState) (F l : Nat) (p : HTPos) : Prop where
  tree : s.getMem (BitVec.ofNat 64 (F+192)) = BitVec.ofNat 64 (htTree l p.nat)
  leaf : s.getMem (BitVec.ofNat 64 (F+200)) = BitVec.ofNat 64 (p.leafAt l)
  row : s.getMem (BitVec.ofNat 64 (F+216)) = BitVec.ofNat 64 (RODATA_LO + 128*l)

def freshCode : List (BitVec 32) := [
  0xfffa0513#32, 0x0c013583#32, 0x00100637#32, 0x0c813703#32, 0xfff00693#32,
  0x0d813783#32, 0x00ffe837#32, 0x7f080813#32, 0x00200293#32, 0x26550463#32,
  0x00050463#32, 0x28080813#32, 0xf45fe0ef#32, 0x00050293#32, 0x000a0513#32,
  0x00028463#32, 0x0100006f#32]

abbrev FreshImage := CodeAt signImage (hsP 105) freshCode
abbrev fc (i n : Nat) := (freshCode.drop (i-105)).take n
shrincs_block args := symRun {} (fc 105 10) (hsP 105) 60
shrincs_block test0 := symRun {} (fc 115 1) (hsP 115) 60
shrincs_block add1 := symRun {} (fc 116 1) (hsP 116) 60
shrincs_block add2 := symRun {} (CODE_hs_pad.take 3) SG_PC_hs_pad 60
shrincs_block callT := symRun {} (fc 117 1) (hsP 117) 60
shrincs_block testRet := symRun {} (fc 118 3) (hsP 118) 60
shrincs_block good := symRun {} (fc 121 1) (hsP 121) 60
shrincs_block t5 := symRun {} (hsC 125 4) (hsP 125) 60

theorem t5_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 125) (hl : l < 3) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 129 ∧ t.getMem (BitVec.ofNat 64 (0x1070 + 8 * (l + 1))) = 0#64 ∧ RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x1070 + 8 * (l + 1), 0x1070 + 8 * (l + 1) + 8)] s t := by
  have e3 := shlN (a := l + 1) (k := 3) (by decide) (by omega)
  have a0 : (l + 1) * 2 ^ 3 + 4096 + 112 = 0x1070 + 8 * (l + 1) := by omega
  have a1 : (l + 1) * 2 ^ 3 + 4208 = 0x1070 + 8 * (l + 1) := by omega
  refine ⟨_, hs_steps 125 4 t5 (by decide) s hpc ?_, by simp only [Result.toState_pc, t5.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [t5.res, h20, sh3, e3, a0, a1]
  · exact accN0 (by omega) (by omega)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]
theorem keepLR {s t : MachineState} {F l i H : Nat} {p : HTPos} {c : List Reg} (h : LR s F l i H p) (hr : RegsPreserved c s t) (hc : ∀ r ∈ [Reg.x2, .x20, .x21, .x22, .x23, .x25, .x27], r ∉ c) :
    LR t F l i H p :=
  ⟨(hr _ (hc _ (by decide))).trans h.x2, (hr _ (hc _ (by decide))).trans h.x20, (hr _ (hc _ (by decide))).trans h.x21, (hr _ (hc _ (by decide))).trans h.x22, (hr _ (hc _ (by decide))).trans h.x23,
    (hr _ (hc _ (by decide))).trans h.x25, (hr _ (hc _ (by decide))).trans h.x27⟩

section
variable (img : FreshImage)
include img

theorem fs (i n : Nat) {r : Result} (h : symRun {} (fc i n) (hsP i) 60 = some r)
    (lo : 105 ≤ i) (hi : i+n ≤ 122) (s : MachineState) (hp : s.pc = hsP i) (ho : r.obligs s) :
    Steps signImage s r.steps r.cycles (r.toState s) := by
  have hc := CodeAt.sub img (i-105) n (by change _ ≤ 17; omega)
  rw [show hsP 105 + BitVec.ofNat 64 (4*(i-105)) = hsP i by
    unfold hsP; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at hc
  exact symRun_sound h hc s hp ho

def cl : List Reg := [.x1,.x5,.x6,.x10,.x11,.x12,.x13,.x14,.x15,.x16]

theorem table {s : MachineState} {l : Nat} (hl : l < 3)
    (hp : s.pc = if l = 2 then SG_PC_hs_pad else hsP 115)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x16 : s.getReg .x16 = BitVec.ofNat 64 RO_MS) :
    ∃ t k, k ≤ 3 ∧ Steps signImage s k k t ∧ t.pc = hsP 117 ∧
      t.getReg .x16 = BitVec.ofNat 64 (RO_MS + 8*msOffset l) ∧ RegsPreserved [.x16] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  by_cases h : l = 2
  · subst l
    rw [if_pos rfl] at hp
    have hc : CodeAt signImage SG_PC_hs_pad (CODE_hs_pad.take 3) :=
      CodeAt.sub codeAt_SG_hs_pad 0 3 (by decide)
    exact ⟨_,3,le_rfl,symRun_sound add2 hc s hp trivial,rfl,rfl,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  rw [if_neg h] at hp
  have st := fs img 115 1 test0 (by decide) (by decide) s hp trivial
  have p : (test0.res.toState s).pc = if l = 0 then hsP 117 else hsP 116 := by
    interval_cases l <;> ev [test0.res,x10] <;> decide
  have r : RegsPreserved [] s (test0.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ a, (test0.res.toState s).getMem a = s.getMem a := fun _ => rfl
  generalize test0.res.toState s = u at *
  split_ifs at p with h0
  · subst l
    exact ⟨u,1,by decide,st,p,(r _ (by decide)).trans x16,r.mono (by decide),m⟩
  obtain rfl : l = 1 := by omega
  refine ⟨_,2,by decide,st.trans (fs img 116 1 add1 (by decide) (by decide) u p trivial),rfl,?_,
    r.trans (SymState.regsPreserved (clob := [.x16]) rfl u _) (by decide) (by decide),m⟩
  ev [add1.res,r _ (by decide : Reg.x16 ∉ []),x16]
  rfl

theorem t2_run {s : MachineState} {F l tree lf : Nat} {m : Word} (hpc : s.pc = hsP 105) (hl : l < 3) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) (g1 : s.getMem (BitVec.ofNat 64 (F + 192)) = BitVec.ofNat 64 tree) (g2 : s.getMem (BitVec.ofNat 64 (F + 200)) = BitVec.ofNat 64 lf)
    (g3 : s.getMem (BitVec.ofNat 64 (F + 216)) = m) :
    ∃ t k, k ≤ 14 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_ht_tree ∧ t.getReg .x1 = hsP 118 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = ADDR_HT_HEAP ∧
      t.getReg .x13 = -1 ∧ t.getReg .x14 = BitVec.ofNat 64 lf ∧ t.getReg .x15 = m ∧ t.getReg .x16 = BitVec.ofNat 64 (RO_MS + 8 * msOffset l) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨n1, n2, n3⟩ := hF.num
  have n4 := hF.f8

  have st := fs img 105 10 args (by decide) (by decide) s hpc (by
    ev [args.res,h2]
    exact ⟨accN0 (by omega) (by omega),accN0 (by omega) (by omega),accN0 (by omega) (by omega)⟩)
  have x10 : (args.res.toState s).getReg .x10 = BitVec.ofNat 64 l := by
    interval_cases l <;> ev [args.res,h20] <;> decide
  have p : (args.res.toState s).pc = if l = 2 then SG_PC_hs_pad else hsP 115 := by
    interval_cases l <;> ev [args.res,h20] <;> decide
  have ra : RegsPreserved cl s (args.res.toState s) := SymState.regsPreserved rfl _ _
  obtain ⟨u,k,hk,z,pu,x16,r,m⟩ := table img hl p x10 rfl
  have call := fs img 117 1 callT (by decide) (by decide) u pu trivial
  have rb : RegsPreserved [.x1] u (callT.res.toState u) := SymState.regsPreserved rfl _ _
  have rc : RegsPreserved [.x1,.x16] (args.res.toState s) (callT.res.toState u) :=
    r.trans rb (by decide) (by decide)
  refine ⟨_,10+k+1, by omega,(st.trans z).trans call,rfl,rfl,(rc _ (by decide)).trans x10,?_,
    rc _ (by decide),rc _ (by decide),?_,?_,(rb _ (by decide)).trans x16,
    ra.trans rc (by decide) (by decide),m⟩
  all_goals rw [rc _ (by decide)]; ev [args.res,h2,g1,g2,g3]

/-- Did the search fail? -/
theorem t3_run {s : MachineState} {v l : Nat} (hpc : s.pc = hsP 118) (hv : v < 2) (h10 : s.getReg .x10 = BitVec.ofNat 64 v) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = (if v = 0 then hsP 122 else hsP 121) ∧ t.getReg .x10 = BitVec.ofNat 64 (l + 1) ∧ RegsPreserved [.x5, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, fs img 118 3 testRet (by decide) (by decide) s hpc (by simp [Result.obligs, testRet.res, Oblig.all]), ?_, by ev [testRet.res, h20], SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, testRet.res, E.eval, BinOp.eval, CmpOp.eval, h10]
  interval_cases v <;> decide

def finishR (l : Nat) := [(0x1000,0x1060),(0x1070+8*(l+1),0x1070+8*(l+1)+8)]

def Returned (t : MachineState) (l cr : Nat) (r : TreeU) : Prop :=
  match r.top with
  | none => t.pc = hsP 122 ∧ t.getReg .x10 = BitVec.ofNat 64 (l+1)
  | some (q,a) => t.pc = hsP 207 ∧ ActiveAt t l r.active ∧ PairAt t ADDR_HT_HEAP (htShape l) q ∧
    WDigs t ((decodeHWotsTarget (l+1) cr a).getD []) (htL (l+1)) ∧
    WotsOK (l+1) ((decodeHWotsTarget (l+1) cr a).getD []) ∧
    t.getMem (BitVec.ofNat 64 (0x1070+8*(l+1))) = 0#64

theorem finish {s : MachineState} {l F H cr : Nat} {p : HTPos} {r : TreeU}
    (hl : l < 3) (hp : s.pc = hsP 118) (lr : LR s F (l+1) (l+1) H p)
    (act : ActiveAt s l r.active)
    (ok : ∀ q a, r.top = some (q,a) → accU (skipOK (l+1)) (l+1) cr a = true)
    (top : match r.top with
      | none => s.getReg .x10 = 0#64
      | some (q,a) => s.getReg .x10 = 1#64 ∧ PairAt s ADDR_HT_HEAP (htShape l) q ∧
        WDigs s ((decodeHWotsTarget (l+1) cr a).getD []) (htL (l+1))) :
    SimRun signImage s (askTop (htTree (l+1) p.nat) (p.leafAt (l+1)) l r) 32
      (fun t v c => RegsPreserved callerClob s t ∧ MemEqOutside (finishR l) s t ∧
        Cost c 32 1 ∧ Returned t l cr v) := by
  unfold askTop Returned
  rcases hq : r.top with _ | ⟨q,a⟩
  · rw [hq] at top
    obtain ⟨u,st,pc,x10,regs,mem⟩ := t3_run img (v := 0) hp (by decide) top lr.x20
    refine sdone st ⟨regs.mono (by decide),fun b _ => mem b,by unfold Cost; decide,?_⟩ (by decide)
    rw [hq]
    exact ⟨pc,x10⟩
  rw [hq] at top
  obtain ⟨one,pair,wd⟩ := top
  obtain ⟨u,st,pc,_,regs,mem⟩ := t3_run img (v := 1) hp (by decide) one lr.x20
  rw [if_neg (by decide)] at pc
  have j := fs img 121 1 good (by decide) (by decide) u pc trivial
  have rj : RegsPreserved [] u (good.res.toState u) := SymState.regsPreserved rfl _ _
  have pj : (good.res.toState u).pc = hsP 125 := rfl
  have mj : ∀ b, (good.res.toState u).getMem b = s.getMem b := mem
  generalize good.res.toState u = v at *
  obtain ⟨w,z,pcw,ctr,rw',mw⟩ := t5_run pj hl ((rj _ (by decide)).trans ((regs _ (by decide)).trans lr.x20))
  have R : RegsPreserved [.x5,.x6,.x10] s w :=
    (regs.trans rj (c := [.x5,.x10]) (by decide) (by decide)).trans rw' (by decide) (by decide)
  have L := keepLR lr R (by decide)
  have M : MemEqOutside (finishR l) s w := fun b hb => (mw b (fun x hx => hb x (List.mem_cons_of_mem _ hx))).trans (mj b)
  obtain ⟨ka,kb⟩ := fit_both pair.fit
  have hlf := (pos_nums p (l := l+1) (by omega)).1
  have hlu : p.leafAt (l+1) < 1024 := lt_of_lt_of_le hlf (by interval_cases l <;> decide)
  unfold finishR at M
  have run := (again_run pcw hl hlu L.x20 L.x21 L.x22
    (node_frame (a := 0x100040) M (vt_val pair.left) (by decide) (by rng; omega))
    (node_frame (a := 0x100060) M (vt_val pair.right) (by decide) (by rng; omega)) ka kb).map (fun _ => r)
  rw [map_eq_bind_pure_comp] at run
  refine srun (m := 24) ((st.trans j).trans z) (run.conseq le_rfl ?_) (by decide)
  rintro t _ c ⟨_,⟨pt,rt,mt,ct⟩,rfl⟩ _
  have Mt : MemEqOutside (finishR l) s t := fun b hb =>
    (mt b (fun x hx => hb x (by simp only [List.mem_singleton] at hx; subst x; exact List.mem_cons_self ..))).trans (M b hb)
  refine ⟨R.trans rt (by decide) (by decide),Mt,cost_pre ct,?_⟩
  rw [hq]
  obtain ⟨lo,hi,_⟩ := TreeT.Live.bounds hl
  have hH : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
  unfold finishR at Mt
  exact ⟨pt,TreeT.Live.preserve hl act (fun b _ _ => Mt b (by rng; omega)),
    pair_frame (H := 0x100000) (by omega) (by omega) pair Mt (by rng; omega),
    wdigs_frame Mt wd (by interval_cases l <;> decide) (by rng; omega),
    acc_word (by omega) (ok q a hq),(fr mt (by omega) (by rng; omega)).trans ctr⟩

def freshR (l F : Nat) : List (Nat × Nat) :=
  finishR l ++ uMem ++ [(0x1600,0x1780),(0x3600,0x38d0),(0x4000,0x41a0),(0x5c00,0x5f28),
    (0x70000,0x87400),(activeBase l,activeBase (l+1)),(0x100000,0x110000),(MS_STATE,RETRY_END),(F-304,F)]

/-- A fresh joint search for the child and its parent's word, including the winning re-read.
The child trace remains live for the later opening. -/
theorem tree_round (hT : HtTreeUSpec) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {t3 : Scheme.Top} {F l H cr : Nat} (hF : Fr F) (hl : l < 3) (hpc : s.pc = hsP 88)
    (env : Env s seed t3 gd) (lr : LR s F (l+1) (l+1) H gd.pos) (wt : Target s F l gd.pos)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 cr) (hcr : cr < htCarryT (l+1)) :
    SimRun signImage s (htTreeU (againU fullUP) seed l (htTree l gd.pos.nat) (gd.pos.leafAt l)
        (htTree (l+1) gd.pos.nat) (gd.pos.leafAt (l+1)) cr)
      (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l) + 80)
      (fun t r c => RegsPreserved allClob s t ∧ MemEqOutside (freshR l F) s t ∧
        Cost c (trCyc l + msCyc l + PC * mTop l + 80) (trBl l + mTop l + 1) ∧ Returned t l cr r) := by
  have hl4 : l < 4 := by omega
  have hl5 : l + 1 < 4 := by omega
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have hB : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨hlfN, _, _, hus, h37, _, _, hnext, _, _⟩ := pos_nums gd.pos hl4
  obtain ⟨hlfU, _⟩ := pos_nums gd.pos hl5
  have hN : ∀ k < 4, htN k ≤ 1024 := by decide
  have hE : MS_TAB_END = 0xdd3000 := rfl
  have hlu : gd.pos.leafAt (l + 1) < 1024 := lt_of_lt_of_le hlfU (hN _ hl5)
  have eM : ∀ k < 4, (BitVec.ofNat 64 (RODATA_LO + 128 * k)).toNat = RODATA_LO + 128 * k := fun k hk => bv_ofNat_toNat_of_lt (by omega)
  have ht := (ms_room.1 l (by omega)).1
  have eT : (BitVec.ofNat 64 (RO_MS + 8 * msOffset l)).toNat = RO_MS + 8 * msOffset l := bv_ofNat_toNat_of_lt (by omega)
  have hcap := (metaV hl5 (meta_of_ro env.ro hl5)).cap
  rw [if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add] at hcap
  obtain ⟨t1, s1, p1, ub, r1, m1⟩ := t1_run hpc hl hlu lr.x20 lr.x21 lr.x22 h8 lr.x27 hcap
  have k1 : ∀ n : Nat, 192 ≤ n → n < 224 → t1.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n _ _ => fr m1 (by omega) (by rng; omega)
  have l1 := keepLR lr r1 (by decide)
  obtain ⟨t2, k, hk, s2, p2, v1, v10, v11, v12, v13, v14, v15, v16, r2, m2⟩ := t2_run img p1 hl hF l1.x2 l1.x20 ((k1 _ (by decide) (by decide)).trans wt.tree)
    ((k1 _ (by decide) (by decide)).trans wt.leaf) ((k1 _ (by decide) (by decide)).trans wt.row)
  have M2 : MemEqOutside [(0x4900, 0x49b8)] s t2 := fun a ha => (m2 a).trans (m1 a ha)
  have e2 := env.frame M2 (by rng; unfold Free; simp only; omega)
  have l2 := keepLR l1 r2 (by decide)
  have R2 : RegsPreserved allClob s t2 := r1.trans r2 (by decide) (by decide)
  have x2 : (t2.getReg .x2).toNat = F := by rw [l2.x2, bv_ofNat_toNat_of_lt (by omega)]
  have ub2 : UBAt t2 l (htTree (l + 1) gd.pos.nat) (gd.pos.leafAt (l + 1)) cr (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1))) :=
    ⟨(m2 _).trans ub.hdr, (m2 _).trans ub.tree, (m2 _).trans ub.z0, (m2 _).trans ub.z1, (m2 _).trans ub.carry, (m2 _).trans ub.row, (m2 _).trans ub.offers, (m2 _).trans ub.refused,
      (m2 _).trans ub.state⟩
  have hrun := hT t2 seed l (htTree l gd.pos.nat) _ _ cr (gd.pos.leafAt l) _ _ _ p2 hl (tree_lt _ _) (tree_lt _ _) hlfU hcr ub2
    ⟨meta_of_ro e2.ro hl5, by rw [eM _ hl5]; omega, by rw [x2, eM _ hl5]; omega, by rw [eM _ hl5]; omega, e2.dp _ hl5⟩
    (meta_of_ro e2.ro hl4) (by rw [eM _ hl4]; omega) (by rw [x2, eM _ hl4]; omega) (by rw [eM _ hl4]; omega)
    (e2.ms l (by omega)) (by rw [eT]; omega) (by rw [x2, eT]; omega) (by rw [eT]; omega) e2.seed
    hlfN (by unfold StackMS; rw [x2]; omega) v10 v11 v12 v13 v14 v15 v16
  rw [tree_again]
  generalize trCyc l + msCyc l + PC * mTop l = T at *
  refine srun (s1.trans s2) (SimRun.bind_flat (m₂ := 32) (hrun.inv (treeU_inv seed l _ _ _ _ cr)) ?_) (by omega)
  rintro t r c ⟨⟨⟨p3,r3,m3⟩,hc,act,top⟩,ok⟩ _
  rw [v1,ret_hsP (by decide)] at p3
  have l3 := keepLR l2 r3 (by decide)
  refine (finish img hl p3 l3 act ok top).conseq le_rfl ?_
  rintro u v d ⟨r4,m4,hd,post⟩ _
  refine ⟨(R2.trans r3 (c := allClob) (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide),
    fun b hb => ?_,cost_mono (cost_pre (cost_add hc hd)) (by omega) le_rfl,post⟩
  have ti : tip0 l ≤ 1024 := by interval_cases l <;> decide
  simp only [freshR,finishR,uMem,List.cons_append,List.nil_append,ADDR_UB,stk,x2,
    show ADDR_HT_HEAP.toNat = 0x100000 from rfl] at m3 m4 hb
  rngat hb
  rw [m4 b (by rng; omega),m3 b (by rng; omega),M2 b (by rng; omega)]

end

/-! ### Hybrid VM (`ColdSteps` + `TopRun`) lift -/

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

private theorem topRun_inv {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (hr : TopRun g ideal m P) (hq : PathInv Q ideal) :
    TopRun g ideal m (fun t a c => P t a c ∧ Q a) :=
  fun h0 hm0 => (hr h0 hm0).inv hq |>.conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hqa⟩ _ => ⟨g', hm', hp, hqa⟩

/-- Cold `UB` setup (`hsP 88..104`). -/
theorem t1_run_cold {s : MachineState} {l tr lf cr : Nat} (hpc : s.pc = hsP 88) (hl : l < 3) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h8 : s.getReg .x8 = BitVec.ofNat 64 cr)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1)))
    (hm : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1) + 56)) = BitVec.ofNat 64 (mTop l)) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = hsP 105 ∧ UBAt t l tr lf cr (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1))) ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ MemEqOutside [(0x4900, 0x49b8)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have e8 := shlN (a := l + 1) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or l hl lf hlf
  rw [hR] at h27 hm ⊢
  have q : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56) = BitVec.ofNat 64 n) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have q' : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 n = BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56)) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have ac : safeAccessValid (BitVec.ofNat 64 (16775792 + 128 * (l + 1) + 56)) 8 = true := accN0_safe_hi (by omega) (by unfold VM_HI; omega) (by omega)
  have hs := hs_steps'_cold 88 17 t1 (by decide) s hpc (by
    simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, t1.res, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh]
    simp [q, q', ac]
    try decide)
  refine ⟨_, hs, by simp only [Result.toState_pc, t1.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · constructor <;> ev [t1.res, ubA, ADDR_UB, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh, hm] <;> simp [SKIP_K]
  · have k : ∀ n : Nat, 0x4900 ≤ n → n < 0x49b8 → a ≠ BitVec.ofNat 64 n := ha
    ev [t1.res, h20, h21, h22, h27, h8, rsh8, rsh12, e8, e12, eh, hm]
    simp [k]

/-- Cold `hs_again` setup block. -/
theorem a1_run_cold {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = SG_PC_hs_again) (hl : l < 3) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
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
  · simp only [Result.obligsSafe, a1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
  · rw [ew]
    interval_cases j <;> ev [a1.res, h20, h21, h22, rsh8, rsh12, e8, e12, eh] <;> simp [a0', a1', b0', b1']
  · have k : ∀ n : Nat, 0x1000 ≤ n → n < 0x1040 → x ≠ BitVec.ofNat 64 n := hx
    ev [a1.res, h20, h21, h22, rsh8, rsh12, e8, e12, eh]
    simp [k]

/-- Word 129 and `hs_again` (`TopRun`, `≤ 507` host steps, `Cost c 507 1`). -/
theorem again_run_top {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = hsP 129) (hl : l < 3) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    TopRun s (hQuery (wireHWots (l + 1) tr lf 0 a b)) 507 (fun t _ c => t.pc = hsP 207 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 507 1) := by
  have s0 : ColdSteps s 1 1 (a0.res.toState s) := hs_steps_cold 129 1 a0 (by decide) s hpc (by simp [Result.obligsSafe, a0.res, Oblig.allSafe])
  have r0 : RegsPreserved [] s (a0.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ x, (a0.res.toState s).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have p0 : (a0.res.toState s).pc = SG_PC_hs_again := by simp only [Result.toState_pc, a0.res, E.eval]
  generalize a0.res.toState s = s' at *
  have M0 : MemEqOutside [] s s' := fun x _ => m0 x
  obtain ⟨u, s1, p1, v5, v10, v11, v12, hw, r1, m1⟩ := a1_run_cold p0 hl hlf ((r0 _ (by simp)).trans h20) ((r0 _ (by simp)).trans h21) ((r0 _ (by simp)).trans h22)
    (node_frame M0 ha (by decide) (by simp)) (node_frame M0 hb (by decide) (by simp)) ka kb
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_hs_again 21 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsh : SafeHash u := by simp [SafeHash, v10, v11, v12]; decide
  have hcold : ColdPC u.pc := by rw [p1]; unfold ColdPC; decide
  have hq : hashInput u = wireHWots (l + 1) tr lf 0 a b := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide) hw
  have hblocks : (wireHWots (l + 1) tr lf 0 a b).blocks = 1 := mkQuery_blocks _ _ _
  have hhash := (TopRun.of_hash hf v5 hva hsh hcold hq).then_steps_var (M := 1) (Q := fun t _ c =>
    t.pc = hsP 207 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
    MemEqOutside [(0x1000, 0x1060)] s t ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 45 ∧ c.blocks = 1) ?_
  · refine (TopRun.steps_then (s0.trans s1) hhash).conseq (by decide) ?_
    rintro t _ c ⟨c0, c1, _, hc0c, hc0b, _, ⟨pt, rt, mt, hc1c, hc1b⟩, _, rfl⟩ _
    exact ⟨pt, rt, mt, by simp only [Cost, ExecCost.add, hc0b, hc1b, Nat.zero_add] at *; omega⟩
  · rintro _ ans c1 ⟨rfl, _, hc1c, hc1b, _⟩ _
    have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
      have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
      apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
    have hzp : (writeHash u ans).pc = SG_PC_hs_again + 88#64 := by rw [writeHash_pc, p1]; decide
    have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
    generalize writeHash u ans = z at *
    have s2 := symRun_cold_sound a2 (CodeAt.sub codeAt_SG_hs_again 22 1 (by decide)) z hzp (by simp [Result.obligsSafe, a2.res, Oblig.allSafe]) (by decide) (by decide)
    have r3 : RegsPreserved [] z (a2.res.toState z) := SymState.regsPreserved rfl z _
    have m3 : ∀ x, (a2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
    refine ⟨1, 1, _, le_rfl, s2, fun _ _ _ hcle => ⟨by simp only [Result.toState_pc, a2.res, E.eval]; decide, fun r hr => ?_, fun x hx => ?_, ?_, ?_⟩⟩
    · rw [r3 r (by simp), hzr, r1 r hr, r0 r (by simp)]
    · rngat hx
      rw [m3, hwo x (by rng; omega), m1 x (by rng; omega), m0]
    · simp only [ExecCost.add, hc1b, hblocks, Nat.add_zero] at *; omega
    · simp only [ExecCost.add, hc1b, hblocks, Nat.add_zero]

theorem t5_run_cold {s : MachineState} {l : Nat} (hpc : s.pc = hsP 125) (hl : l < 3) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = hsP 129 ∧ t.getMem (BitVec.ofNat 64 (0x1070 + 8 * (l + 1))) = 0#64 ∧ RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x1070 + 8 * (l + 1), 0x1070 + 8 * (l + 1) + 8)] s t := by
  have e3 := shlN (a := l + 1) (k := 3) (by decide) (by omega)
  have a0 : (l + 1) * 2 ^ 3 + 4096 + 112 = 0x1070 + 8 * (l + 1) := by omega
  have a1 : (l + 1) * 2 ^ 3 + 4208 = 0x1070 + 8 * (l + 1) := by omega
  refine ⟨_, hs_steps_cold 125 4 t5 (by decide) s hpc ?_, by simp only [Result.toState_pc, t5.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  · simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, t5.res, h20, sh3, e3, a0, a1]
    exact accN0_safe_lo (by omega) (by unfold VM_LO; omega)
  all_goals ev [t5.res, h20, sh3, e3, a0, a1]
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

section
variable (img : FreshImage)
include img

theorem fs_cold (i n : Nat) {r : Result} (h : symRun {} (fc i n) (hsP i) 60 = some r)
    (lo : 105 ≤ i) (hi : i+n ≤ 122) (s : MachineState) (hp : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (fc i n) (hsP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (hsP i) (fc i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) := by
  have hc := CodeAt.sub img (i-105) n (by change _ ≤ 17; omega)
  rw [show hsP 105 + BitVec.ofNat 64 (4*(i-105)) = hsP i by
    unfold hsP; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at hc
  exact symRun_cold_sound h hc s hp ho hcs hcold

theorem table_cold {s : MachineState} {l : Nat} (hl : l < 3)
    (hp : s.pc = if l = 2 then SG_PC_hs_pad else hsP 115)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x16 : s.getReg .x16 = BitVec.ofNat 64 RO_MS) :
    ∃ t k, k ≤ 3 ∧ ColdSteps s k k t ∧ t.pc = hsP 117 ∧
      t.getReg .x16 = BitVec.ofNat 64 (RO_MS + 8*msOffset l) ∧ RegsPreserved [.x16] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  by_cases h : l = 2
  · subst l
    rw [if_pos rfl] at hp
    have hc : CodeAt signImage SG_PC_hs_pad (CODE_hs_pad.take 3) :=
      CodeAt.sub codeAt_SG_hs_pad 0 3 (by decide)
    exact ⟨_,3,le_rfl,symRun_cold_sound add2 hc s hp trivial (by decide) (by decide),rfl,rfl,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  rw [if_neg h] at hp
  have st := fs_cold img 115 1 test0 (by decide) (by decide) s hp trivial
  have p : (test0.res.toState s).pc = if l = 0 then hsP 117 else hsP 116 := by
    interval_cases l <;> ev [test0.res,x10] <;> decide
  have r : RegsPreserved [] s (test0.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ a, (test0.res.toState s).getMem a = s.getMem a := fun _ => rfl
  generalize test0.res.toState s = u at *
  split_ifs at p with h0
  · subst l
    exact ⟨u,1,by decide,st,p,(r _ (by decide)).trans x16,r.mono (by decide),m⟩
  obtain rfl : l = 1 := by omega
  refine ⟨_,2,by decide,st.trans (fs_cold img 116 1 add1 (by decide) (by decide) u p trivial),rfl,?_,
    r.trans (SymState.regsPreserved (clob := [.x16]) rfl u _) (by decide) (by decide),m⟩
  ev [add1.res,r _ (by decide : Reg.x16 ∉ []),x16]
  rfl

theorem t2_run_cold {s : MachineState} {F l tree lf : Nat} {m : Word} (hpc : s.pc = hsP 105) (hl : l < 3) (hF : Fr F) (hFlo : VM_HI ≤ F)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (g1 : s.getMem (BitVec.ofNat 64 (F + 192)) = BitVec.ofNat 64 tree) (g2 : s.getMem (BitVec.ofNat 64 (F + 200)) = BitVec.ofNat 64 lf)
    (g3 : s.getMem (BitVec.ofNat 64 (F + 216)) = m) :
    ∃ t k, k ≤ 14 ∧ ColdSteps s k k t ∧ t.pc = SG_PC_ht_tree ∧ t.getReg .x1 = hsP 118 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = ADDR_HT_HEAP ∧
      t.getReg .x13 = -1 ∧ t.getReg .x14 = BitVec.ofNat 64 lf ∧ t.getReg .x15 = m ∧ t.getReg .x16 = BitVec.ofNat 64 (RO_MS + 8 * msOffset l) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨n1, n2, n3⟩ := hF.num
  have n4 := hF.f8
  have st := fs_cold img 105 10 args (by decide) (by decide) s hpc (by
    simp only [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
      bv_ofNat_add, BitVec.add_zero, and_true, args.res, h2]
    exact ⟨accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_hi (by omega) (by omega) (by omega)⟩)
  have x10 : (args.res.toState s).getReg .x10 = BitVec.ofNat 64 l := by
    interval_cases l <;> ev [args.res,h20] <;> decide
  have p : (args.res.toState s).pc = if l = 2 then SG_PC_hs_pad else hsP 115 := by
    interval_cases l <;> ev [args.res,h20] <;> decide
  have ra : RegsPreserved cl s (args.res.toState s) := SymState.regsPreserved rfl _ _
  obtain ⟨u,k,hk,z,pu,x16,r,m⟩ := table_cold img hl p x10 rfl
  have call := fs_cold img 117 1 callT (by decide) (by decide) u pu trivial
  have rb : RegsPreserved [.x1] u (callT.res.toState u) := SymState.regsPreserved rfl _ _
  have rc : RegsPreserved [.x1,.x16] (args.res.toState s) (callT.res.toState u) :=
    r.trans rb (by decide) (by decide)
  refine ⟨_,10+k+1, by omega,(st.trans z).trans call,rfl,rfl,(rc _ (by decide)).trans x10,?_,
    rc _ (by decide),rc _ (by decide),?_,?_,(rb _ (by decide)).trans x16,
    ra.trans rc (by decide) (by decide),m⟩
  all_goals rw [rc _ (by decide)]; ev [args.res,h2,g1,g2,g3]

theorem t3_run_cold {s : MachineState} {v l : Nat} (hpc : s.pc = hsP 118) (hv : v < 2) (h10 : s.getReg .x10 = BitVec.ofNat 64 v) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1)) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if v = 0 then hsP 122 else hsP 121) ∧ t.getReg .x10 = BitVec.ofNat 64 (l + 1) ∧ RegsPreserved [.x5, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, fs_cold img 118 3 testRet (by decide) (by decide) s hpc (by simp [Result.obligsSafe, testRet.res, Oblig.allSafe]), ?_, by ev [testRet.res, h20], SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, testRet.res, E.eval, BinOp.eval, CmpOp.eval, h10]
  interval_cases v <;> decide

theorem finish_top {s : MachineState} {l F H cr : Nat} {p : HTPos} {r : TreeU}
    (hl : l < 3) (hp : s.pc = hsP 118) (lr : LR s F (l+1) (l+1) H p)
    (act : ActiveAt s l r.active)
    (ok : ∀ q a, r.top = some (q,a) → accU (skipOK (l+1)) (l+1) cr a = true)
    (top : match r.top with
      | none => s.getReg .x10 = 0#64
      | some (q,a) => s.getReg .x10 = 1#64 ∧ PairAt s ADDR_HT_HEAP (htShape l) q ∧
        WDigs s ((decodeHWotsTarget (l+1) cr a).getD []) (htL (l+1))) :
    TopRun s (askTop (htTree (l+1) p.nat) (p.leafAt (l+1)) l r) 675
      (fun t v c => RegsPreserved callerClob s t ∧ MemEqOutside (finishR l) s t ∧
        Cost c 675 1 ∧ Returned t l cr v) := by
  unfold askTop Returned
  rcases hq : r.top with _ | ⟨q,a⟩
  · rw [hq] at top
    obtain ⟨u,st,pc,x10,regs,mem⟩ := t3_run_cold img (v := 0) hp (by decide) top lr.x20
    refine (TopRun.of_cold_steps_val st r).conseq (by decide) ?_
    rintro _ _ c ⟨rfl, rfl, _, hc, hb, _⟩ _
    refine ⟨regs.mono (by decide), fun b _ => mem b, ⟨by rw [hb]; omega, by omega⟩, ?_⟩
    rw [hq]; exact ⟨pc, x10⟩
  rw [hq] at top
  obtain ⟨one,pair,wd⟩ := top
  obtain ⟨u,st,pc,_,regs,mem⟩ := t3_run_cold img (v := 1) hp (by decide) one lr.x20
  rw [if_neg (by decide)] at pc
  have j : ColdSteps u 1 1 (good.res.toState u) := fs_cold img 121 1 good (by decide) (by decide) u pc trivial
  have rj : RegsPreserved [] u (good.res.toState u) := SymState.regsPreserved rfl _ _
  have pj : (good.res.toState u).pc = hsP 125 := rfl
  have mj : ∀ b, (good.res.toState u).getMem b = s.getMem b := mem
  generalize good.res.toState u = v at *
  obtain ⟨w,z,pcw,ctr,rw',mw⟩ := t5_run_cold pj hl ((rj _ (by decide)).trans ((regs _ (by decide)).trans lr.x20))
  have R : RegsPreserved [.x5,.x6,.x10] s w :=
    (regs.trans rj (c := [.x5,.x10]) (by decide) (by decide)).trans rw' (by decide) (by decide)
  have L := keepLR lr R (by decide)
  have M : MemEqOutside (finishR l) s w := fun b hb => (mw b (fun x hx => hb x (List.mem_cons_of_mem _ hx))).trans (mj b)
  obtain ⟨ka,kb⟩ := fit_both pair.fit
  have hlf := (pos_nums p (l := l+1) (by omega)).1
  have hlu : p.leafAt (l+1) < 1024 := lt_of_lt_of_le hlf (by interval_cases l <;> decide)
  unfold finishR at M
  have run := (again_run_top pcw hl hlu L.x20 L.x21 L.x22
    (node_frame (a := 0x100040) M (vt_val pair.left) (by decide) (by rng; omega))
    (node_frame (a := 0x100060) M (vt_val pair.right) (by decide) (by rng; omega)) ka kb).map (fun _ => r)
  rw [map_eq_bind_pure_comp] at run
  refine (TopRun.steps_then ((st.trans j).trans z) run).conseq (by decide) ?_
  rintro t _ c ⟨c0, c1, _, hc0c, hc0b, _, ⟨_, ⟨pt, rt, mt, ct⟩, rfl⟩, _, rfl⟩ _
  have Mt : MemEqOutside (finishR l) s t := fun b hb =>
    (mt b (fun x hx => hb x (by simp only [List.mem_singleton] at hx; subst x; exact List.mem_cons_self ..))).trans (M b hb)
  refine ⟨R.trans rt (by decide) (by decide), Mt, ?_, ?_⟩
  · simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at ct ⊢; exact ⟨by omega, ct.2⟩
  · rw [hq]
    obtain ⟨lo,hi,_⟩ := TreeT.Live.bounds hl
    have hH : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
    unfold finishR at Mt
    exact ⟨pt,TreeT.Live.preserve hl act (fun b _ _ => Mt b (by rng; omega)),
      pair_frame (H := 0x100000) (by omega) (by omega) pair Mt (by rng; omega),
      wdigs_frame Mt wd (by interval_cases l <;> decide) (by rng; omega),
      acc_word (by omega) (ok q a hq),(fr mt (by omega) (by rng; omega)).trans ctr⟩

/-- Parameterized `TopRun` counterpart of `HtTreeUSpec` (safe stack `VM_HI + 304 ≤ sp`). -/
def HtTreeUSpecHyb (trS trK : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (opn : Nat) (m mu tab : Word),
    s.pc = SG_PC_ht_tree → l < 3 → tree < 2 ^ 64 →
    tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    opn < htN l → StackMS s 304 → VM_HI + 304 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP → s.getReg .x13 = (-1) →
    s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    TopRun s (htTreeU fullUP seed l tree opn tr lf cr) (trS l) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (activeBase l, activeBase (l + 1)),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 304]) ∧
      Cost c (trK l) (trBl l + mTop l) ∧ ActiveAt t l r.active ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-- Hybrid `TopRun` lift of `tree_round` (fresh joint search + winning re-read). -/
theorem tree_round_top {trS trK : Nat → Nat} (hT : HtTreeUSpecHyb trS trK)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest}
    {t3 : Scheme.Top} {F l H cr : Nat} (hF : Fr F) (hFlo : VM_HI + 304 ≤ F) (hl : l < 3) (hpc : s.pc = hsP 88)
    (env : Env s seed t3 gd) (lr : LR s F (l+1) (l+1) H gd.pos) (wt : Target s F l gd.pos)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 cr) (hcr : cr < htCarryT (l+1)) :
    TopRun s (htTreeU (againU fullUP) seed l (htTree l gd.pos.nat) (gd.pos.leafAt l)
        (htTree (l+1) gd.pos.nat) (gd.pos.leafAt (l+1)) cr)
      (trS l + 1326)
      (fun t r c => RegsPreserved allClob s t ∧ MemEqOutside (freshR l F) s t ∧
        Cost c (trK l + 1326) (trBl l + mTop l + 1) ∧ Returned t l cr r) := by
  have hl4 : l < 4 := by omega
  have hl5 : l + 1 < 4 := by omega
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have hB : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨hlfN, _, _, hus, h37, _, _, hnext, _, _⟩ := pos_nums gd.pos hl4
  obtain ⟨hlfU, _⟩ := pos_nums gd.pos hl5
  have hN : ∀ k < 4, htN k ≤ 1024 := by decide
  have hE : MS_TAB_END = 0xdd3000 := rfl
  have hlu : gd.pos.leafAt (l + 1) < 1024 := lt_of_lt_of_le hlfU (hN _ hl5)
  have eM : ∀ k < 4, (BitVec.ofNat 64 (RODATA_LO + 128 * k)).toNat = RODATA_LO + 128 * k := fun k hk => bv_ofNat_toNat_of_lt (by omega)
  have ht := (ms_room.1 l (by omega)).1
  have eT : (BitVec.ofNat 64 (RO_MS + 8 * msOffset l)).toNat = RO_MS + 8 * msOffset l := bv_ofNat_toNat_of_lt (by omega)
  have hcap := (metaV hl5 (meta_of_ro env.ro hl5)).cap
  rw [if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add] at hcap
  obtain ⟨t1, s1, p1, ub, r1, m1⟩ := t1_run_cold hpc hl hlu lr.x20 lr.x21 lr.x22 h8 lr.x27 hcap
  have k1 : ∀ n : Nat, 192 ≤ n → n < 224 → t1.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n _ _ => fr m1 (by omega) (by rng; omega)
  have l1 := keepLR lr r1 (by decide)
  obtain ⟨t2, k, hk, s2, p2, v1, v10, v11, v12, v13, v14, v15, v16, r2, m2⟩ := t2_run_cold img p1 hl hF (by omega) l1.x2 l1.x20 ((k1 _ (by decide) (by decide)).trans wt.tree)
    ((k1 _ (by decide) (by decide)).trans wt.leaf) ((k1 _ (by decide) (by decide)).trans wt.row)
  have M2 : MemEqOutside [(0x4900, 0x49b8)] s t2 := fun a ha => (m2 a).trans (m1 a ha)
  have e2 := env.frame M2 (by rng; unfold Free; simp only; omega)
  have l2 := keepLR l1 r2 (by decide)
  have R2 : RegsPreserved allClob s t2 := r1.trans r2 (by decide) (by decide)
  have x2 : (t2.getReg .x2).toNat = F := by rw [l2.x2, bv_ofNat_toNat_of_lt (by omega)]
  have ub2 : UBAt t2 l (htTree (l + 1) gd.pos.nat) (gd.pos.leafAt (l + 1)) cr (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1))) :=
    ⟨(m2 _).trans ub.hdr, (m2 _).trans ub.tree, (m2 _).trans ub.z0, (m2 _).trans ub.z1, (m2 _).trans ub.carry, (m2 _).trans ub.row, (m2 _).trans ub.offers, (m2 _).trans ub.refused,
      (m2 _).trans ub.state⟩
  have hrun := hT t2 seed l (htTree l gd.pos.nat) _ _ cr (gd.pos.leafAt l) _ _ _ p2 hl (tree_lt _ _) (tree_lt _ _) hlfU hcr ub2
    ⟨meta_of_ro e2.ro hl5, by rw [eM _ hl5]; omega, by rw [x2, eM _ hl5]; omega, by rw [eM _ hl5]; omega, e2.dp _ hl5⟩
    (meta_of_ro e2.ro hl4) (by rw [eM _ hl4]; omega) (by rw [x2, eM _ hl4]; omega) (by rw [eM _ hl4]; omega)
    (e2.ms l (by omega)) (by rw [eT]; omega) (by rw [x2, eT]; omega) (by rw [eT]; omega) e2.seed
    hlfN (by unfold StackMS; rw [x2]; omega) (by rw [x2]; exact hFlo) v10 v11 v12 v13 v14 v15 v16
  rw [tree_again]
  have hmid := (topRun_inv hrun (treeU_inv seed l _ _ _ _ cr)).bind_flat (m₂ := 675) (Q := fun u v c =>
    RegsPreserved allClob s u ∧ MemEqOutside (freshR l F) s u ∧
    Cost c (trK l + 675) (trBl l + mTop l + 1) ∧ Returned u l cr v) fun t r c1 ⟨⟨⟨p3, r3, m3⟩, hc, act, top⟩, ok⟩ _ => by
    rw [v1, ret_hsP (by decide)] at p3
    have l3 := keepLR l2 r3 (by decide)
    refine (finish_top img hl p3 l3 act ok top).conseq le_rfl ?_
    rintro u v d ⟨r4, m4, hd, post⟩ _
    refine ⟨(R2.trans r3 (c := allClob) (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide),
      fun b hb => ?_, cost_mono (cost_add hc hd) (by omega) le_rfl, post⟩
    have ti : tip0 l ≤ 1024 := by interval_cases l <;> decide
    simp only [freshR, finishR, uMem, List.cons_append, List.nil_append, ADDR_UB, stk, x2,
      show ADDR_HT_HEAP.toNat = 0x100000 from rfl] at m3 m4 hb
    rngat hb
    rw [m4 b (by rng; omega), m3 b (by rng; omega), M2 b (by rng; omega)]
  refine (TopRun.steps_then (s1.trans s2) hmid).conseq (by omega) ?_
  rintro u v c ⟨c0, c1, _, hc0c, hc0b, _, ⟨h1, h2, hc1, h4⟩, _, rfl⟩ _
  refine ⟨h1, h2, ?_, h4⟩
  simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at hc1 ⊢
  exact ⟨by omega, hc1.2⟩

end

end Hyb

end ShrincsGolfCandidate.S2769.Machine.HtS.TR
end E1HtSignTreeR
