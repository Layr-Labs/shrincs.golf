import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.SgCache
import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.UOne

section E1HtSignRest

/-! # `SparseHtSignSpecHyb` from the hybrid parts of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

/-- `ht_sign` under the Hybrid VM, using the sparse layer-3 cache. -/
def SparseHtSignSpecHyb : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (s0 : Pre) (d0 : List Nat) (msg : Node × Node),
    s.pc = SG_PC_ht_sign → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed → TopTreeAt s t3 → SparseCacheAt s t3 →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackMS s 528 → VM_HI + 528 ≤ (s.getReg .x2).toNat → (s.getReg .x2).toNat ≤ RO_MS →
    s0.lf = gd.pos.leafAt 0 ^^^ 1 → InLeaf 0 s0.nd → NodeAt s ADDR_AUTH0 s0.nd → CoefAt s 0x6400#64 s0.coefs → WDigs s d0 (htL 0) →
    (∀ c, d0.getD c 0 < htW 0) → NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 → InMerkle msg.1 → InMerkle msg.2 →
    HybRun s (signLayers60S (againU fullUP) seed t3 gd.pos s0 d0 msg) (HS_CYC + HS_BL) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20, 0x1a40),
        (slotA 47, slotA 133), (mnodeA gd.pos.uLog, mnodeA 37), (0x4000, 0x41a0), (0x5c00, 0x6328), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 0xb8), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), stk s 528] ∧
      Cost c HS_CYC HS_BL ∧
      match r with
      | .inl k => k < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 k
      | .inr os => t.getReg .x10 = -1 ∧ os.length = 4 ∧ ∀ l < 4, LayerInMem t gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩))

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Hybrid run & cold-step helpers -/

theorem accSf0 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 2 ^ 24) (hsf : a < VM_LO ∨ VM_HI ≤ a) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold MEMORY_BYTES; exact hhi) hsf

theorem hs_cold_all : ∀ i < CODE_ht_sign.length, ColdPC (hsP i) :=
  coldRangeBool_spec (by decide +kernel)

theorem hs_steps_cold (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (hsC i n) (hsP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin)
    (by have hlen : (hsC i n).length = n := by simp only [hsC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by rw [hsP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]; exact hs_cold_all (i + j) (by omega))
    s hpc ho hcs

theorem hs_steps_cold' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe { noAlias := true } (hsC i n) (hsP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_ht_sign i n hin)
    (by have hlen : (hsC i n).length = n := by simp only [hsC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by rw [hsP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]; exact hs_cold_all (i + j) (by omega))
    s hpc ho hcs

theorem hsrun {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : ColdSteps s k cyc t)
    (hr : HybRun t ideal m (fun u a c => ∀ c0 : ExecCost, c0.steps ≤ 29 * k → c0.cycles ≤ 30 * k → c0.blocks = 0 → c0.calls = 0 → Q u a (c0.add c)))
    (hm : 29 * k + m ≤ m') : HybRun s ideal m' Q :=
  (HybRun.steps_then hs hr).conseq hm fun _ _ _ ⟨c0, c', h1, h2, h3, h4, hq, _, hc⟩ _ => hc ▸ hq c0 h1 h2 h3 h4

theorem hsbind {s : MachineState} {α β : Type} {f : OracleComp HashSpec α} {g : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : HybRun s f m₁ P) (h₂ : ∀ t a c₁, P t a c₁ → HybRun t (g a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) (hm : m₁ + m₂ ≤ m) :
    HybRun s (f >>= g) m Q :=
  (HybRun.bind_flat h₁ fun t a c h _ => h₂ t a c h).conseq hm fun _ _ _ h _ => h

theorem hsdone {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : ColdSteps s k cyc t)
    (hq : ∀ c : ExecCost, c.steps ≤ 29 * k → c.cycles ≤ 30 * k → c.blocks = 0 → c.calls = 0 → Q t v c)
    (hm : 29 * k ≤ m) : HybRun s (pure v) m Q :=
  (HybRun.of_cold_steps_val hs v).conseq hm fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => h1 ▸ h2 ▸ hq _ h3 h4 h5 h6

theorem hyb_inv {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {I : α → Prop}
    (hr : HybRun s ideal m P) (hi : PathInv I ideal) : HybRun s ideal m (fun t a c => P t a c ∧ I a) :=
  fun h hm => ((hr h hm).inv hi).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hia⟩ _ => ⟨g', hm', hp, hia⟩

/-! ### Ranges -/

/-- First path slot of the layers from `l` on. -/
def lay4 (p : HTPos) (l : Nat) : Nat := if l < 4 then laySlot p l else 37

/-- What is written while layer `l` waits and after that: nothing of the finished layers. -/
def wL (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070 + 8 * l, 0x1090), (0x10a0 + 16 * l, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20 + 8 * l, 0x1a40),
    (slotA (1 + htChainOff l), slotA 133), (mnodeA (lay4 p l), mnodeA 37),
    (0x4000, 0x41a0), (0x5c00, 0x6328), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 0xb8), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), (F - 304, F), (F + 152, F + 224)]

theorem lay_nums (p : HTPos) {l : Nat} (hl : l < 4) : lay4 p l = laySlot p l ∧ lay4 p (l + 1) = pEnd p l ∧ laySlot p l ≤ pEnd p l ∧ pEnd p l ≤ 37 := by
  obtain ⟨_, _, _, _, h5, _, _, h8, h9, _⟩ := pos_nums p hl
  refine ⟨if_pos hl, ?_, Nat.le_add_right _ _, h5⟩
  rw [lay4]
  split_ifs with h
  · exact h8 (by omega)
  · exact (h9 (by omega)).symm

/-- Numbers for the range proofs of layer `l`. -/
theorem rgn (p : HTPos) {l : Nat} (hl : l < 4) : mnodeA (lay4 p l) = mnodeA (laySlot p l) ∧ mnodeA (lay4 p (l + 1)) = mnodeA (pEnd p l) ∧ mnodeA (pEnd p l) ≤ 0x3540 ∧
    0x30a0 ≤ mnodeA (laySlot p l) ∧ mnodeA (laySlot p l) ≤ mnodeA (pEnd p l) ∧ slotA 133 = 0x30a0 ∧ mnodeA 37 = 0x3540 ∧ MS_STATE = 0x110000 ∧ MS_TAB_END = 0xdd3000 ∧ ADDR_UB = 0x4900 := by
  obtain ⟨l1, l2, l3, l4⟩ := lay_nums p hl
  refine ⟨by rw [l1], by rw [l2], ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> unfold mnodeA <;> omega

theorem wL_free (p : HTPos) {l F : Nat} (hl : l < 4) (hF : Fr F) : ∀ rng ∈ wL p l F, Free rng := by
  obtain ⟨g1, g2, g3⟩ := off_nums hl
  obtain ⟨n1, n2, n3⟩ := hF.num
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p hl
  rw [wL]; rng; unfold Free; simp only; omega

/-- `rs` lies in `wL p l F`. -/
def In (p : HTPos) (l F : Nat) (rs : List (Nat × Nat)) : Prop := ∀ a : Word, (∀ rng ∈ wL p l F, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ rs, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat

section
variable {p : HTPos} {l F : Nat}

theorem in_next (hl : l < 4) : In p l F (wL p (l + 1) F) := by
  intro a ha
  obtain ⟨o1, o2, o3⟩ := off_nums hl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p hl
  unfold wL at ha ⊢; rngat ha; omega
theorem in_sib0 (hl : l < 4) : In p l F (sibR l F) := by
  intro a ha; unfold wL at ha; unfold sibR; rngat ha; omega
theorem in_sib (hl : l < 3) : In p l F (sibR (l + 1) F) := by
  intro a ha; unfold wL at ha; unfold sibR; rngat ha; omega
theorem in_sib0r : In p 0 F (sib0R F) := by
  intro a ha; unfold wL at ha; unfold sib0R; rngat ha; omega
theorem in_ag0 : In p 0 F ag0R := by
  intro a ha; unfold wL at ha; unfold ag0R; rngat ha; omega
theorem in_tree (hl : l < 3) : In p l F (treeR p l F) := by
  intro a ha
  obtain ⟨o1, o2, o3⟩ := off_nums (show l < 4 by omega)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p (show l < 4 by omega)
  unfold wL at ha; unfold treeR uMem; simp only [List.cons_append, List.nil_append]; rngat ha; omega
theorem in_keep (hl : l ≤ 4) : In p l F (keepR F) := by
  intro a ha; unfold wL at ha; unfold keepR; rngat ha; omega
theorem in_top : In p 3 F (topR p F) := by
  intro a ha
  obtain ⟨q1, _⟩ := rgn p (show 3 < 4 by decide)
  unfold wL at ha; unfold topR; rngat ha; omega

/-! ### Frames -/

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

/-- Coefficients at a fixed place. -/
theorem coef_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s (BitVec.ofNat 64 a) cs) (ha : a < 2 ^ 32)
    (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 808 ≤ rng.1) : CoefAt t (BitVec.ofNat 64 a) cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · rw [← BitVec.ofNat_add]; exact node_frame hm (by rw [BitVec.ofNat_add]; exact h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, ofN (by omega)]; omega

theorem lim_frame {s t : MachineState} {o : LayerOut} (hF : Fr F) (hl : l < 4) (h : LayerInMem s p l o) (hm : MemEqOutside (wL p (l + 1) F) s t) : LayerInMem t p l o := by
  obtain ⟨hlo, hhi, _⟩ := hF.num
  obtain ⟨o1, o2, o3⟩ := off_nums hl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p hl
  unfold wL at hm
  refine ⟨?_, ?_, w2_frame hl hm h.rem (by rng; omega), fun c hc => ?_, fun j hj => ?_⟩
  · rw [← h.ctr, ctr_addr]; exact fr hm (by omega) (by rng; omega)
  · have := h.nonce
    rw [NonceAt, non_addr] at this ⊢
    exact (fr hm (by omega) (by rng; omega)).trans this
  · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
    exact node_frame hm (h.chains c hc) (by omega) (by rng; omega)
  · have hj' : j < nP p l := hj
    have e : mnodeA (laySlot p l + j) + 32 ≤ mnodeA (pEnd p l) ∧ mnodeA (laySlot p l) ≤ mnodeA (laySlot p l + j) := by unfold mnodeA pEnd; omega
    exact node_frame hm (h.path j hj) (by omega) (by rng; omega)

/-- A waiting layer, while the sibling leaf of the next one is computed. -/
theorem Wait.sib {s t : MachineState} {ctr : Nat} {pre : Pre} {ds : List Nat} (hF : Fr F) (hl : l < 3) (h : Wait s p F l ctr pre ds) (hm : MemEqOutside (sibR (l + 1) F) s t) :
    Wait t p F l ctr pre ds := by
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hL : htL l ≤ 22 := by interval_cases l <;> decide
  unfold sibR at hm
  have k : ∀ n : Nat, 192 ≤ n → n < 224 → t.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n _ _ => fr hm (by omega) (by rng; omega)
  refine ⟨⟨?_, wdigs_frame hm h.got.wd hL (by rng; omega), h.got.lt⟩, h.lf, h.mer, node_frame (a := 0x1360) hm h.nd (by decide) (by rng; omega),
    fun h3 => coef_frame (a := 0x6000) hm (h.co h3) (by decide) (by rng; omega), w2_frame (by omega) hm h.rem (by rng; omega), h.pt.frame hm (by omega) (by rng; omega),
    (k _ (by decide) (by decide)).trans h.tree, (k _ (by decide) (by decide)).trans h.leaf, (k _ (by decide) (by decide)).trans h.node, (k _ (by decide) (by decide)).trans h.row⟩
  rw [← h.got.ctr, ctr_addr]; exact fr hm (by omega) (by rng; omega)

theorem Sib.frame {rs : List (Nat × Nat)} {s t : MachineState} {up : Pre} (hF : Fr F) (hl : l < 4) (h : Sib s p F l up) (hm : MemEqOutside rs s t) (hr : LR t F l l (topH l) p)
    (h1 : ∀ rng ∈ rs, rng.2 ≤ F + 168 ∨ F + 192 ≤ rng.1) (h2 : ∀ rng ∈ rs, rng.2 ≤ 0x6400 ∨ 0x6728 ≤ rng.1)
    (h3 : ∀ rng ∈ rs, rng.2 ≤ 0x10a0 + 16 * l ∨ 0x10a0 + 16 * l + 16 ≤ rng.1) : Sib t p F l up := by
  obtain ⟨hlo, hhi, _⟩ := hF.num
  exact ⟨hr, h.lf, h.mer, node_frame hm h.nd (by omega) fun r hr => by have := h1 r hr; omega, fun h' => coef_frame (a := 0x6400) hm (h.co h') (by decide) h2, w2_frame hl hm h.rem h3⟩

/-! ### Hybrid specs for the parts of `ht_sign` -/

def EntrySpecHyb : Prop := ∀ (s : MachineState) (F d : Nat) (msg : Node × Node), Fr F → VM_HI + 304 ≤ F → s.pc = SG_PC_ht_sign → s.getReg .x2 = BitVec.ofNat 64 (F + 224) → d ≤ 6 →
  s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d → NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
  ∃ t, ColdSteps s 28 28 t ∧ t.pc = hsP 28 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ FM t F msg ∧ PT t F d ∧
    RegsPreserved [.x2, .x5, .x6, .x20] s t ∧ MemEqOutside [(F, F + 168)] s t

def ExitSpecHyb : Prop := ∀ (s0 s : MachineState) (F : Nat), Fr F → VM_HI + 304 ≤ F → s.pc = hsP 243 → s0.getReg .x2 = BitVec.ofNat 64 (F + 224) → s.getReg .x2 = BitVec.ofNat 64 F → Sv s0 s F →
  RegsPreserved (.x2 :: allClob) s0 s →
  ∃ t, ColdSteps s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a

def KeepSpecHyb : Prop := ∀ (s : MachineState) (p : HTPos) (F l ctr : Nat) (up : Pre) (ds : List Nat), Fr F → VM_HI + 304 ≤ F → l < 4 → s.pc = hsP 207 → Sib s p F l up → Got s l ctr ds → PT s F (laySlot p l) →
  ∃ t k, k ≤ 500 ∧ ColdSteps s k k t ∧ t.pc = (if l < 3 then hsP 28 else hsP 231) ∧ LR t F l (l + 1) (topH l) p ∧ Wait t p F l ctr up ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside (keepR F) s t

def SibSpecHyb : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l : Nat), Fr F → VM_HI + 304 ≤ F → 0 < l → l < 4 → s.pc = hsP 28 → s.getReg .x2 = BitVec.ofNat 64 F →
  s.getReg .x20 = BitVec.ofNat 64 l → Env s seed t3 gd →
  HybRun s (sibM seed t3 gd.pos l) 320000 (fun t up c => t.pc = (if l = 0 then hsP 130 else hsP 88) ∧ Sib t gd.pos F l up ∧ t.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up.nd).2 ∧
    (l = 3 → up.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0) ∧ RegsPreserved allClob s t ∧ MemEqOutside (sibR l F) s t ∧ Cost c 320000 (sibBl l))

def Sib0SpecHyb : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (up : Pre), Fr F → VM_HI + 304 ≤ F → s.pc = hsP 28 →
  s.getReg .x2 = BitVec.ofNat 64 F → s.getReg .x20 = BitVec.ofNat 64 0 → Env s seed t3 gd → up.lf = gd.pos.leafAt 0 ^^^ 1 → InLeaf 0 up.nd → NodeAt s ADDR_AUTH0 up.nd →
  CoefAt s 0x6400#64 up.coefs →
  HybRun s (pure ()) 22000 (fun t _ c => Cost c 22000 0 ∧ t.pc = hsP 130 ∧ Sib t gd.pos F 0 up ∧ t.getReg .x8 = BitVec.ofNat 64 (auth0Strip 0 up.nd).2 ∧
    RegsPreserved allClob s t ∧ MemEqOutside (sib0R F) s t)

def Ag0SpecHyb : Prop := ∀ (s : MachineState) (gd : GoodDigest) (msg : Node × Node) (F : Nat) (up : Pre) (ds : List Nat), Fr F → VM_HI + 304 ≤ F → s.pc = hsP 130 →
  FM s F msg → InMerkle msg.1 → InMerkle msg.2 → Sib s gd.pos F 0 up → WDigs s ds (htL 0) → (∀ c, ds.getD c 0 < htW 0) →
  HybRun s (againS0 gd.pos msg) 1000 (fun t _ c => t.pc = hsP 207 ∧ LR t F 0 0 (topH 0) gd.pos ∧ Got t 0 0 ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside ag0R s t ∧ Cost c 1000 1)

def TreeRSpecHyb : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l ctr : Nat) (pre up : Pre) (ds : List Nat), Fr F → VM_HI + 304 ≤ F → l < 3 → s.pc = hsP 88 →
  Env s seed t3 gd → Wait s gd.pos F l ctr pre ds → Sib s gd.pos F (l + 1) up → s.getReg .x8 = BitVec.ofNat 64 (auth0Strip (l + 1) up.nd).2 →
  HybRun s (signTreeS (againU fullUP) seed gd.pos l ctr pre up ds) (trCyc l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + 7500 + (trBl l + mTop l + 1)) (fun t r c =>
    RegsPreserved allClob s t ∧ MemEqOutside (treeR gd.pos l F) s t ∧ Cost c (trCyc l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + 7500) (trBl l + mTop l + 1) ∧
    match r with
    | .inl k => k = l + 1 ∧ t.pc = hsP 243 ∧ t.getReg .x10 = BitVec.ofNat 64 k
    | .inr (o, d) => t.pc = hsP 207 ∧ LR t F (l + 1) (l + 1) (topH (l + 1)) gd.pos ∧ Got t (l + 1) 0 d ∧ LayerInMem t gd.pos l o ∧ PT t F (laySlot gd.pos (l + 1)))

def SparseTopSpecHyb : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (pre : Pre) (ds : List Nat), Fr F → VM_HI + 304 ≤ F → SparseCacheAt s t3 → s.pc = hsP 231 → Env s seed t3 gd →
  LR s F 3 4 (topH 3) gd.pos → Wait s gd.pos F 3 0 pre ds → pre.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 →
  HybRun s (signTopM seed t3 gd.pos ds) 90000 (fun t o c => t.pc = hsP 243 ∧ t.getReg .x10 = -1 ∧ LayerInMem t gd.pos 3 o ∧
    RegsPreserved allClob s t ∧ MemEqOutside (topR gd.pos F) s t ∧ Cost c 90000 154)

/-! ### The layers from a waiting one on -/

/-- Own host cycles/steps while `n` trees are left (Hybrid VM). -/
def cyRHyb : Nat → Nat | 0 => 90000 | n + 1 => (trCyc (2 - n) + msCyc (2 - n) + MS_CB_EXTRA + PC_NAT * mTop (2 - n)) + 345000 + cyRHyb n
def blR : Nat → Nat | 0 => 154 | n + 1 => sibBl (3 - n) + (trBl (2 - n) + mTop (2 - n) + 1) + blR n

/-- The limits of `SparseHtSignSpecHyb` fit strictly inside `HS_CYC` and `HS_BL`! -/
theorem limitsHyb : 840 + 22000 + 1000 + 15000 + cyRHyb 3 + 510 ≤ HS_CYC ∧ 1 + blR 3 ≤ HS_BL := by decide +kernel

abbrev oD : LayerOut := ⟨0, 0, [], [], (0, 0)⟩

def AllPostHyb (s : MachineState) (p : HTPos) (l F n : Nat) (t : MachineState) (r : Nat ⊕ List LayerOut) (c : ExecCost) : Prop :=
  t.pc = hsP 243 ∧ RegsPreserved allClob s t ∧ MemEqOutside (wL p l F) s t ∧ Cost c (cyRHyb n) (blR n) ∧
  match r with
  | .inl k => k < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 k
  | .inr os => t.getReg .x10 = -1 ∧ os.length = n + 1 ∧ ∀ j < n + 1, LayerInMem t p (l + j) (os.getD j oD)
end

theorem cache_frame {p : HTPos} {l F : Nat} {s t : MachineState} {t3 : Scheme.Top}
    (h : SparseCacheAt s t3) (lo : 0xfcfb00 + 304 ≤ F) (m : MemEqOutside (wL p l F) s t) :
    SparseCacheAt t t3 := by
  apply h.frame
  intro a ha
  apply m
  unfold wL
  have q6 : slotA 133 = 0x30a0 := rfl
  have q7 : mnodeA 37 = 0x3540 := rfl
  have q9 : MS_TAB_END = 0xdd3000 := rfl
  have q10 : ADDR_UB = 0x4900 := rfl
  rng
  omega

theorem rest_run_hyb (hS : SibSpecHyb) (hT : TreeRSpecHyb) (hK : KeepSpecHyb) (hO : SparseTopSpecHyb) {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F : Nat} (hF : Fr F) (hFvm : VM_HI + 304 ≤ F) :
    ∀ (n l ctr : Nat) (pre : Pre) (ds : List Nat) (s : MachineState), l + n = 3 → (l = 3 → ctr = 0) → s.pc = (if l < 3 then hsP 28 else hsP 231) → Env s seed t3 gd → SparseCacheAt s t3 →
      LR s F l (l + 1) (topH l) gd.pos → Wait s gd.pos F l ctr pre ds → (l = 3 → pre.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0) →
      HybRun s (signRestS (againU fullUP) seed t3 gd.pos n l ctr pre ds) (cyRHyb n + blR n) (AllPostHyb s gd.pos l F n) := by
  have lo : 0xfcfb00 + 304 ≤ F := by unfold VM_HI at hFvm; omega
  intro n
  induction n with
  | zero =>
    intro l ctr pre ds s hn hc hpc henv cache hr hw ht
    obtain rfl : l = 3 := by omega
    obtain rfl := hc rfl
    rw [signRestS]
    refine hsbind (m₂ := 0) (hO s seed t3 gd F pre ds hF hFvm cache hpc henv hr hw (ht rfl)) ?_ (by decide)
    rintro t o c ⟨p1, v10, lm, r1, m1, k1⟩
    refine hsdone (PSteps.refl _) (fun c0 _ hc0c hc0b _ => ⟨p1, r1, m1.mono in_top, cost_mono (cost_add k1 (⟨by omega, by omega⟩ : Cost c0 0 0)) (by decide) (by decide), v10, rfl, fun j hj => ?_⟩) le_rfl
    obtain rfl : j = 0 := by omega
    exact lm
  | succ n ih =>
    intro l ctr pre ds s hn _ hpc henv cache hr hw _
    have hl : l < 3 := by omega
    have e2 : 2 - n = l := by omega
    have e3 : 3 - n = l + 1 := by omega
    obtain ⟨hlo, hhi, hh⟩ := hF.num
    obtain ⟨o1, o2, o3⟩ := off_nums (show l < 4 by omega)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos (show l < 4 by omega)
    rw [if_pos hl] at hpc
    rw [signRestS, cyRHyb, blR, e2, e3]
    unfold AllPostHyb
    rw [cyRHyb, blR, e2, e3]
    generalize hA : trCyc l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l = A
    generalize hB : trBl l + mTop l + 1 = B
    refine hsbind (m₂ := A + 7500 + B + 14500 + (cyRHyb n + blR n)) (hS s seed t3 gd F (l + 1) hF hFvm (by omega) (by omega) hpc hr.x2 hr.x20 henv) ?_ (by omega)
    rintro t1 up c1 ⟨p1, sb1, v8, tp1, r1, m1, k1⟩
    rw [if_neg (by omega)] at p1
    have M1 := m1.mono (in_sib (p := gd.pos) hl)
    have E1 := henv.frame M1 (wL_free gd.pos (by omega) hF)
    have hT1 := hT t1 seed t3 gd F l ctr pre up ds hF hFvm hl p1 E1 (hw.sib hF hl m1) sb1 v8
    rw [hA, hB] at hT1
    refine hsbind (m₂ := 14500 + (cyRHyb n + blR n)) hT1 ?_ (by omega)
    rintro t2 res c2 ⟨r2, m2, k2, hres⟩
    have M2 := m2.mono (in_tree (p := gd.pos) hl)
    cases res with
    | inl k =>
      obtain ⟨rfl, p2, v10⟩ := hres
      exact hsdone (PSteps.refl _) (fun c0 _ hc0c hc0b _ => ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), M1.trans M2,
        cost_mono (cost_add k1 (cost_add k2 (⟨by omega, by omega⟩ : Cost c0 0 0))) (by clear * -; omega) (by clear * -; omega), by omega, v10⟩) (by omega)
    | inr x =>
      obtain ⟨o, d⟩ := x
      obtain ⟨p2, lr2, got2, lm2, pt2⟩ := hres
      have E2 := E1.frame M2 (wL_free gd.pos (by omega) hF)
      have sb2 : Sib t2 gd.pos F (l + 1) up := by
        unfold treeR uMem at m2; simp only [List.cons_append, List.nil_append] at m2
        exact sb1.frame hF (by omega) m2 lr2 (by rng; omega) (by rng; omega) (by rng; omega)
      obtain ⟨t4, k, hk, s3, p3, lr3, w3, r3, m3⟩ := hK t2 gd.pos F (l + 1) 0 up d hF hFvm (by omega) p2 sb2 got2 pt2
      have M3 := m3.mono (in_keep (p := gd.pos) (l := l + 1) (by omega))
      have cache3 := cache_frame (cache_frame (cache_frame cache lo M1) lo M2) lo M3
      have hi := ih (l + 1) 0 up d t4 (by omega) (fun _ => rfl) p3 (E2.frame M3 (wL_free gd.pos (by omega) hF)) cache3 lr3 w3 tp1
      refine hsrun s3 (m := cyRHyb n + blR n) (hsbind (m₂ := 0) hi (fun u r c4 ⟨p4, r4, m4, k4, hr4⟩ => ?_) le_rfl) (by omega)
      have R : RegsPreserved allClob s u := ((r1.trans r2 (c := allClob) (fun _ h => h) (fun _ h => h)).trans r3 (c := allClob) (fun _ h => h) (fun _ h => h)).trans r4 (fun _ h => h) (fun _ h => h)
      have M34 : MemEqOutside (wL gd.pos (l + 1) F) t2 u := M3.trans m4
      have M : MemEqOutside (wL gd.pos l F) s u := (M1.trans M2).trans (M34.mono (in_next (by omega)))
      cases r with
      | inl k' =>
        exact hsdone (PSteps.refl _) (fun c5 _ hc5c hc5b _ c3 _ hc3c hc3b _ =>
          ⟨p4, R, M, cost_mono (cost_add k1 (cost_add k2 (cost_add (⟨by omega, by omega⟩ : Cost c3 15000 0) (cost_add k4 (⟨by omega, by omega⟩ : Cost c5 0 0))))) (by clear * -; omega) (by clear * -; omega), hr4⟩) le_rfl
      | inr os =>
        obtain ⟨v10, hlen, hlm⟩ := hr4
        refine hsdone (PSteps.refl _) (fun c5 _ hc5c hc5b _ c3 _ hc3c hc3b _ =>
          ⟨p4, R, M, cost_mono (cost_add k1 (cost_add k2 (cost_add (⟨by omega, by omega⟩ : Cost c3 15000 0) (cost_add k4 (⟨by omega, by omega⟩ : Cost c5 0 0))))) (by clear * -; omega) (by clear * -; omega),
            v10, by rw [List.length_cons, hlen], fun j hj => ?_⟩) le_rfl
        rcases j with _ | j
        · exact lim_frame hF (by omega) lm2 M34
        · have := hlm j (by omega)
          rw [show l + (j + 1) = l + 1 + j by omega]; exact this

/-- **`ht_sign` under the Hybrid VM, from its parts.** -/
theorem sign_of_hyb (hN : EntrySpecHyb) (hX : ExitSpecHyb) (hS : SibSpecHyb) (hS0 : Sib0SpecHyb) (hC : Ag0SpecHyb) (hT : TreeRSpecHyb) (hK : KeepSpecHyb) (hO : SparseTopSpecHyb) : SparseHtSignSpecHyb := by
  intro s seed t3 gd s0 d0 msg hpc hro hms hgd hseed htop cache hdp hsp hvm_sp hhi hlf hmer hnd hco hwd hdl hL hR hk1 hk2
  have hM : MS_STATE = 0x110000 := rfl
  have hE : MS_TAB_END = 0xdd3000 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  obtain ⟨sp8, splo, _⟩ := hsp
  obtain ⟨F, hFe⟩ : ∃ F, (s.getReg .x2).toNat = F + 224 := ⟨(s.getReg .x2).toNat - 224, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224) := by rw [← hFe, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hF : Fr F := ⟨by omega, by omega, by omega⟩
  have hFvm : VM_HI + 304 ≤ F := by omega
  obtain ⟨hlo, hhi', hh⟩ := hF.num
  have hu6 : gd.pos.uLog ≤ 6 := by
    have h1 := (pos_nums gd.pos (l := 1) (by decide)).2.1; have h3 := (pos_nums gd.pos (l := 3) (by decide)).2.1
    change shallow 1 gd.pos.lf1.val ≤ 1 at h1; change shallow 3 gd.pos.lf3.val ≤ 1 at h3
    unfold HTPos.uLog HTPos.sh; omega
  obtain ⟨t1, s1, p1, v2, v20, sv1, fm1, pt1, r1, m1⟩ := hN s F gd.pos.uLog msg hF hFvm hpc h2 hu6 hgd.uLog hL hR
  have env1 : Env t1 seed t3 gd := Env.frame ⟨hro, hms, hgd, hseed, htop, hdp⟩ m1 (by rng; unfold Free; dsimp only; omega)
  have nd1 : NodeAt t1 ADDR_AUTH0 s0.nd := node_frame (a := 0x1360) m1 hnd (by decide) (by rng; omega)
  have co1 : CoefAt t1 0x6400#64 s0.coefs := coef_frame (a := 0x6400) m1 hco (by decide) (by rng; omega)
  have wd1 : WDigs t1 d0 (htL 0) := wdigs_frame m1 hwd (by decide) (by rng; omega)
  have B := limitsHyb
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos (show 0 < 4 by decide)
  have fre := wL_free gd.pos (l := 0) (by decide) hF
  have e47 : slotA (1 + htChainOff 0) = slotA 47 ∧ slotA 47 = 0x25e0 ∧ lay4 gd.pos 0 = gd.pos.uLog := ⟨rfl, rfl, rfl⟩
  -- the end, from any state at `hs_ret`
  have fin : ∀ t2 : MachineState, t2.pc = hsP 243 → RegsPreserved allClob t1 t2 → MemEqOutside (wL gd.pos 0 F) t1 t2 → ∃ u, ColdSteps t2 17 17 u ∧
      Ret s u callerClob [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20, 0x1a40),
        (slotA 47, slotA 133), (mnodeA gd.pos.uLog, mnodeA 37), (0x4000, 0x41a0), (0x5c00, 0x6328), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 0xb8), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), stk s 528] ∧
      u.getReg .x10 = t2.getReg .x10 ∧ ∀ a, u.getMem a = t2.getMem a := by
    intro t2 p2 r2 m2
    unfold wL at m2
    rw [e47.1, e47.2.2] at m2
    have sv2 : Sv s t2 F := fun i hi => (fr m2 (by omega) (by rng; omega)).trans (sv1 i hi)
    obtain ⟨u, su, pu, w10, ru, mu⟩ := hX s t2 F hF hFvm p2 h2 ((r2 _ (by decide)).trans v2) sv2 (r1.trans r2 (by decide) (by decide))
    refine ⟨u, su, ⟨pu, ru, fun a ha => ?_⟩, w10, mu⟩
    simp only [stk, hFe, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mu, m2 a (by rng; omega), m1 a (by rng; omega)]
  rw [signLayers60S]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = HS_CYC := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = HS_BL := ⟨_, rfl⟩
  obtain ⟨C, hC3⟩ : ∃ C, C = cyRHyb 3 := ⟨_, rfl⟩
  obtain ⟨D, hB3⟩ : ∃ D, D = blR 3 := ⟨_, rfl⟩
  rw [← hZ, ← hW, ← hC3, ← hB3] at B
  rw [← hZ, ← hW]
  -- Entry (cold 28), then sib0 (HybRun 22000), then again0 (HybRun 1000), then keep0 (cold ≤ 500), then rest (HybRun C+D), then exit (cold 17)
  rw [show (againS0 gd.pos msg >>= fun _ => signRestS (againU fullUP) seed t3 gd.pos 3 0 0 s0 d0) =
      (pure () >>= fun _ => againS0 gd.pos msg >>= fun _ => signRestS (againU fullUP) seed t3 gd.pos 3 0 0 s0 d0) from by simp]
  refine hsrun s1 (m := 22000 + (1000 + (14500 + (C + D + 29 * 17)))) ?_ (by clear * - B; omega)
  have hS0r := hS0 t1 seed t3 gd F s0 hF hFvm p1 v2 v20 env1 hlf hmer nd1 co1
  refine hsbind hS0r (m₂ := 1000 + (14500 + (C + D + 29 * 17))) ?_ le_rfl
  rintro t2 _ cs0 ⟨hks0, p2, sb2, v8, r2, m2⟩
  have M2 := m2.mono (in_sib0r (p := gd.pos))
  unfold sib0R at m2
  have wd2 : WDigs t2 d0 (htL 0) := wdigs_frame m2 wd1 (by decide) (by rng; omega)
  have hC1 := hC t2 gd msg F s0 d0 hF hFvm p2 (fm1.frame m2 (by omega) (by rng; omega)) hk1 hk2 sb2 wd2 hdl
  refine hsbind hC1 (m₂ := 14500 + (C + D + 29 * 17)) ?_ le_rfl
  rintro t4 _ c4 ⟨p4, lr4, got4, r4, m4, k4⟩
  have M4 := m4.mono (in_ag0 (p := gd.pos) (F := F))
  have R4 := r2.trans r4 (c := allClob) (fun _ h => h) (fun _ h => h)
  unfold ag0R at m4
  have sb4 := sb2.frame hF (by decide) m4 lr4 (by rng; omega) (by rng; omega) (by rng; omega)
  have pt4 : PT t4 F (laySlot gd.pos 0) := (PT.frame pt1 m2 (by omega) (by rng; omega)).frame m4 (by omega) (by rng; omega)
  obtain ⟨t5, k, hk, s5, p5, lr5, w5, r5, m5⟩ := hK t4 gd.pos F 0 0 s0 d0 hF hFvm (by decide) p4 sb4 got4 pt4
  have M5 := (M2.trans M4).trans (m5.mono (in_keep (p := gd.pos) (l := 0) (by decide)))
  have lo : 0xfcfb00 + 304 ≤ F := by omega
  have cache1 : SparseCacheAt t1 t3 := cache.frame fun a ha => m1 a (by rng; omega)
  have hrun := rest_run_hyb hS hT hK hO (seed := seed) (t3 := t3) (gd := gd) hF hFvm 3 0 0 s0 d0 t5 rfl (fun h => absurd h (by decide)) p5 (env1.frame M5 fre) (cache_frame cache1 lo M5) lr5 w5 (fun h => absurd h (by decide))
  rw [← hC3, ← hB3] at hrun
  refine hsrun s5 (m := C + D + 29 * 17) (HybRun.then_steps_var (M := 17) hrun ?_) (by omega)
  rintro t6 r c6 ⟨p6, r6, m6, k6, hr6⟩ _
  rw [← hC3, ← hB3] at k6
  obtain ⟨u, su, hret, w10, mu⟩ := fin t6 p6 ((R4.trans r5 (c := allClob) (fun _ h => h) (fun _ h => h)).trans r6 (fun _ h => h) (fun _ h => h)) (M5.trans m6)
  refine ⟨17, 17, u, le_rfl, su, fun hk_ex hc_ex _ hce_ex ck _ hckc hckb _ c1 _ hc1c hc1b _ => ?_⟩
  refine ⟨hret, ?_, ?_⟩
  · have hc1 : Cost c1 840 0 := ⟨by omega, by omega⟩
    have hck : Cost ck 15000 0 := ⟨by omega, by omega⟩
    have hce : Cost ⟨hk_ex, hc_ex, 0, 0⟩ 510 0 := ⟨by simp; omega, by simp⟩
    exact cost_mono (cost_add hc1 (cost_add hks0 (cost_add k4 (cost_add hck (cost_add k6 hce)))))
      (by clear * - B; omega) (by clear * - B; omega)
  · cases r with
    | inl j => exact ⟨hr6.1, w10.trans hr6.2⟩
    | inr os =>
      obtain ⟨v10, hlen, hlm⟩ := hr6
      exact ⟨w10.trans v10, hlen, fun l hl => lim_frame hF hl (by have := hlm l hl; rwa [Nat.zero_add] at this) (fun a _ => mu a)⟩

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignRest

section E1HtSignBlk

/-! # the straight-line blocks of `ht_sign` up to the sibling leaf (ColdSteps) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block b1 := symRun {} (hsC 28 17) (hsP 28) 60
shrincs_block b2 := symRun {} (hsC 45 9) (hsP 45) 60
shrincs_block b3 := symRun {} (hsC 54 8) (hsP 54) 60
shrincs_block b4 := symRun {} (hsC 62 3) (hsP 62) 60
shrincs_block b5 := symRun {} (hsC 65 10) (hsP 65) 60
shrincs_block b6 := symRun {} (hsC 75 3) (hsP 75) 60
shrincs_block b6a := symRun {} (hsC 78 2) (hsP 78) 60
shrincs_block b7 := symRun {} (hsC 80 8) (hsP 80) 60
shrincs_block b8 := symRun {} (CODE_hs_coefs.take 6) SG_PC_hs_coefs 60
shrincs_block bL := symRun {} (hsC 152 1) (hsP 152) 60
shrincs_block bJ := symRun {} (hsC 153 1) (hsP 153) 60
shrincs_block bA := symRun {} (hsC 154 5) (hsP 154) 60

/-! ### Tools -/

macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval,
    Result.obligs, Result.obligsSafe, Oblig.all, Oblig.allSafe, Oblig.holds, Oblig.holdsSafe, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh4 : (4#64 : Word).toNat % 64 = 4 := rfl
theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
theorem sh7 : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh1 : (1#64 : Word).toNat % 64 = 1 := rfl
theorem sh2 : (2#64 : Word).toNat % 64 = 2 := rfl

theorem shlN {a k : Nat} (hk : k < 64) (h : a * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := bv_shl_ofNat_eq a k hk h

theorem xor1N {n : Nat} (h : n < 2 ^ 16) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (n := n) (by omega), bv_ofNat_toNat_of_lt (n := n ^^^ 1) (lt_trans (Nat.xor_lt_two_pow h (by decide)) (by decide))]; rfl

theorem xor1_lt {n k : Nat} (h : n < 2 ^ k) (hk : 1 ≤ k) : n ^^^ 1 < 2 ^ k := Nat.xor_lt_two_pow h (Nat.one_lt_two_pow (by omega))

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem ne0 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = False := eq_false (ofNat_ne ha hb h)

theorem posNat_lt (p : HTPos) : p.nat < 2 ^ 37 := by
  have h0 := p.lf0.isLt; have h1 := p.lf1.isLt; have h2 := p.lf2.isLt; have h3 := p.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  unfold HTPos.nat; omega

/-! ### From the start of a layer to its sibling leaf -/

section
variable {l : Nat} (hl : l < 4)
include hl

theorem b1_run {s : MachineState} {gd : GoodDigest} (hpc : s.pc = hsP 28) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hgd : DigestInMem s gd) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = hsP 45 ∧ t.getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat) ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x21, .x22, .x27, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvl : VM_LO = 0xfd0000 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m0 := mv.h; have m2 := mv.off; have m13 := mv.deep
  have g0 := hgd.pos; have g1 := hgd.leaf l hl
  simp only [bv_ofNat_add, hR, ADDR_POS] at m0 m2 m13 g0 g1
  have e7 := shlN (a := l) (k := 7) (by decide) (by omega)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have a0 : l * 2 ^ 7 + 16775792 = 16775792 + 128 * l := by omega
  have a2 : l * 2 ^ 7 + 16775808 = 16775792 + 128 * l + 16 := by omega
  have a13 : l * 2 ^ 7 + 16775896 = 16775792 + 128 * l + 104 := by omega
  have a3 : l * 2 ^ 3 + 4328 = 4320 + (8 + 8 * l) := by omega
  refine ⟨_, hs_steps_cold 28 17 b1 (by decide) s hpc ?_, by simp only [Result.toState_pc, b1.res, E.eval], rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b1.res, h20, sh7, sh3, e7, e3, a0, a2, a13, a3, m0, m2, m13, g0, g1]
  · simp only [accSf0 (a := 16775792 + 128 * l) (by omega) (by omega) (Or.inr (by omega)),
      accSf0 (a := 16775792 + 128 * l + 16) (by omega) (by omega) (Or.inr (by omega)),
      accSf0 (a := 16775792 + 128 * l + 104) (by omega) (by omega) (Or.inr (by omega)),
      accSf0 (a := 4320 + (8 + 8 * l)) (by omega) (by omega) (Or.inl (by omega)), and_true]
    try decide
  · have hh : htHeight l + htBitOffset l < 64 := by interval_cases l <;> decide
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh, bv_shr_ofNat_eq _ _ (lt_trans (posNat_lt gd.pos) (by decide)), htTree, Nat.add_comm]

theorem b2_run {s : MachineState} {sh ix : Nat} (hpc : s.pc = hsP 45) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hsh : sh ≤ 1) (h10 : s.getReg .x10 = BitVec.ofNat 64 ix) (h11 : s.getReg .x11 = BitVec.ofNat 64 sh) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = (if l = 3 then hsP 54 else hsP 152) ∧ t.getReg .x23 = BitVec.ofNat 64 (2 ^ (htHeight l - sh) + ix) ∧
      t.getReg .x24 = BitVec.ofNat 64 sh ∧ t.getReg .x25 = 0x100000#64 ∧ RegsPreserved [.x5, .x6, .x23, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m0 := mv.h
  rw [← h27] at m0
  have hh : 9 ≤ htHeight l ∧ htHeight l ≤ 10 := by interval_cases l <;> decide
  refine ⟨_, hs_steps_cold 45 9 b2 (by decide) s hpc ?_, ?_, ?_, rfl |>.trans h11, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b2.res, h27]; exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · ev [b2.res, h20, bne_iff_ne]
    by_cases h : l = 3
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · ev [b2.res, m0, h10, h11]
    rw [bv_ofNat_sub (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shlN (a := 1) (by omega) (by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), bv_ofNat_add, Nat.one_mul]
end

/-- Word 152: layer 0 reads its sibling leaf, layers 1 and 2 make it. -/
theorem bL_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 152) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if l = 0 then hsP 154 else hsP 153) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps_cold 152 1 bL (by decide) s hpc (by simp [Result.obligsSafe, bL.res, Oblig.allSafe]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  ev [bL.res, h20, beq_iff_eq]
  by_cases h : l = 0
  · subst h; rw [if_pos rfl]; decide
  · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]

theorem bJ_run {s : MachineState} (hpc : s.pc = hsP 153) : ∃ t, ColdSteps s 1 1 t ∧ t.pc = hsP 62 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 153 1 bJ (by decide) s hpc (by simp [Result.obligsSafe, bJ.res, Oblig.allSafe]), by simp only [Result.toState_pc, bJ.res, E.eval]; decide,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Words 154 to 158: the sibling leaf of layer 0, from `ADDR_AUTH0`. -/
theorem bA_run {s : MachineState} {nd : Node} (hpc : s.pc = hsP 154) (hm : NodeAt s (BitVec.ofNat 64 0x1360) nd) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = hsP 75 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add, Nat.reduceAdd] at m0 m1 m2
  refine ⟨_, hs_steps_cold 154 5 bA (by decide) s hpc ?_, by simp only [Result.toState_pc, bA.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [bA.res]
  all_goals first | exact m0 | exact m1 | exact m2 | decide

/-- The path node of height `j` next to heap index `n`. -/
theorem b3_run {s : MachineState} {n : Nat} {nd : Node} (hpc : s.pc = hsP 54) (hn : n < 2048) (h23 : s.getReg .x23 = BitVec.ofNat 64 n)
    (hm : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (n ^^^ 1))) nd) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = hsP 75 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ t.getReg .x25 = 0x50000#64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  have hvl : VM_LO = 0xfd0000 := rfl
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add] at m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a0 : (n ^^^ 1) * 2 ^ 5 + 327680 = 0x50000 + 32 * (n ^^^ 1) := by omega
  have a1 : (n ^^^ 1) * 2 ^ 5 + 327688 = 0x50000 + 32 * (n ^^^ 1) + 8 := by omega
  have a2 : (n ^^^ 1) * 2 ^ 5 + 327696 = 0x50000 + 32 * (n ^^^ 1) + 16 := by omega
  refine ⟨_, hs_steps_cold 54 8 b3 (by decide) s hpc ?_, by simp only [Result.toState_pc, b3.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b3.res, h23, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a0, a1, a2, m0, m1, m2]
  generalize n ^^^ 1 = y at *
  exact ⟨accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega))⟩

/-- `jal hs_coefs` from either place, then the jump to `coefs`. -/
theorem b8_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_coefs) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 6 9 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf / 12) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x10, .x11, .x12, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have hc : CodeAt signImage SG_PC_hs_coefs (CODE_hs_coefs.take 6) := by have := CodeAt.sub codeAt_SG_hs_coefs 0 6 (by decide); simpa using this
  have m1 := mv.n
  simp only [bv_ofNat_add] at m1
  refine ⟨_, symRun_cold_sound b8 hc s hpc ?_, by simp only [Result.toState_pc, b8.res, E.eval]; decide, rfl |>.trans h20, rfl |>.trans h21, ?_, ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  · ev [b8.res, h27]; exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · ev [b8.res, h22]; exact rv64_divu_ofNat lf 12 (by omega) (by decide) (by decide)
  · ev [b8.res, h27, m1]

theorem b4_run {s : MachineState} (hpc : s.pc = hsP 62) : ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = hsP 65 ∧ t.getReg .x14 = 0x6400#64 ∧
    RegsPreserved [.x1, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps_cold 62 3 b4 (by decide) s hpc (by simp [Result.obligsSafe, b4.res, Oblig.allSafe]), by simp only [Result.toState_pc, b4.res, E.eval], rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem b5_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = hsP 65) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = hsP 75 ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x13 = 0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = 0x6400#64 ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m3 m4
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by have := nums hl; omega⟩
  have := nums hl
  refine ⟨_, hs_steps_cold 65 10 b5 (by decide) s hpc ?_, by simp only [Result.toState_pc, b5.res, E.eval], rfl, rfl |>.trans h20, rfl |>.trans h21, ?_, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b5.res, h27]; exact ⟨accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega))⟩
  · ev [b5.res, h22]; exact xor1N (by omega)
  · ev [b5.res, h27, m3]
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, b5.res, h27, bv_ofNat_add 16775792, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl]
    rw [bv_ofNat_add, m4, hW, ofNat_dec (by omega)]; rfl

/-- The sibling leaf goes to the frame. -/
theorem b6_run {s : MachineState} {nd : Node} {F : Nat} (hpc : s.pc = hsP 75) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = hsP 78 ∧ NodeAt t (BitVec.ofNat 64 (F + 168)) nd ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 168, F + 192)] s t := by
  have q : ∀ i j : Nat, i < 200 → j < 200 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps_cold 75 3 b6 (by decide) s hpc ?_, by simp only [Result.toState_pc, b6.res, E.eval]; decide, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b6.res, h2, hn.1, hn.2.1, hn.2.2, Nat.add_assoc, Nat.reduceAdd]
  · exact ⟨accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega)), accSf0 (by omega) (by omega) (Or.inr (by omega))⟩
  · simp [q]
  · simp [q]
  · simp
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem b6a_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 78) (hl : l < 4) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = hsP 80 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT l) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have m3 := mv.T
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps_cold 78 2 b6a (by decide) s hpc ?_, by simp only [Result.toState_pc, b6a.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b6a.res, h27]; exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · ev [b6a.res, h27, m3]

/-- Store of the quotient. Round 0 goes to the repeated message call, the others to the tree below. -/
theorem b7_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 80) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = (if l = 0 then hsP 130 else hsP 88) ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧ RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : l * 2 ^ 4 + 4256 = 0x10a0 + 16 * l := by omega
  have a1 : l * 2 ^ 4 + 4264 = 0x10a0 + 16 * l + 8 := by omega
  refine ⟨_, hs_steps_cold 80 8 b7 (by decide) s hpc ?_, ?_, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7.res, h20, sh4, e4, a0, a1, beq_iff_eq]
  · exact ⟨accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega))⟩
  · by_cases h : l = 0
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignBlk

section E1HtSignPath

/-! # `hs_path`: nonce and path of a layer, from the heap of its tree to the signature memory (ColdSteps) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev haP (i : Nat) : Word := SG_PC_hs_path + BitVec.ofNat 64 (4 * i)
abbrev haC (i n : Nat) : List (BitVec 32) := (CODE_hs_path.drop i).take n

theorem ha_cold_all : ∀ i < CODE_hs_path.length, ColdPC (haP i) :=
  coldRangeBool_spec (by decide +kernel)

theorem ha_steps_cold (i n : Nat) {r : Result} (h : symRun {} (haC i n) (haP i) 60 = some r) (hin : i + n ≤ CODE_hs_path.length) (s : MachineState)
    (hpc : s.pc = haP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (haC i n) (haP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_hs_path i n hin)
    (by have hlen : (haC i n).length = n := by simp only [haC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by rw [haP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]; exact ha_cold_all (i + j) (by omega))
    s hpc ho hcs

theorem ha_steps_cold' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (haC i n) (haP i) 60 = some r) (hin : i + n ≤ CODE_hs_path.length) (s : MachineState)
    (hpc : s.pc = haP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe { noAlias := true } (haC i n) (haP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_hs_path i n hin)
    (by have hlen : (haC i n).length = n := by simp only [haC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by rw [haP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]; exact ha_cold_all (i + j) (by omega))
    s hpc ho hcs

shrincs_block p0 := symRun { noAlias := true } (haC 0 9) (haP 0) 60
shrincs_block p1 := symRun {} (haC 9 12) (haP 9) 60
shrincs_block p2 := symRun {} (haC 21 2) (haP 21) 60

/-- The nonce, and the place of the first path node. -/
theorem p0_run {s : MachineState} {l n H F D : Nat} {v : Word} (hpc : s.pc = haP 0) (hl : l < 4) (hn : n < 4096) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hF8 : F % 8 = 0)
    (hF : F + 224 ≤ 2 ^ 24) (hFlo : VM_HI ≤ F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h12 : s.getReg .x12 = BitVec.ofNat 64 n)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (hv : s.getMem (BitVec.ofNat 64 (H + 32 * (n / 2) + 24)) = v) (hD : s.getMem (BitVec.ofNat 64 (F + 160)) = BitVec.ofNat 64 D) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = haP 9 ∧ t.getReg .x6 = BitVec.ofNat 64 D ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧ t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧
      RegsPreserved [.x5, .x6, .x7, .x12] s t ∧ MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8)] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e5 := shlN (a := n / 2) (k := 5) (by decide) (by omega)
  have a0 : n / 2 * 2 ^ 5 + H + 24 = H + 32 * (n / 2) + 24 := by omega
  have a1 : H + n / 2 * 2 ^ 5 + 24 = H + 32 * (n / 2) + 24 := by omega
  have a2 : l * 2 ^ 3 + 6688 = 0x1a20 + 8 * l := by omega
  have a3 : 6688 + l * 2 ^ 3 = 0x1a20 + 8 * l := by omega
  have q : BitVec.ofNat 64 (F + 160) ≠ BitVec.ofNat 64 (0x1a20 + 8 * l) := ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, ha_steps_cold' 0 9 p0 (by decide) s hpc ?_, by simp only [Result.toState_pc, p0.res, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p0.res, h2, h10, h12, h11, sh1, sh3, sh5, e1, e3, e5, a0, a1, a2, a3, hv, hD]
  · repeat' first | exact q | exact q.symm | exact accSf0 (by omega) (by omega) (Or.inl (by omega)) | exact accSf0 (by omega) (by omega) (Or.inr (by omega)) | refine ⟨?_, ?_⟩
  all_goals first | exact if_pos trivial | rw [if_neg (ha _ (by omega) (by omega))] | simp [q, q.symm]

/-- One path node. The third word of a Merkle node is 0. -/
theorem p1_run {s : MachineState} {n H D : Nat} {nd : Node} (hpc : s.pc = haP 9) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hD8 : D % 8 = 0) (hD : D + 32 ≤ VM_LO)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 n) (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (h6 : s.getReg .x6 = BitVec.ofNat 64 D) (hm : NodeAt s (BitVec.ofNat 64 (H + 32 * (n ^^^ 1))) nd) (hk : InMerkle nd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = (if n / 2 = 1 then haP 21 else haP 9) ∧ NodeAt t (BitVec.ofNat 64 D) nd ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 24)] s t := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  have hvl : VM_LO = 0xfd0000 := rfl
  obtain ⟨m0, m1, _⟩ := hm
  simp only [bv_ofNat_add] at m0 m1
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a1 : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have hs := ha_steps_cold 9 12 p1 (by decide) s hpc (by
    ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a1]
    generalize n ^^^ 1 = y at *
    exact ⟨accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega)),
      accSf0 (by omega) (by omega) (Or.inl (by omega)), accSf0 (by omega) (by omega) (Or.inl (by omega)),
      accSf0 (by omega) (by omega) (Or.inl (by omega))⟩)
  refine ⟨_, hs, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh1, sh5, e5, e1, a1, m0, m1, merkle_hiBit_zero hk, bne_iff_ne]
  · by_cases h : n / 2 = 1
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

/-- The place of the next path node, and the return. -/
theorem p2_run {s : MachineState} {F : Nat} (hpc : s.pc = haP 21) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getMem (BitVec.ofNat 64 (F + 160)) = s.getReg .x6 ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 160, F + 168)] s t := by
  refine ⟨_, ha_steps_cold 21 2 p2 (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p2.res, h2]
  · exact accSf0 (by omega) (by omega) (Or.inr (by omega))
  · first | rfl | simp
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

/-! ### The copy of the path -/

theorem copy_run {H e N : Nat} {o : List Node} (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000) (he : e < 2048) (hN : e / 2 ^ N = 1) (hk : ∀ x ∈ o, InMerkle x) (hlen : o.length = N) :
    ∀ (r j D : Nat) (s : MachineState), j + (r + 1) = N → D % 8 = 0 → D + 32 * (r + 1) ≤ 0x4000 → s.pc = haP 9 →
      (∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * (e / 2 ^ i ^^^ 1))) (o.getD i 0)) → s.getReg .x12 = BitVec.ofNat 64 (e / 2 ^ j) → s.getReg .x11 = BitVec.ofNat 64 H →
      s.getReg .x6 = BitVec.ofNat 64 D →
    ∃ t, ColdSteps s (12 * (r + 1)) (12 * (r + 1)) t ∧ t.pc = haP 21 ∧ (∀ i < r + 1, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (o.getD (j + i) 0)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32 * (r + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 32 * (r + 1))] s t := by
  have hvl : VM_LO = 0xfd0000 := rfl
  have hmk : ∀ i < N, InMerkle (o.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hk _ (List.getElem_mem _)
  have hle : ∀ j, e / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt he
  intro r
  induction r with
  | zero =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, _, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show j + 1 = N by omega, if_pos hN] at p
    refine ⟨t, st, p, fun i hi => ?_, v6, r1, m1.mono fun a ha => by rngat ha; omega⟩
    obtain rfl : i = 0 := by omega
    exact nd
  | succ r ih =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, v12, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at p v12
    have h3 : e / 2 ^ (j + 1) ≠ 1 := fun h => by
      have h4 : e / 2 ^ N = e / 2 ^ (j + 1) / 2 ^ (r + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
      rw [h, hN, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at h4; omega
    rw [if_neg h3] at p
    obtain ⟨t', st', p', nd', v6', r2, m2⟩ := ih (j + 1) (D + 32) t (by omega) (by omega) (by omega) p
      (fun i hi => node_frame m1 (hn i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega)) v12 ((r1 _ (by decide)).trans h11) v6
    refine ⟨t', (st.trans st').of_eq (by ring) (by ring), p', fun i hi => ?_, by rw [v6']; congr 1; ring, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact node_frame m2 nd (by omega) (by rng; omega)
      · have := nd' (i - 1) (by omega)
        rwa [show D + 32 + 32 * (i - 1) = D + 32 * i by omega, show j + 1 + (i - 1) = j + i by omega] at this
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- The path and the nonce of a layer in the signature memory, and the place of the next path node. -/
structure PathPost (p : HTPos) (l F : Nat) (o : List Node × Nat) (s t : MachineState) : Prop where
  path : ∀ j < nP p l, NodeAt t (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.1.getD j 0)
  non : t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = BitVec.ofNat 64 o.2
  pt : PT t F (pEnd p l)
  regs : RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t
  mem : MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (mnodeA (laySlot p l), mnodeA (pEnd p l)), (F + 160, F + 168)] s t

/-- **`hs_path`**: `a0` layer, `a1` heap, `a2` leaf node (ColdSteps). -/
theorem path_run {s : MachineState} {F l H : Nat} {gp : HTPos} {p : VT × VT} (hF : Fr F) (hFvm : VM_HI + 304 ≤ F) (hl : l < 4) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000)
    (hpc : s.pc = SG_PC_hs_path) (x2 : s.getReg .x2 = BitVec.ofNat 64 F) (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x11 : s.getReg .x11 = BitVec.ofNat 64 H)
    (x12 : s.getReg .x12 = BitVec.ofNat 64 (lfN l (gp.leafAt l))) (hD : PT s F (laySlot gp l)) (hh : PairAt s (BitVec.ofNat 64 H) (htShape l) p) :
    ∃ t k, k ≤ 130 ∧ ColdSteps s k k t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ PathPost gp l F (openPair p (leafRoute l (gp.leafAt l))) s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hFlo : VM_HI ≤ F := by omega
  obtain ⟨hlf, hsh, hu, hus, h37, hn7, hn9, _, _, hnP⟩ := pos_nums gp hl
  obtain ⟨he, hw, hlen⟩ := route_ok l hl _ hlf
  have hlt := (lfN_lt l hl _ hlf).1
  have hpw : 2 ^ htHeight l ≤ 1024 := by interval_cases l <;> decide
  have hlen' : (leafRoute l (gp.leafAt l)).length = nP gp l := hlen
  have P := open_at hh he (fun h0 => by rw [h0, List.length_nil] at hlen'; omega)
  have hone := walk_div (leafRoute l (gp.leafAt l)) 1
  rw [hw, hlen'] at P; rw [hw, hlen'] at hone
  generalize openPair p (leafRoute l (gp.leafAt l)) = o at *
  generalize lfN l (gp.leafAt l) = n at *
  have hno := P.non
  rw [bv_ofNat_add, ← Nat.add_assoc] at hno
  obtain ⟨t1, s1, p1, v6, v12, w1, r1, m1⟩ := p0_run (hpc.trans (by decide)) hl (by omega) hH8 hH hf8 (by omega) hFlo x2 x10 x12 x11 hno hD
  obtain ⟨r, hr⟩ : ∃ r, nP gp l = r + 1 := ⟨nP gp l - 1, by omega⟩
  have h37' : laySlot gp l + nP gp l ≤ 37 := h37
  rw [hr] at h37'
  have hM : mnodeA (laySlot gp l) = 0x30a0 + 32 * laySlot gp l := rfl
  have hE : mnodeA (pEnd gp l) = mnodeA (laySlot gp l) + 32 * (r + 1) := by unfold mnodeA pEnd; rw [hr]; ring
  have hle : ∀ j, n / 2 / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt (by omega)
  obtain ⟨t, st, q, nd, w6, r2, m2⟩ := copy_run (N := nP gp l) hH8 hHlo hH (show n / 2 < 2048 by omega) hone P.mer P.len r 0 (mnodeA (laySlot gp l)) t1 (by omega) (by omega) (by omega) p1
    (fun i hi => node_frame m1 (by have := P.sib i hi; rwa [bv_ofNat_add] at this) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega))
    (by rw [pow_zero, Nat.div_one]; exact v12) ((r1 _ (by decide)).trans x11) v6
  have R : RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t := r1.trans r2 (by decide) (by decide)
  obtain ⟨u, su, pu, wu, r3, m3⟩ := p2_run q hf8 hFlo (by omega) ((R _ (by decide)).trans x2)
  refine ⟨u, _, ?_, (s1.trans st).trans su, by rw [pu, R _ (by decide)], fun j hj => ?_, ?_, ?_, R.trans r3 (by decide) (by decide), fun a ha => ?_⟩
  · omega
  · have hh := nd j (by omega)
    rw [Nat.zero_add, show mnodeA (laySlot gp l) + 32 * j = mnodeA (laySlot gp l + j) by unfold mnodeA; ring] at hh
    have : mnodeA (laySlot gp l + j) = mnodeA (laySlot gp l) + 32 * j := by unfold mnodeA; ring
    exact node_frame m3 hh (by omega) (by rng; omega)
  · rw [fr m3 (by omega) (by rng; omega), fr m2 (by omega) (by rng; omega), w1]
  · rw [PT, wu, w6, hE]
  · rw [hE] at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m3 a (by rng; omega), m2 a (by rng; omega), m1 a (by rng; omega)]

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignPath
