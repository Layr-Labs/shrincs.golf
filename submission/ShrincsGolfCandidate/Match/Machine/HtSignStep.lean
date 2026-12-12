import ShrincsGolfCandidate.Match.Machine.HtSignEnv
import ShrincsGolfCandidate.Match.Machine.IfaceSign

section -- folded ShrincsGolfCandidate.Match.Machine.HtSignPre
/-! # The leaf that `ht_tree` takes as known is in its result -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

theorem inv_seqM {α : Type} {f : Nat → OracleComp HashSpec α} {P : Nat → α → Prop} (d : α) : ∀ n i, (∀ k, i ≤ k → k < i + n → PathInv (P k) (f k)) →
    PathInv (fun xs : List α => xs.length = n ∧ ∀ j < n, P (i + j) (xs.getD j d)) (seqM f n i)
  | 0, _, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, i, h => by
    rw [seqM]
    refine (h i le_rfl (by omega)).bind fun a ha => (inv_seqM d n (i + 1) fun k h1 h2 => h k (by omega) (by omega)).bind fun xs hx => ?_
    refine ⟨by rw [List.length_cons, hx.1], fun j hj => ?_⟩
    rcases j with _ | j
    · exact ha
    · rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]; exact hx.2 j (by omega)

theorem flatten_getD {α : Type} (d : α) : ∀ (xss : List (List α)) (g j : Nat), (∀ ys ∈ xss, ys.length = 4) → j < 4 → g < xss.length → xss.flatten.getD (4 * g + j) d = (xss.getD g []).getD j d
  | [], g, _, _, _, hg => absurd hg (Nat.not_lt_zero g)
  | ys :: xss, 0, j, h, hj, _ => by
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by rw [h ys List.mem_cons_self]; exact hj), List.getD_cons_zero]
  | ys :: xss, g + 1, j, h, hj, hg => by
    have h4 := h ys List.mem_cons_self
    rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), h4, show 4 * (g + 1) + j - 4 = 4 * g + j by omega, List.getD_cons_succ]
    exact flatten_getD d xss g j (fun y hy => h y (List.mem_cons_of_mem _ hy)) hj (by rw [List.length_cons] at hg; omega)

theorem grp_four : ∀ l < 4, ∀ g < nGrps l, grpLeaves l g = 4 := by decide +kernel

theorem leaves_pre (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l) :
    PathInv (fun lv => (lv.map Prod.fst).getD p.lf 0 = p.nd) (htLeavesM seed l tree (some p) ds) := by
  unfold htLeavesM
  refine (inv_seqM (P := fun g ys => ys.length = 4 ∧ ∀ j < 4, p.lf = 4 * g + j → ys.getD j (0, []) = (p.nd, [])) [] (nGrps l) 0 fun g _ hg => ?_).bind fun xss hx => ?_
  · have hco : ∀ co : List Nat, PathInv (fun ys : List (Node × List Node) => ys.length = 4 ∧ ∀ j < 4, p.lf = 4 * g + j → ys.getD j (0, []) = (p.nd, []))
        (seqM (fun j => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) := fun co => by
      rw [grp_four l hl g (by omega)]
      refine (inv_seqM (P := fun j y => p.lf = 4 * g + j → y = (p.nd, [])) (0, []) 4 0 fun j _ _ => ?_).mono fun ys hy => ⟨hy.1, fun j hj h => hy.2 j hj (by omega)⟩
      by_cases h : p.lf = 4 * g + j
      · rw [if_pos h]; exact fun _ => rfl
      · exact (Out.all _).mono fun _ _ h' => absurd h' h
    by_cases h : p.lf / 4 = g
    · simp only [if_pos h, pure_bind]; exact hco _
    · simp only [if_neg h]; exact (Out.all _).bind fun co _ => hco co
  · have hg : p.lf / 4 < nGrps l := by unfold nGrps; omega
    have hall : ∀ ys ∈ xss, ys.length = 4 := fun ys hy => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have := (hx.2 i (by rw [← hx.1]; exact hi)).1
      rwa [List.getD_eq_getElem _ _ hi] at this
    have h1 := flatten_getD (0, []) xss (p.lf / 4) (p.lf % 4) hall (by omega) (by rw [hx.1]; exact hg)
    rw [(hx.2 _ hg).2 (p.lf % 4) (by omega) (by omega), show 4 * (p.lf / 4) + p.lf % 4 = p.lf by omega] at h1
    change (xss.flatten.map Prod.fst).getD p.lf 0 = p.nd
    rw [List.getD_eq_getElem?_getD] at h1 ⊢
    rw [List.getElem?_map]
    cases hc : xss.flatten[p.lf]? with
    | none => rw [hc] at h1; exact congrArg Prod.fst h1
    | some y => rw [hc] at h1; exact congrArg Prod.fst h1

theorem tree_pre (S : SearchFn) (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l) :
    PathInv (fun r => r.nds.getD p.lf 0 = p.nd) (htTreeS S seed l tree (some p) ds) :=
  (leaves_pre seed hl tree p ds hp).bind fun _ h => (Out.all _).bind fun _ _ => h

end ShrincsGolfCandidate.S2769.Machine.HtS
end -- folded ShrincsGolfCandidate.Match.Machine.HtSignPre

/-!
# the parts of `ht_sign`, stated

Round `l` (0 to 3) starts at word 28. It computes the sibling leaf of layer `l` (`SibSpec`, words 28 to 87 and 152, 153; in round 0 `Sib0Spec` reads the one that
`hs_pre0` made, words 28 to 53, 152, 154 to 158, 75 to 87). Round 0 then asks the message call of the accepted pair of the few-time top once more (`Ag0Spec`, 130 to 151
and 202 to 206; 2,760 has no counter search). Round `l + 1` builds tree `l`, whose last call gives the word of layer `l + 1` (`TreeRSpec`, 88 to 129). `KeepSpec` (207 to 230) puts layer `l` where the next round reads it (`Wait`). `TopSpec` (231 to 242) opens layer 3.

`TreeRSpec` follows from `HtTreeUSpec`, the others need no search. `HtSignRest.lean` proves `HtSignSpec` from them.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

/-! ### Frame and registers -/

/-- The frame of `ht_sign`: 224 bytes at `F`. -/
structure Fr (F : Nat) : Prop where
  f8 : F % 8 = 0
  lo : 0xe10000 + 304 ≤ F
  hi : F + 224 ≤ RO_R0

theorem Fr.num {F : Nat} (h : Fr F) : 0xe10130 ≤ F ∧ F + 224 ≤ RO_R0 ∧ RO_R0 ≤ 0x1000000 := ⟨h.lo, h.hi, by decide⟩

/-- Message of layer 0, in the frame. -/
structure FM (s : MachineState) (F : Nat) (msg : Node × Node) : Prop where
  a0 : s.getMem (BitVec.ofNat 64 (F + 104)) = nodeLo0 msg.1
  a1 : s.getMem (BitVec.ofNat 64 (F + 112)) = nodeLo1 msg.1
  a2 : s.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (nodeHiBit msg.1)
  b0 : s.getMem (BitVec.ofNat 64 (F + 128)) = nodeLo0 msg.2
  b1 : s.getMem (BitVec.ofNat 64 (F + 136)) = nodeLo1 msg.2
  b2 : s.getMem (BitVec.ofNat 64 (F + 144)) = BitVec.ofNat 64 (nodeHiBit msg.2)

theorem FM.frame {rs : List (Nat × Nat)} {s t : MachineState} {F : Nat} {msg : Node × Node} (h : FM s F msg) (hm : MemEqOutside rs s t) (hF : F + 160 < 2 ^ 64)
    (hr : ∀ rng ∈ rs, rng.2 ≤ F + 104 ∨ F + 152 ≤ rng.1) : FM t F msg := by
  have k : ∀ n : Nat, 104 ≤ n → n < 152 → t.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n h1 h2 => fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  exact ⟨(k _ (by decide) (by decide)).trans h.a0, (k _ (by decide) (by decide)).trans h.a1, (k _ (by decide) (by decide)).trans h.a2,
    (k _ (by decide) (by decide)).trans h.b0, (k _ (by decide) (by decide)).trans h.b1, (k _ (by decide) (by decide)).trans h.b2⟩

/-- The place of the next path node, in the frame. -/
def PT (s : MachineState) (F d : Nat) : Prop := s.getMem (BitVec.ofNat 64 (F + 160)) = BitVec.ofNat 64 (mnodeA d)
theorem PT.frame {rs : List (Nat × Nat)} {s t : MachineState} {F d : Nat} (h : PT s F d) (hm : MemEqOutside rs s t) (hF : F + 168 < 2 ^ 64)
    (hr : ∀ rng ∈ rs, rng.2 ≤ F + 160 ∨ F + 168 ≤ rng.1) : PT t F d := (fr hm (by omega) fun r h => by have := hr r h; omega).trans h

/-- Registers of layer `l`; `i` is the round counter (`l`, and `l + 1` after `hs_keep`), `H` the heap of the tree. -/
structure LR (t : MachineState) (F l i H : Nat) (p : HTPos) : Prop where
  x2 : t.getReg .x2 = BitVec.ofNat 64 F
  x20 : t.getReg .x20 = BitVec.ofNat 64 i
  x21 : t.getReg .x21 = BitVec.ofNat 64 (htTree l p.nat)
  x22 : t.getReg .x22 = BitVec.ofNat 64 (p.leafAt l)
  x23 : t.getReg .x23 = BitVec.ofNat 64 (lfN l (p.leafAt l))
  x25 : t.getReg .x25 = BitVec.ofNat 64 H
  x27 : t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)

def topH (l : Nat) : Nat := if l = 3 then 0x50000 else 0x100000

/-! ### Invariants -/

/-- The sibling leaf `up` of layer `l` is known; its node is in the frame, its coefficients are at `0x4700`. -/
structure Sib (s : MachineState) (p : HTPos) (F l : Nat) (up : Pre) : Prop where
  lr : LR s F l l (topH l) p
  lf : up.lf = p.leafAt l ^^^ 1
  mer : InLeaf l up.nd
  nd : NodeAt s (BitVec.ofNat 64 (F + 168)) up.nd
  co : l < 3 → CoefAt s 0x4700#64 up.coefs
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l up.nd).1

/-- Counter and word of layer `l`. -/
structure Got (s : MachineState) (l ctr : Nat) (ds : List Nat) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctr
  wd : WDigs s ds (htL l)
  lt : ∀ c, ds.getD c 0 < htW l

/-- Layer `l` waits for its tree: sibling leaf, counter, word, and its four numbers in the frame. -/
structure Wait (s : MachineState) (p : HTPos) (F l ctr : Nat) (pre : Pre) (ds : List Nat) : Prop where
  got : Got s l ctr ds
  lf : pre.lf = p.leafAt l ^^^ 1
  mer : InLeaf l pre.nd
  nd : NodeAt s ADDR_AUTH0 pre.nd
  co : l < 3 → CoefAt s ADDR_COEF_B pre.coefs
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l pre.nd).1
  pt : PT s F (laySlot p l)
  tree : s.getMem (BitVec.ofNat 64 (F + 192)) = BitVec.ofNat 64 (htTree l p.nat)
  leaf : s.getMem (BitVec.ofNat 64 (F + 200)) = BitVec.ofNat 64 (p.leafAt l)
  node : s.getMem (BitVec.ofNat 64 (F + 208)) = BitVec.ofNat 64 (lfN l (p.leafAt l))
  row : s.getMem (BitVec.ofNat 64 (F + 216)) = BitVec.ofNat 64 (RODATA_LO + 128 * l)

/-! ### What the parts write -/

def sibR (l F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4700, 0x4828), (F - 304, F), (F + 168, F + 192)]
def sib0R (F : Nat) : List (Nat × Nat) := [(0x10a0, 0x10b0), (F + 168, F + 192)]
def ag0R : List (Nat × Nat) := [(0x1000, 0x1060), (0x1070, 0x1078)]
def treeR (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1070 + 8 * (l + 1), 0x1070 + 8 * (l + 1) + 8), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
    (mnodeA (laySlot p l), mnodeA (pEnd p l)), (0x4000, 0x40a0), (0x4100, 0x4228), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), (F - 304, F), (F + 160, F + 168)]
def keepR (F : Nat) : List (Nat × Nat) := [(0x1360, 0x1378), (0x4300, 0x4428), (F + 192, F + 224)]
def topR (p : HTPos) (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a38, 0x1a40), (slotA (1 + htChainOff 3), slotA 133), (mnodeA (laySlot p 3), mnodeA 37), (0x4000, 0x40a0), (0x4300, 0x4428), (F - 304, F), (F + 160, F + 168)]

/-! ### The parts -/

/-- Blocks of the sibling leaf of layer `l`. -/
def sibBl (l : Nat) : Nat := if l = 3 then 0 else htL l * (htW l - 1) + 7 + dblN l

/-- Words 28 to 87 (and 152, 153 for layers 1 and 2), in rounds 1 to 3. -/
def SibSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l : Nat), Fr F → 0 < l → l < 4 → s.pc = hsP 15 → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → s.getReg .x2 = BitVec.ofNat 64 F →
  s.getReg .x20 = BitVec.ofNat 64 l → Env s seed t3 gd →
  HybridSimRun s (sibM seed t3 gd.pos l) 190000 (fun t up c => t.pc = (if l = 0 then hsP 110 else hsP 70) ∧ Sib t gd.pos F l up ∧ t.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up.nd).2 ∧
    (l = 3 → up.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0) ∧ RegsPreserved allClob s t ∧ MemEqOutside (sibR l F) s t ∧ Cost c 190000 (sibBl l))

/-- Round 0, words 28 to 53, 152, 154 to 158 and 75 to 87: the sibling leaf `up` of layer 0, made by `hs_pre0`, is read from `ADDR_AUTH0`. -/
def Sib0Spec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (up : Pre), Fr F → s.pc = hsP 15 → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 →
  s.getReg .x2 = BitVec.ofNat 64 F → s.getReg .x20 = BitVec.ofNat 64 0 → Env s seed t3 gd → up.lf = gd.pos.leafAt 0 ^^^ 1 → InLeaf 0 up.nd → NodeAt s ADDR_AUTH0 up.nd →
  CoefAt s 0x4700#64 up.coefs →
  HybridSimRun s (pure ()) 2500 (fun t _ c => t.pc = hsP 110 ∧ Sib t gd.pos F 0 up ∧ t.getReg .x8 = BitVec.ofNat 64 (auth0Strip 0 up.nd).2 ∧
    RegsPreserved allClob s t ∧ MemEqOutside (sib0R F) s t ∧ Cost c 2500 0)

/-- Words 130 to 151 and 202 to 206: the message call of the accepted pair `msg` once more (`againS0`), counter 0 to `ADDR_CTRS`; the word `ds` stays. -/
def Ag0Spec : Prop := ∀ (s : MachineState) (gd : GoodDigest) (msg : Node × Node) (F : Nat) (up : Pre) (ds : List Nat), Fr F → s.pc = hsP 110 → s.getReg .x3 = 0x1000#64 →
  FM s F msg → InMerkle msg.1 → InMerkle msg.2 → Sib s gd.pos F 0 up → WDigs s ds (htL 0) → (∀ c, ds.getD c 0 < htW 0) →
  HybridSimRun s (againS0 gd.pos msg) 700 (fun t _ c => t.pc = hsP 140 ∧ LR t F 0 0 (topH 0) gd.pos ∧ Got t 0 0 ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside ag0R s t ∧ Cost c 700 1)

/-- Words 88 to 129 in round `l + 1`: tree `l`, and the word of layer `l + 1`. -/
def TreeRSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l ctr : Nat) (pre up : Pre) (ds : List Nat), Fr F → l < 3 → s.pc = hsP 70 →
  s.getReg .x3 = 0x1000#64 → Env s seed t3 gd → Wait s gd.pos F l ctr pre ds → Sib s gd.pos F (l + 1) up → s.getReg .x8 = BitVec.ofNat 64 (auth0Strip (l + 1) up.nd).2 →
  HybridSimRun s (signTreeS (againU fullUP) seed gd.pos l ctr pre up ds) (trCyc l + msCyc l + PC * mTop l + 7000 + (trBl l + mTop l + 1)) (fun t r c =>
    RegsPreserved allClob s t ∧ MemEqOutside (treeR gd.pos l F) s t ∧ Cost c (trCyc l + msCyc l + PC * mTop l + 7000) (trBl l + mTop l + 1) ∧
    match r with
    | .inl k => k = l + 1 ∧ t.pc = hsP 174 ∧ t.getReg .x10 = BitVec.ofNat 64 k
    | .inr (o, d) => t.pc = hsP 140 ∧ LR t F (l + 1) (l + 1) (topH (l + 1)) gd.pos ∧ Got t (l + 1) 0 d ∧ LayerInMem t gd.pos l o ∧ PT t F (laySlot gd.pos (l + 1)))

/-- Words 207 to 230. -/
def KeepSpec : Prop := ∀ (s : MachineState) (p : HTPos) (F l ctr : Nat) (up : Pre) (ds : List Nat), Fr F → l < 4 → s.pc = hsP 140 → s.getReg .x3 = 0x1000#64 → Sib s p F l up → Got s l ctr ds → PT s F (laySlot p l) →
  ∃ t k, k ≤ 200 ∧ SafeSteps coldSignImage s k k t ∧ t.pc = (if l < 3 then hsP 15 else hsP 163) ∧ LR t F l (l + 1) (topH l) p ∧ Wait t p F l ctr up ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside (keepR F) s t ∧ t.getReg .x6 = BitVec.ofNat 64 0x4420

/-- Words 231 to 242: layer 3 is opened. -/
def TopSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (pre : Pre) (ds : List Nat), Fr F → s.pc = hsP 163 → s.getReg .x3 = 0x1000#64 → s.getReg .x6 = BitVec.ofNat 64 0x4420 → Env s seed t3 gd →
  LR s F 3 4 (topH 3) gd.pos → Wait s gd.pos F 3 0 pre ds → pre.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 →
  HybridSimRun s (signTopM seed t3 gd.pos ds) 190000 (fun t o c => t.pc = hsP 174 ∧ t.getReg .x10 = -1 ∧ LayerInMem t gd.pos 3 o ∧
    RegsPreserved allClob s t ∧ MemEqOutside (topR gd.pos F) s t ∧ Cost c 190000 931)

/-! ### Entry and exit -/

def svR : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- The registers of `s` are saved at `F`. -/
def Sv (s t : MachineState) (F : Nat) : Prop := ∀ i < 13, t.getMem (BitVec.ofNat 64 (F + 8 * i)) = s.getReg (svR.getD i .x1)

/-- Words 0 to 15: `addi sp`, `jal t4, save` (the shared stores, `SgSave`), then the rest of the entry. -/
def EntrySpec : Prop := ∀ (s : MachineState) (F d : Nat) (msg : Node × Node), Fr F → s.pc = SG_PC_ht_sign → s.getReg .x3 = 0x1000#64 → s.getReg .x2 = BitVec.ofNat 64 (F + 224) → d ≤ 6 →
  s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d → NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
  ∃ t, SafeSteps coldSignImage s 29 29 t ∧ t.pc = hsP 15 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ FM t F msg ∧ PT t F d ∧
    RegsPreserved [.x2, .x5, .x6, .x20, .x29] s t ∧ MemEqOutside [(F, F + 168)] s t

/-- Words 243 and 244, and `restore`. -/
def ExitSpec : Prop := ∀ (s0 s : MachineState) (F : Nat), Fr F → s.pc = hsP 174 → s0.getReg .x2 = BitVec.ofNat 64 (F + 224) → s.getReg .x2 = BitVec.ofNat 64 F → Sv s0 s F →
  RegsPreserved (.x2 :: allClob) s0 s →
  ∃ t, SafeSteps coldSignImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a

end ShrincsGolfCandidate.S2769.Machine.HtS
