import ShrincsGolfCandidate.Match.Machine.HtSignEnv
import ShrincsGolfCandidate.Match.Machine.HtSignPre

/-!
# the parts of `ht_sign`, stated

Round `l` (0 to 3) starts at word 28. It computes the sibling leaf of layer `l` (`SibSpec`, words 28 to 87). Round 0 then searches a counter (`CtrSpec`, 130 to 206). Round `l + 1` builds tree `l`,
whose last call gives the word of layer `l + 1` (`TreeRSpec`, 88 to 129). `KeepSpec` (207 to 230) puts layer `l` where the next round reads it (`Wait`). `TopSpec` (231 to 242) opens layer 3.

`TreeRSpec` follows from `HtTreeUSpec`, the others need no search. `HtSignRest.lean` proves `HtSignSpec` from them.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Frame and registers -/

/-- The frame of `ht_sign`: 224 bytes at `F`. -/
structure Fr (F : Nat) : Prop where
  f8 : F % 8 = 0
  lo : MS_TAB_END + 304 ≤ F
  hi : F + 224 ≤ RO_MS

theorem Fr.num {F : Nat} (h : Fr F) : 0xd96130 ≤ F ∧ F + 224 ≤ RO_MS ∧ RO_MS ≤ 0x1000000 := ⟨h.lo, h.hi, by decide⟩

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
  mer : InMerkle up.nd
  nd : NodeAt s (BitVec.ofNat 64 (F + 168)) up.nd
  co : l < 3 → CoefAt s 0x4700#64 up.coefs
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l up.nd).1

/-- Counter and word of layer `l`. -/
structure Got (s : MachineState) (l ctr : Nat) (ds : List Nat) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctr
  wd : WDigs s ds (htL l)
  ok : WotsOK l ds

/-- Layer `l` waits for its tree: sibling leaf, counter, word, and its four numbers in the frame. -/
structure Wait (s : MachineState) (p : HTPos) (F l ctr : Nat) (pre : Pre) (ds : List Nat) : Prop where
  got : Got s l ctr ds
  lf : pre.lf = p.leafAt l ^^^ 1
  mer : InMerkle pre.nd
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
  [(0x1000, 0x1060), (0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (0x1600, 0x19c0), (0x3900, 0x3bd0), (0x4000, 0x40a0), (0x4700, 0x4828), (F - 304, F), (F + 168, F + 192)]
def ctrR (F : Nat) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1070, 0x1078), (0x1260, 0x1310), (F - 304, F), (F + 152, F + 160)]
def treeR (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1070 + 8 * (l + 1), 0x1070 + 8 * (l + 1) + 8), (0x1600, 0x19c0), (0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
    (mnodeA (laySlot p l), mnodeA (pEnd p l)), (0x3900, 0x3bd0), (0x4000, 0x40a0), (0x4100, 0x4228), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), (F - 304, F), (F + 160, F + 168)]
def keepR (F : Nat) : List (Nat × Nat) := [(0x1360, 0x1378), (0x4300, 0x4428), (F + 192, F + 224)]
def topR (p : HTPos) (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x19c0), (0x1a38, 0x1a40), (slotA (1 + htChainOff 3), slotA 133), (mnodeA (laySlot p 3), mnodeA 37), (0x3900, 0x3bd0), (0x4000, 0x40a0), (0x4300, 0x4428), (F - 304, F), (F + 160, F + 168)]

/-! ### The parts -/

/-- Blocks of the sibling leaf of layer `l`. -/
def sibBl (l : Nat) : Nat := if l = 3 then 0 else htL l * (htW l - 1) + 7

/-- Round 0 (`s4 = 0`): `hs_l0_skip` bypasses the L0 sibling leaf and counter search, saves layer 0's frame words, and advances to `s4 = 1`. -/
def Skip0Spec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (s0 : Pre) (d0 : List Nat),
  Fr F → s.pc = hsP 15 → s.getReg .x2 = BitVec.ofNat 64 F → s.getReg .x3 = 0x1000#64 → s.getReg .x20 = BitVec.ofNat 64 0 → Env s seed t3 gd →
  PT s F (laySlot gd.pos 0) → s0.lf = gd.pos.leafAt 0 ^^^ 1 → InMerkle s0.nd → NodeAt s ADDR_AUTH0 s0.nd → CoefAt s ADDR_COEF_B s0.coefs →
  W2At s (ADDR_CARRY + 16#64) (auth0Strip 0 s0.nd).1 → s.getMem ADDR_CTRS = 0#64 → WDigs s d0 (htL 0) → WotsOK 0 d0 →
  ∃ t, Steps signImage s 38 38 t ∧ t.pc = hsP 15 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 1 ∧
    Wait t gd.pos F 0 0 s0 d0 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(F + 192, F + 224)] s t

/-- Words 15 to 70 (for layers 1 to 3). -/
def SibSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l : Nat), Fr F → 0 < l → l < 4 → s.pc = hsP 15 → s.getReg .x2 = BitVec.ofNat 64 F →
  s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x4000#64 →
  s.getReg .x20 = BitVec.ofNat 64 l → Env s seed t3 gd →
  SimRun signImage s (sibM seed t3 gd.pos l) 90000 (fun t up c => t.pc = hsP 71 ∧ Sib t gd.pos F l up ∧ t.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up.nd).2 ∧
    (l = 3 → up.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0) ∧ RegsPreserved allClob s t ∧ MemEqOutside (sibR l F) s t ∧ Cost c 90000 (sibBl l))

/-- Words 71 to 111 in round `l + 1`: tree `l`, and the word of layer `l + 1`. -/
def TreeRSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l ctr : Nat) (pre up : Pre) (ds : List Nat), Fr F → l < 3 → s.pc = hsP 71 →
  s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x4000#64 →
  Env s seed t3 gd → Wait s gd.pos F l ctr pre ds → Sib s gd.pos F (l + 1) up → s.getReg .x8 = BitVec.ofNat 64 (auth0Strip (l + 1) up.nd).2 →
  SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l ctr pre up ds) (trCyc l + msCyc l + PC * mTop l + 300 + (trBl l + mTop l + 1)) (fun t r c =>
    RegsPreserved allClob s t ∧ MemEqOutside (treeR gd.pos l F) s t ∧ Cost c (trCyc l + msCyc l + PC * mTop l + 300) (trBl l + mTop l + 1) ∧
    match r with
    | .inl k => k = l + 1 ∧ t.pc = hsP 220 ∧ t.getReg .x10 = BitVec.ofNat 64 k
    | .inr (o, d) => t.pc = hsP 187 ∧ LR t F (l + 1) (l + 1) (topH (l + 1)) gd.pos ∧ Got t (l + 1) 0 d ∧ LayerInMem t gd.pos l o ∧ PT t F (laySlot gd.pos (l + 1)))

/-- Words 187 to 208. -/
def KeepSpec : Prop := ∀ (s : MachineState) (p : HTPos) (F l ctr : Nat) (up : Pre) (ds : List Nat), Fr F → l < 4 → s.pc = hsP 187 →
  s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x4000#64 → Sib s p F l up → Got s l ctr ds → PT s F (laySlot p l) →
  ∃ t k, k ≤ 300 ∧ Steps signImage s k k t ∧ t.pc = (if l < 3 then hsP 15 else hsP 209) ∧ LR t F l (l + 1) (topH l) p ∧ Wait t p F l ctr up ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside (keepR F) s t

/-- Words 209 to 219: layer 3 is opened. -/
def TopSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (pre : Pre) (ds : List Nat), Fr F → s.pc = hsP 209 →
  s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x4000#64 → Env s seed t3 gd →
  LR s F 3 4 (topH 3) gd.pos → Wait s gd.pos F 3 0 pre ds → pre.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 →
  SimRun signImage s (signTopM seed t3 gd.pos ds) 90000 (fun t o c => t.pc = hsP 220 ∧ t.getReg .x10 = -1 ∧ LayerInMem t gd.pos 3 o ∧
    RegsPreserved allClob s t ∧ MemEqOutside (topR gd.pos F) s t ∧ Cost c 90000 931)

/-! ### Entry and exit -/

def svR : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- The registers of `s` are saved at `F`. -/
def Sv (s t : MachineState) (F : Nat) : Prop := ∀ i < 13, t.getMem (BitVec.ofNat 64 (F + 8 * i)) = s.getReg (svR.getD i .x1)

/-- Words 0 to 14 (plus shared `save` prologue). -/
def EntrySpec : Prop := ∀ (s : MachineState) (F d : Nat), Fr F → s.pc = SG_PC_ht_sign → s.getReg .x2 = BitVec.ofNat 64 (F + 224) → s.getReg .x3 = 0x1000#64 → d ≤ 6 →
  s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d →
  ∃ t, Steps signImage s 29 29 t ∧ t.pc = hsP 15 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ PT t F d ∧
    RegsPreserved [.x2, .x5, .x6, .x20] s t ∧ MemEqOutside [(F, F + 168)] s t

/-- Words 220 and 221, and `restore`. -/
def ExitSpec : Prop := ∀ (s0 s : MachineState) (F : Nat), Fr F → s.pc = hsP 220 → s0.getReg .x2 = BitVec.ofNat 64 (F + 224) → s.getReg .x2 = BitVec.ofNat 64 F → Sv s0 s F →
  RegsPreserved (.x2 :: allClob) s0 s →
  ∃ t, Steps signImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a

end ShrincsGolfCandidate.S2769.Machine.HtS
