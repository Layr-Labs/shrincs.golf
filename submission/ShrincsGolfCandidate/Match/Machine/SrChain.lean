-- PiHiker, modified 2026-12-15. Propagate the two possible values of the duplicate field to a sort backend.
-- Based on @rayonx PR 942 and PiHiker PR 940, Layr-Labs/shrincs.golf (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.SearchUP

section E1SrShared

/-!
# Tree search `ms_search`: shared predicates of all parts, and the simulation with a budget

* `SrAt image b`: the routines of the search, `ms_search` at `b`. The distances are the same in sign and keygen.
* `Tab`: numbers of one call (table, frame, heap). `TabOK`: what the proofs need of them, apart from any state. `Env`: registers and memory that no part changes.
* `LazyAt T s t i rd st`: subtree `t` at heap node `i` with memory `st`; the parent has read (linked) the first `rd` entries of `i`. In the lazy phase `rd` is always
  the number of entries. Phase 2 adds entries that are not linked yet.
* `DoneAt T s i es nF us`: one node after the second phase.
* Every write of a part is in `Scr` (hash buffer, frame words) or in `Own T j` for a node `j`. `TabOK.sep`: no address belongs to two nodes.
* `Amt`: `SimRun` with a budget; what one part leaves over is for the next one.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-! ### The table area -/

/-- First and last address of the bucket tables. These are numerals, so `omega` sees them. -/
scoped notation "srTabLo" => (0x5b8000 : Nat)
scoped notation "srTabHi" => (0xdd3000 : Nat)
/-- End of the entries: the second sort array `MS_SB` lies from here to `srTabLo` (task 45). -/
scoped notation "srEntHi" => (0x58c000 : Nat)
example : MS_TAB = srTabLo ∧ MS_TAB_END = srTabHi := ⟨rfl, rfl⟩
example : MS_ENT_END = srEntHi ∧ MS_SB = srEntHi := ⟨rfl, rfl⟩

/-! ### Code -/

/-- Cold slices of `CODE_ms_fix`: the 106 words live on Tree 3 (`s4 = 412`) unconditionally,
and the 22 dead words (`2..3` for `s4 ≠ 412`; `15..19, 31..35, 47..51, 63..67` for `s4 = 992`)
only when `dead` holds. -/
structure FixCold (image : Image) (b : Word) (dead : Prop := True) : Prop where
  c0  : CodeAt image (ad b 0)  ((CODE_ms_fix.drop 0).take 2)
  c2  : dead → CodeAt image (ad b 2)  ((CODE_ms_fix.drop 2).take 2)
  c4  : CodeAt image (ad b 4)  ((CODE_ms_fix.drop 4).take 11)
  c15 : dead → CodeAt image (ad b 15) ((CODE_ms_fix.drop 15).take 5)
  c20 : CodeAt image (ad b 20) ((CODE_ms_fix.drop 20).take 11)
  c31 : dead → CodeAt image (ad b 31) ((CODE_ms_fix.drop 31).take 5)
  c36 : CodeAt image (ad b 36) ((CODE_ms_fix.drop 36).take 11)
  c47 : dead → CodeAt image (ad b 47) ((CODE_ms_fix.drop 47).take 5)
  c52 : CodeAt image (ad b 52) ((CODE_ms_fix.drop 52).take 11)
  c63 : dead → CodeAt image (ad b 63) ((CODE_ms_fix.drop 63).take 5)
  c68 : CodeAt image (ad b 68) ((CODE_ms_fix.drop 68).take 60)

theorem FixCold.ofCodeAt {image : Image} {b : Word} {dead : Prop}
    (h : CodeAt image b CODE_ms_fix) : FixCold image b dead :=
  ⟨CodeAt.sub h 0 2 (by decide), fun _ => CodeAt.sub h 2 2 (by decide),
   CodeAt.sub h 4 11 (by decide), fun _ => CodeAt.sub h 15 5 (by decide),
   CodeAt.sub h 20 11 (by decide), fun _ => CodeAt.sub h 31 5 (by decide),
   CodeAt.sub h 36 11 (by decide), fun _ => CodeAt.sub h 47 5 (by decide),
   CodeAt.sub h 52 11 (by decide), fun _ => CodeAt.sub h 63 5 (by decide),
   CodeAt.sub h 68 60 (by decide)⟩

/-- Cold code regions shared by keygen and signer (omits hot `hout_nodem`, `hash_merge_m`, and stub `ms_f[31..32]`). -/
structure SrCold (image : Image) (b : Word) (dead : Prop := True) : Prop where
  go : CodeAt image (b - 64#64) CODE_ms_go
  base : CodeAt image (ad b 361) CODE_ms_base
  kids : CodeAt image (ad b 366) CODE_ms_kids
  htip : CodeAt image (ad b 396) (if b = SG_PC_ms_search then CODE_SG_ms_htip else CODE_ms_htip)
  site : b = SG_PC_ms_search ∨ b = KG_PC_ms_search
  fix : FixCold image (if b = SG_PC_ms_search then SG_PC_ms_fix else KG_PC_ms_fix) dead
  pad : CodeAt image (if b = SG_PC_ms_search then SG_PC_tip_pad else KG_PC_tip_pad)
    (if b = SG_PC_ms_search then CODE_SG_tip_pad else CODE_KG_tip_pad)
  append : CodeAt image (ad b 420) CODE_ms_append
  link : CodeAt image (ad b 434) CODE_ms_link
  mark : CodeAt image (ad b 467) CODE_ms_mark
  pair : CodeAt image (ad b 573) CODE_ms_pair
  next : CodeAt image (ad b 583) CODE_ms_next_pair
  read : CodeAt image (ad b 601) CODE_ms_read
  few29 : b = SG_PC_ms_search → CodeAt image (ad SG_PC_ms_f 29) ((CODE_SG_ms_f.drop 29).take 2)
  few107 : b = SG_PC_ms_search → CodeAt image (ad SG_PC_ms_f 107) ((CODE_SG_ms_f.drop 107).take 2)
  few128 : b = SG_PC_ms_search → CodeAt image (ad SG_PC_ms_f 128) ((CODE_SG_ms_f.drop 128).take 4)
  few167 : b = SG_PC_ms_search → CodeAt image (ad SG_PC_ms_f 167) ((CODE_SG_ms_f.drop 167).take 1)

/-- `go`: the four detours of `ms_search`, 16 words before it. -/
structure SrShared (image : Image) (b : Word) : Prop where
  go : CodeAt image (b - 64#64) CODE_ms_go
  base : CodeAt image (ad b 361) CODE_ms_base
  kids : CodeAt image (ad b 366) CODE_ms_kids
  htip : CodeAt image (ad b 396) (if b = SG_PC_ms_search then CODE_SG_ms_htip else CODE_ms_htip)
  site : b = SG_PC_ms_search ∨ b = KG_PC_ms_search
  fix : CodeAt image (if b = SG_PC_ms_search then SG_PC_ms_fix else KG_PC_ms_fix) CODE_ms_fix
  pad : CodeAt image (if b = SG_PC_ms_search then SG_PC_tip_pad else KG_PC_tip_pad)
    (if b = SG_PC_ms_search then CODE_SG_tip_pad else CODE_KG_tip_pad)
  few : CodeAt image (if b = SG_PC_ms_search then SG_PC_ms_f else KG_PC_ms_f)
    (if b = SG_PC_ms_search then CODE_SG_ms_f else CODE_KG_ms_f)
  append : CodeAt image (ad b 420) CODE_ms_append
  link : CodeAt image (ad b 434) CODE_ms_link
  mark : CodeAt image (ad b 467) CODE_ms_mark
  pair : CodeAt image (ad b 573) CODE_ms_pair
  next : CodeAt image (ad b 583) CODE_ms_next_pair
  read : CodeAt image (ad b 601) CODE_ms_read
  hout : CodeAt image (ad b 643) CODE_hout_nodem
  merge : CodeAt image (ad b 656) CODE_hash_merge_m

theorem SrShared.toSrCold {image : Image} {b : Word} (h : SrShared image b) : SrCold image b :=
  ⟨h.go, h.base, h.kids, h.htip, h.site, FixCold.ofCodeAt h.fix, h.pad, h.append, h.link, h.mark, h.pair, h.next, h.read,
   fun hb => by have hf := h.few; simp only [if_pos hb] at hf; exact CodeAt.sub hf 29 2 (by decide),
   fun hb => by have hf := h.few; simp only [if_pos hb] at hf; exact CodeAt.sub hf 107 2 (by decide),
   fun hb => by have hf := h.few; simp only [if_pos hb] at hf; exact CodeAt.sub hf 128 4 (by decide),
   fun hb => by have hf := h.few; simp only [if_pos hb] at hf; exact CodeAt.sub hf 167 1 (by decide)⟩

/-- Cold signer search regions (omits hot slot 222 = `search[0]`, `hout`, `merge`, and stub `ms_f[31..32]`). -/
structure SrColdSign (image : Image) (b : Word) (dead : Prop := True) : Prop extends SrCold image b dead where
  search : CodeAt1 image b CODE_SG_ms_search
  hjoin : CodeAt image (ad b 381) CODE_SG_ms_hjoin
  twinsPre : CodeAt image (ad b 495) (CODE_SG_ms_twins.take 6)

/-- The signer has separate detours for F joining, twin checks and picking. -/
structure SrAt (image : Image) (b : Word) : Prop extends SrShared image b where
  search : CodeAt image b CODE_ms_search
  hjoin : CodeAt image (ad b 381) CODE_ms_hjoin
  twins : CodeAt image (ad b 495) CODE_ms_twins

structure SrAtSign (image : Image) (b : Word) : Prop extends SrShared image b where
  search : CodeAt image b CODE_SG_ms_search
  hjoin : CodeAt image (ad b 381) CODE_SG_ms_hjoin
  twins : CodeAt image (ad b 495) CODE_SG_ms_twins

theorem SrAtSign.toSrColdSign {image : Image} {b : Word} (h : SrAtSign image b) : SrColdSign image b :=
  ⟨h.toSrShared.toSrCold, CodeAt.toCodeAt1 h.search, h.hjoin,
    by simpa [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using CodeAt.sub h.twins 0 6 (by decide)⟩

namespace TopE

theorem srAt_sign : SrAtSign signImage SG_PC_ms_search :=
  ⟨⟨codeAt_SG_ms_go, codeAt_SG_ms_base, codeAt_SG_ms_kids, codeAt_SG_ms_htip,
    Or.inl rfl, codeAt_SG_ms_fix, codeAt_SG_tip_pad, codeAt_SG_ms_f, codeAt_SG_ms_append, codeAt_SG_ms_link, codeAt_SG_ms_mark, codeAt_SG_ms_pair, codeAt_SG_ms_next_pair,
    codeAt_SG_ms_read, codeAt_SG_hout_nodem, codeAt_SG_hash_merge_m⟩, codeAt_SG_ms_search, codeAt_SG_ms_hjoin, codeAt_SG_ms_twins⟩
theorem srAt_keygen : SrAt keygenImage KG_PC_ms_search :=
  ⟨⟨codeAt_KG_ms_go, codeAt_KG_ms_base, codeAt_KG_ms_kids, codeAt_KG_ms_htip,
    Or.inr rfl, codeAt_KG_ms_fix, codeAt_KG_tip_pad, codeAt_KG_ms_f, codeAt_KG_ms_append, codeAt_KG_ms_link, codeAt_KG_ms_mark, codeAt_KG_ms_pair, codeAt_KG_ms_next_pair,
    codeAt_KG_ms_read, codeAt_KG_hout_nodem, codeAt_KG_hash_merge_m⟩, codeAt_KG_ms_search, codeAt_KG_ms_hjoin, codeAt_KG_ms_twins⟩

end TopE

/-! ### The numbers of one call -/

/-- `w d k`: word `k` of row `d`. By heap node: first entry `eb`, lazy buckets `lb`, usable buckets `ub`, match bits with the sibling `bt`, limit `cap`, hash inputs
`inp` of a nonce node. `F`: stack pointer inside `ms_search`; `tb`: table; `hp`: heap; `x2`: second hash word. -/
structure Inputs where
  ends : List (List Node) := []
  pairs : Nat → Node × Node := fun _ => (0, 0)

structure Tab where
  tip0 : Nat
  /-- Count of table rows beyond the header and first row. -/
  extra : Nat
  R : Nat
  few : Bool
  w : Nat → Nat → Word
  eb : Nat → Nat
  lb : Nat → Nat
  ub : Nat → Nat
  bt : Nat → Nat
  cap : Nat → Nat
  F : Nat
  tb : Nat
  hp : Nat
  x2 : Word
  inputs : Inputs

namespace Tab
variable (T : Tab)
def inp (i : Nat) := T.inputs.pairs i
/-- Heap nodes of the tree without the root. -/
def Nd (i : Nat) : Prop := 2 ≤ i ∧ i < 2 * T.tip0
/-- Places for entries. -/
def room (i : Nat) : Nat := if i < T.tip0 then 2 * T.cap i else T.R
/-- Row address. -/
def row (i : Nat) : Nat := T.tb + 64 * i.log2
/-- State of a node. -/
def sa (i : Nat) : Nat := 0x110000 + 32 * i
/-- Header and second word of the calls of a node. -/
def hdJ (i : Nat) : Word := (BitVec.ofNat 64 i <<< 16) + T.w i.log2 6
/-- Overrides for shallow leaf pairs. Only tree 3 packs these buckets. -/
def packed (i : Nat) : Prop := T.tip0 = 412 ∧ 206 ≤ i ∧ i < 256
instance (i : Nat) : Decidable (T.packed i) := by unfold packed; infer_instance
def shift (i : Nat) : Word := if T.packed i then 3 else T.w i.log2 5
def bias (i j : Nat) : Word := (if T.packed i then 24720 else 0) + T.w i.log2 j
def capW (i : Nat) : Word :=
  if T.packed i then 12 else if T.tip0 = 992 ∧ 496 ≤ i ∧ i < 512 then 9 else T.w i.log2 2
def mask (i : Nat) : Word :=
  if T.packed i then 0 else if T.tip0 = 992 ∧ 496 ≤ i ∧ i < 512 then 0 else T.w i.log2 3
end Tab

/-- Memory of node `j`: state, entries, both kinds of buckets. -/
def Own (T : Tab) (j a : Nat) : Prop :=
  (Tab.sa j ≤ a ∧ a < Tab.sa j + 32) ∨
  (T.Nd j ∧ ((T.eb j ≤ a ∧ a < T.eb j + 24 * T.room j) ∨ (T.lb j ≤ a ∧ a < T.lb j + 8 * 2 ^ T.bt j) ∨ (T.ub j ≤ a ∧ a < T.ub j + 8 * 2 ^ T.bt j)))

/-- Hash buffer, and the frame words 112 to 143 that the routines use. -/
def Scr (T : Tab) (a : Nat) : Prop := (0x1000 ≤ a ∧ a < 0x1060) ∨ (T.F + 112 ≤ a ∧ a < T.F + 144)

structure TabOK (T : Tab) : Prop where
  tip0 : 2 ≤ T.tip0 ∧ T.tip0 ≤ 1024
  R : 1 ≤ T.R ∧ T.R < 2 ^ 9
  F : T.F % 8 = 0 ∧ srTabHi ≤ T.F ∧ T.F + 144 ≤ MEMORY_BYTES
  tb : T.tb % 8 = 0 ∧ T.tb + 64 * (2 + T.extra) ≤ MEMORY_BYTES
  hp : T.hp % 8 = 0 ∧ T.hp + 64 * T.tip0 ≤ 0x110000
  stageSep : T.hp + 64 * T.tip0 ≤ 0x70000 ∨ 0x88000 ≤ T.hp
  eb : ∀ i, T.Nd i → T.w i.log2 1 * BitVec.ofNat 64 i + T.w i.log2 0 = BitVec.ofNat 64 (T.eb i) ∧ T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ srEntHi
  cap : ∀ i, T.Nd i → T.capW i = BitVec.ofNat 64 (T.cap i) ∧ 1 ≤ T.room i ∧ T.room i < 2 ^ 16
  bt : ∀ i, T.Nd i → T.bt i ≤ 20 ∧ T.bt (i ^^^ 1) = T.bt i ∧ if i < T.tip0 then T.mask i = BitVec.ofNat 64 (2 ^ T.bt i - 1) else T.bt i = 0
  sh : ∀ i, T.Nd i → (T.w i.log2 5).toNat < 64
  lb : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.shift i).toNat) + T.bias i 4 = BitVec.ofNat 64 (T.lb i) ∧ T.lb i % 8 = 0 ∧ srTabLo ≤ T.lb i ∧ T.lb i + 8 * 2 ^ T.bt i ≤ srTabHi
  ub : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.shift i).toNat) + T.bias i 7 = BitVec.ofNat 64 (T.ub i) ∧ T.ub i % 8 = 0 ∧ srTabLo ≤ T.ub i ∧ T.ub i + 8 * 2 ^ T.bt i ≤ srTabHi
  /-- No address belongs to two nodes. The two bucket tables of a node are apart below depth 1 (nodes 2 and 3 use one table for both). -/
  sep : ∀ i j a, 1 ≤ i → i < 2 * T.tip0 → 1 ≤ j → j < 2 * T.tip0 → Own T i a → Own T j a → i = j
  lu : ∀ i, T.Nd i → 4 ≤ i → T.lb i + 8 * 2 ^ T.bt i ≤ T.ub i ∨ T.ub i + 8 * 2 ^ T.bt i ≤ T.lb i
  /-- The table is not in the memory of the search. -/
  tbo : ∀ a, T.tb ≤ a → a < T.tb + 64 * (2 + T.extra) → ¬ Scr T a ∧ (a < 0x110000 ∨ srTabHi ≤ a)
  hpo : 0x1060 ≤ T.hp
  depth : ∀ i, T.Nd i → i.log2 < 2 + T.extra

/-- The HT input is three 32-byte slots per physical leaf. -/
def Staged (T : Tab) (s : MachineState) : Prop :=
  T.few = false → ∀ lf < T.tip0, ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j))
    ((T.inputs.ends.getD lf []).getD j 0)

theorem Staged.frame {T : Tab} {s t : MachineState} (h : Staged T s) (hT : TabOK T)
    (keep : ∀ a, 0x70000 ≤ a → a < 0x88000 → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    Staged T t := by
  intro few lf hl j hj
  have := hT.tip0
  obtain ⟨e0,e1,e2⟩ := h few lf hl j hj
  refine ⟨(keep _ (by omega) (by omega)).trans e0, ?_, ?_⟩
  · rw [ad8] at e1 ⊢; exact (keep _ (by omega) (by omega)).trans e1
  · rw [ad8] at e2 ⊢; exact (keep _ (by omega) (by omega)).trans e2

/-- What stays the same in every part: registers, the table, the inputs of the nonce nodes. -/
structure Env (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s2 : s.getReg .x18 = T.x2
  s3 : s.getReg .x19 = BitVec.ofNat 64 T.hp
  s4 : s.getReg .x20 = BitVec.ofNat 64 T.tip0
  s5 : s.getReg .x21 = BitVec.ofNat 64 T.R
  s6 : s.getReg .x22 = BitVec.ofNat 64 0x110000
  s7 : s.getReg .x23 = if T.few then 127#64 else 0#64
  tab : ∀ d < 2 + T.extra, ∀ k < 8, s.getMem (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) = T.w d k
  inp : Staged T s


/-- The program is at node `i`: s0 and s1. -/
def AtN (T : Tab) (s : MachineState) (i : Nat) : Prop := s.getReg .x8 = BitVec.ofNat 64 i ∧ s.getReg .x9 = BitVec.ofNat 64 (T.row i)
/-- Also s8 and s9. -/
def AtS (T : Tab) (s : MachineState) (i n : Nat) : Prop := AtN T s i ∧ s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) ∧ s.getReg .x25 = BitVec.ofNat 64 n

/-- The query `q` has header `hd` and second word `w1`. -/
def IsAsk (q : Node → Node → Query) (hd w1 : Word) : Prop :=
  ∃ kind layer w i1 i2 st, hd = packHdr0 0 kind layer i1 i2 st 0 ∧ w1 = BitVec.ofNat 64 w ∧ ∀ a b, q a b = wireCircuit 1 le_rfl kind layer w i1 i2 st [a, b]

/-- The HT tip site first computes the row-local index x, then adds the
shallow correction to both the staging index and the header. -/
def TipAsk (T : Tab) (i n : Nat) (q : Node → Node → Query) : Prop :=
  T.few = false ∧ ∃ l tree x lf : Nat, l < 4 ∧ n < 128 ∧ x < 2048 ∧
    T.x2 = BitVec.ofNat 64 tree ∧
    T.w i.log2 6 + (BitVec.ofNat 64 i <<< 16) + 18446744073709551360#64 =
      BitVec.ofNat 64 (256 + l * 4096 + x * 65536) ∧
    lf = x + (x - (i - T.tip0)) ∧ lf < T.tip0 ∧
    (T.inputs.ends.getD lf []).length = 3 ∧
    ∀ a b, q a b = Scheme.Fold.wireFoldLeaf l tree lf n (T.inputs.ends.getD lf [])

/-- Tree `t` sits at heap node `i`, with height `k` and index `x` in the hash calls. -/
def Fits (T : Tab) (c : Ctx) : Tr → Nat → Nat → Nat → Prop
  | .tip r, i, k, x => T.tip0 ≤ i ∧ i < 2 * T.tip0 ∧ r = T.R ∧ c.lv k x = T.inp i ∧ ∀ n < T.R, TipAsk T i n (c.ask k x n)
  | .join b n l r, i, k, x => 1 ≤ i ∧ i < T.tip0 ∧ (i ≠ 1 → n = T.cap i ∧ IsAsk (c.ask k x 0) (T.hdJ i) T.x2) ∧ T.bt (2 * i) = b ∧ l.cap = r.cap ∧
      Fits T c l (2 * i) (k - 1) (2 * x) ∧ Fits T c r (2 * i + 1) (k - 1) (2 * x + 1)

/-! ### Entries, chains, buckets -/

/-- A value below `2 ^ 128` at `a`. -/
def Val (s : MachineState) (a : Nat) (v : Node) : Prop := s.getMem (BitVec.ofNat 64 a) = nodeLo0 v ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 v ∧ nodeHiBit v = 0
/-- Last word of entry `j`. -/
def lw (s : MachineState) (eb j : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).toNat
/-- Its 16-bit field at bit `f`: 32 is `nx`, 48 is `us`. -/
def fld (f : Nat) (s : MachineState) (eb j : Nat) : Nat := lw s eb j / 2 ^ f % 2 ^ 16
def EntAt (s : MachineState) (eb j : Nat) (e : PEnt) : Prop := Val s (eb + 24 * j) e.v ∧ lw s eb j % 2 ^ 32 = e.li + 2 ^ 16 * e.ri ∧ e.li < 2 ^ 16 ∧ e.ri < 2 ^ 16
def EntsAt (s : MachineState) (eb : Nat) (es : List PEnt) : Prop := ∀ j < es.length, EntAt s eb j (es.getD j default)

/-- First index + 1, or 0. -/
def hd1 : List Nat → Nat
  | [] => 0
  | j :: _ => j + 1
def Chain (f : Nat) (s : MachineState) (eb : Nat) : List Nat → Prop
  | [] => True
  | j :: l => fld f s eb j = hd1 l ∧ Chain f s eb l
def Bkt (f : Nat) (s : MachineState) (a eb : Nat) (l : List Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 (hd1 l + 2 ^ 32 * hd1 l.reverse) ∧ Chain f s eb l
/-- The entries of `L` with bucket number `x`. -/
def inB (b : Nat) (es : List PEnt) (L : List Nat) (x : Nat) : List Nat := L.filter fun j => (es.getD j default).v.toNat % 2 ^ b == x
def Bkts (f : Nat) (s : MachineState) (a eb b : Nat) (es : List PEnt) (L : List Nat) : Prop := ∀ x < 2 ^ b, Bkt f s (a + 8 * x) eb (inB b es L x)

/-- Some other entry has the value of entry `j`. -/
def Twin (es : List PEnt) (j : Nat) : Prop := 1 < (es.map PEnt.v).count (es.getD j default).v

/-! ### The memory of a node -/

/-- Node `i` in and after the lazy phase; `rd` entries are linked. `us` is 0, or 1 at a twin (`ms_twins` in `m1_row`). -/
structure NodeL (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  us : ∀ j < es.length, fld 48 s (T.eb i) j = 0 ∨ fld 48 s (T.eb i) j = 1 ∧ Twin es j
  bk : Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

/-- The pairs `q` wait at node `i` after `st` half-steps: last read entry, then the partners in the list of the sibling. -/
def WaitAt (T : Tab) (s : MachineState) (i st : Nat) (q : List (Nat × Nat)) : Prop :=
  ∃ e ps, q = ps.map (fun j => if st % 2 = 1 then (e, j) else (j, e)) ∧ s.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 e ∧
    s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 ps) ∧ Chain 32 s (T.eb (2 * i + st % 2)) ps

/-- `rd` is for the parent of `i`. The root has no entries of its own: `NodeL` only below it. -/
def LazyAt (T : Tab) (s : MachineState) : Tr → Nat → Nat → PSt → Prop
  | .tip r, i, rd, .tip es => NodeL T s i rd es ∧ es.length ≤ r ∧ ∀ e ∈ es, e.li = 0 ∧ e.ri = 0
  | .join _ _ tl tr, i, rd, .join es l r st q => (i ≠ 1 → NodeL T s i rd es) ∧
      s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st ∧ WaitAt T s i st q ∧
      (∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length) ∧ (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧
      LazyAt T s tl (2 * i) (min ((st + 1) / 2) l.es.length) l ∧ LazyAt T s tr (2 * i + 1) (min (st / 2) r.es.length) r
  | _, _, _, _ => False

/-- Lazy phase only: every entry has been read, and no list is above its limit. -/
def Even : Tr → PSt → Prop
  | .tip r, .tip es => es.length ≤ r
  | .join _ n tl tr, .join es l r st _ => es.length ≤ n ∧ l.es.length = (st + 1) / 2 ∧ r.es.length = st / 2 ∧ Even tl l ∧ Even tr r
  | _, _ => False

/-- Node `i` after the second phase: entries, length `nF` of the complete list, and the usable entries `us` in the usable buckets. -/
structure DoneAt (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  full : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF
  room : es.length ≤ T.room i
  le : nF ≤ es.length
  ents : EntsAt s (T.eb i) es
  lt : ∀ j ∈ us, j < es.length
  bk : Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us

/-! ### What a part may change -/

/-- `j` is in the subtree of `i`. -/
def Sub (i j : Nat) : Prop := ∃ k, j / 2 ^ k = i
/-- Only scratch memory and the memory of nodes in `S` changed. -/
def Chg (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a → (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ Own T j a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-! ### Simulation with a budget -/

/-- At most `K` steps; the postcondition gets the own cycles `k` that were used (also a bound for the steps), and the blocks. -/
def Amt (image : Image) (s : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat) (Q : MachineState → α → Nat → Nat → Prop) : Prop :=
  SimRun image s i K fun t a c => ∃ k ≤ K, c.steps ≤ k ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + k ∧ Q t a k c.blocks

variable {image : Image} {α β : Type} {s t : MachineState}

theorem Amt.mono {i : OracleComp HashSpec α} {K K' : Nat} {Q Q' : MachineState → α → Nat → Nat → Prop} (h : Amt image s i K Q) (hK : K ≤ K')
    (hQ : ∀ t a k n, k ≤ K → Q t a k n → Q' t a k n) : Amt image s i K' Q' :=
  SimRun.conseq h hK fun t a _ ⟨k, h0, h1, h2, h3⟩ _ => ⟨k, h0.trans hK, h1, h2, hQ t a k _ h0 h3⟩

theorem Amt.pure {a : α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} (h : Q s a 0 0) : Amt image s (pure a) K Q :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq (Nat.zero_le K) fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨0, Nat.zero_le _, le_rfl, by simp, h⟩

theorem Amt.steps {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} (hs : Steps image s n cyc t) (h1 : n ≤ k1)
    (h2 : cyc ≤ k1) (h : Amt image t i K fun u a k m => Q u a (k1 + k) m) : Amt image s i (k1 + K) Q :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨k, h3, h4, h5, hq⟩, _, hc⟩ _ => by
    subst hc; exact ⟨k1 + k, by omega, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega, by simpa [ExecCost.add] using hq⟩

/-- The second part may use all that the first part left of `M`. -/
theorem Amt.bind {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K M : Nat} {P : MachineState → α → Nat → Nat → Prop}
    {Q : MachineState → β → Nat → Nat → Prop} (h : Amt image s i K P) (hK : K ≤ M)
    (h' : ∀ t a k m, k ≤ K → P t a k m → Amt image t (j a) (M - k) fun u b k' m' => Q u b (k + k') (m + m')) : Amt image s (i >>= j) M Q := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h fuel (hK.trans hfuel) (fun a => j a >>= cont) R
  rintro t a c₁ ⟨⟨k, k0, k1, k2, hp⟩, o₁⟩ hst₁
  apply h' t a k _ k0 hp (fuel - c₁.steps) (by omega) cont
    (fun e b tb tc => R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tb) (c₁.calls + tc))
  rintro u b c₂ ⟨⟨k', l0, l1, l2, hq⟩, o₂⟩ hst₂
  have hc := hcont u b (c₁.add c₂) ⟨⟨k + k', by omega, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, Nat.mul_add]; omega, hq⟩, o₁.bind o₂⟩
    (by simp only [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g x y hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

/-- Back to the form of the other routines. -/
theorem Amt.run {i : OracleComp HashSpec α} {K B : Nat} {Q : MachineState → α → Nat → Nat → Prop} (h : Amt image s i K Q) (hB : ∀ t a k m, Q t a k m → m ≤ B) :
    SimRun image s i K fun t a c => (∃ k m, k ≤ K ∧ Q t a k m) ∧ S2795.Machine.Specs.Cost c K B :=
  SimRun.conseq h le_rfl fun t a c ⟨k, h0, _, h2, h3⟩ _ => ⟨⟨k, _, h0, h3⟩, by omega, hB _ _ _ _ h3⟩

/-! ### Memory predicate for a search table (`TabM`) and backend-parameterized budget (`AmtI`) -/

/-- Memory predicate satisfied by all regions a search on table `T` accesses:
workspace `< srTabHi`, the 144-byte stack frame at `T.F`, and the table rows at `T.tb`. -/
structure TabM (M : MemPred) (T : Tab) : Prop where
  lo : LoM M
  F : ∀ o w, o + w ≤ 144 → M (T.F + o) w
  tb : ∀ o w, o + w ≤ 64 * (2 + T.extra) → M (T.tb + o) w

theorem tabM_any (T : Tab) : TabM M_any T :=
  ⟨loM_any, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem tabM_vm {T : Tab}
    (hF : T.F + 144 ≤ VmSafe.VM_LO ∨ VmSafe.VM_HI ≤ T.F)
    (htb : T.tb + 64 * (2 + T.extra) ≤ VmSafe.VM_LO ∨ VmSafe.VM_HI ≤ T.tb) :
    TabM M_vm T :=
  ⟨loM_vm,
   fun o w ho => hF.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)),
   fun o w ho => htb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))⟩

theorem TabM.okLo {M : MemPred} {T : Tab} (hM : TabM M T) {x : Nat} (h8 : x % 8 = 0) (hx : x + 8 ≤ srTabHi) :
    OkM M (BitVec.ofNat 64 x) :=
  okM_lo hM.lo h8 hx

theorem TabM.okF {M : MemPred} {T : Tab} (hT : TabOK T) (hM : TabM M T) {o : Nat} (h8 : o % 8 = 0) (ho : o + 8 ≤ 144) :
    OkM M (BitVec.ofNat 64 (T.F + o)) := by
  have hF := hT.F
  exact okM (by omega) (by omega) (hM.F o 8 ho)

theorem TabM.okTb {M : MemPred} {T : Tab} (hT : TabOK T) (hM : TabM M T) {o : Nat} (h8 : o % 8 = 0) (ho : o + 8 ≤ 64 * (2 + T.extra)) :
    OkM M (BitVec.ofNat 64 (T.tb + o)) := by
  have htb := hT.tb
  exact okM (by omega) (by omega) (hM.tb o 8 ho)

theorem TabM.okRow {M : MemPred} {T : Tab} (hT : TabOK T) (hM : TabM M T) {i k : Nat} (hi : T.Nd i) (hk : k < 8) :
    OkM M (BitVec.ofNat 64 (T.row i + 8 * k)) := by
  have h1 := hT.depth i hi
  have h2 := hT.tb
  have e : T.row i + 8 * k = T.tb + (64 * i.log2 + 8 * k) := by unfold Tab.row; omega
  rw [e]
  exact hM.okTb hT (by omega) (by omega)

theorem LoM.mHash_hbuf {M : MemPred} (hlo : LoM M) {s : MachineState}
    (h10 : s.getReg .x10 = 0x1000#64) (h11 : (s.getReg .x11).toNat ≤ 64) (h12 : s.getReg .x12 = 0x1040#64) :
    MHash M s := by
  refine ⟨hlo _ _ ?_, hlo _ _ ?_⟩
  · rw [h10]; simp only [BitVec.toNat_ofNat]; omega
  · rw [h12]; simp only [BitVec.toNat_ofNat]; omega

/-- Backend-parameterized version of `Amt`. Note `AmtI SimImpl.plain` is definitionally `Amt`. -/
def AmtI {M : MemPred} (I : SimImpl M) (image : Image) (s : MachineState) {α : Type}
    (i : OracleComp HashSpec α) (K : Nat) (Q : MachineState → α → Nat → Nat → Prop) : Prop :=
  I.Run image s i K fun t a c => ∃ k ≤ K, c.steps ≤ k ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + k ∧ Q t a k c.blocks

theorem AmtI.ofAmt {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop}
    (h : Amt image s i K Q) : AmtI SimImpl.plain image s i K Q := h

theorem AmtI.toAmt {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop}
    (h : AmtI SimImpl.plain image s i K Q) : Amt image s i K Q := h

theorem AmtI.toPlain {M : MemPred} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop}
    (h : AmtI (SimImpl.mem M) image s i K Q) : Amt image s i K Q := h.toSimRun

theorem AmtI.mono {M : MemPred} {I : SimImpl M} {i : OracleComp HashSpec α} {K K' : Nat}
    {Q Q' : MachineState → α → Nat → Nat → Prop} (h : AmtI I image s i K Q) (hK : K ≤ K')
    (hQ : ∀ t a k n, k ≤ K → Q t a k n → Q' t a k n) : AmtI I image s i K' Q' :=
  I.conseq h hK fun t a _ ⟨k, h0, h1, h2, h3⟩ _ => ⟨k, h0.trans hK, h1, h2, hQ t a k _ h0 h3⟩

theorem AmtI.pure {M : MemPred} {I : SimImpl M} {a : α} {K : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} (h : Q s a 0 0) : AmtI I image s (pure a) K Q :=
  I.conseq (I.of_steps_val a (MSteps.refl s)) (Nat.zero_le K) fun t b c ⟨ht, hb, hc⟩ _ => by
    subst ht hb hc; exact ⟨0, Nat.zero_le _, le_rfl, by simp, h⟩

theorem AmtI.steps {M : MemPred} {I : SimImpl M} {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} (hs : MSteps M image s n cyc t) (h1 : n ≤ k1)
    (h2 : cyc ≤ k1) (h : AmtI I image t i K fun u a k m => Q u a (k1 + k) m) : AmtI I image s i (k1 + K) Q :=
  I.conseq (I.steps_then hs h) (by omega) fun u a c ⟨c', ⟨k, h3, h4, h5, hq⟩, _, hc⟩ _ => by
    subst hc; exact ⟨k1 + k, by omega, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega, by simpa [ExecCost.add] using hq⟩

theorem AmtI.inv {M : MemPred} {I : SimImpl M} {i : OracleComp HashSpec α} {K : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : AmtI I image s i K Q) (hP : PathInv P i) :
    AmtI I image s i K fun t a k m => Q t a k m ∧ P a :=
  I.conseq (I.inv h hP) le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, hp⟩ _ => ⟨k, h0, h1, h2, h3, hp⟩

theorem AmtI.bind {M : MemPred} {I : SimImpl M} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β}
    {K M' : Nat} {P : MachineState → α → Nat → Nat → Prop} {Q : MachineState → β → Nat → Nat → Prop}
    (h : AmtI I image s i K P) (hK : K ≤ M')
    (h' : ∀ t a k m, k ≤ K → P t a k m → AmtI I image t (j a) (M' - k) fun u b k' m' => Q u b (k + k') (m + m')) :
    AmtI I image s (i >>= j) M' Q := by
  have hb := I.bind_var (m₂ := fun _ _ c₁ => M' - c₁.steps)
    (P₂ := fun _ _ c₁ u b c₂ =>
      ∃ k ≤ K, c₁.steps ≤ k ∧ c₁.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c₁.blocks + k ∧
      ∃ k' ≤ M' - k, c₂.steps ≤ k' ∧ c₂.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c₂.blocks + k' ∧
        Q u b (k + k') (c₁.blocks + c₂.blocks))
    h hK (fun _ _ c₁ _ hst => by omega) fun t a c₁ ⟨k, k0, k1, k2, hp⟩ _ =>
      I.conseq (h' t a k c₁.blocks k0 hp) (by omega) fun u b c₂ ⟨k', l0, l1, l2, hq⟩ _ =>
        ⟨k, k0, k1, k2, k', l0, l1, l2, hq⟩
  exact I.conseq hb le_rfl fun u b c ⟨_, _, c₁, c₂, _, _, ⟨k, k0, k1, k2, k', l0, l1, l2, hq⟩, _, hc⟩ _ => by
    subst hc
    exact ⟨k + k', by omega, by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add, Nat.mul_add]; omega, hq⟩

theorem AmtI.run {M : MemPred} {I : SimImpl M} {i : OracleComp HashSpec α} {K B : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} (h : AmtI I image s i K Q)
    (hB : ∀ t a k m, Q t a k m → m ≤ B) :
    I.Run image s i K fun t a c => (∃ k m, k ≤ K ∧ Q t a k m) ∧ S2795.Machine.Specs.Cost c K B :=
  I.conseq h le_rfl fun t a c ⟨k, h0, _, h2, h3⟩ _ => ⟨⟨k, _, h0, h3⟩, by omega, hB _ _ _ _ h3⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrShared

section E1SrCall

/-!
# Tree search: calls between the routines, `ms_base`, `ms_twins`, and the statements of part 2

Proved here: `callS`, `base_spec`, `twins_spec`. The other small routines are stated at the end, as propositions about one image, base and table: `KidsSpec`, `AppendSpec`,
`LinkSpec`, `PairSpec`, `NextSpec`, `NextEnd`, `ReadSpec`. **Use them as hypotheses until `SrChain*.lean` proves them** (`kids_spec : KidsSpec image b T` and so on).
`ms_mark` is in `SrBatchLoop.lean` (part 5), `ms_hjoin` and `ms_htip` in `SrLazyHash.lean` (part 3).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

theorem adAdd (b : Word) (i j : Nat) : ad (ad b i) j = ad b (i + j) := by
  unfold ad; rw [BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]

/-- A return address inside the code is even. -/
theorem adEven {code : List (BitVec 32)} (hc : CodeAt image b code) (i : Nat) : ad b i &&& ~~~1#64 = ad b i :=
  S2795.Machine.MemPreds.bv_and_not_one_of_even (by
    have h4 : b.toNat % 4 = 0 := hc.2.1
    rw [ad, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem adEven1 {code : List (BitVec 32)} (hc : CodeAt1 image b code) (i : Nat) : ad b i &&& ~~~1#64 = ad b i :=
  S2795.Machine.MemPreds.bv_and_not_one_of_even (by
    have h4 : b.toNat % 4 = 0 := hc.2.1
    rw [ad, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- `jal ra` at instruction `i` of a routine at `b` (`MSteps`). -/
theorem callSM {M : MemPred} {code : List (BitVec 32)} {off : BitVec 21} {w : BitVec 32} {i : Nat} (hc : CodeAt image b code) (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = ad b i) :
    ∃ t, MSteps M image s 1 1 t ∧ t.pc = ad b i + signExtend21 off ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, MSteps.of_jal_ra (off := off) ((CodeAt.fetch_at hc i w hw s hpc).trans hd), by rw [← hpc]; rfl, ?_, fun r hr => ?_, fun a => rfl⟩
  · rw [← adAdd b i 1, ← hpc]; rfl
  · rw [MachineState.getReg_setPC]
    have : r ≠ .x1 := by simpa using hr
    cases r <;> first | rfl | exact absurd rfl this

/-- `jal ra` at instruction `i ≥ 1` of a `CodeAt1` routine at `b` (`MSteps`). -/
theorem callSM1 {M : MemPred} {code : List (BitVec 32)} {off : BitVec 21} {w : BitVec 32} {i : Nat}
    (hc : CodeAt1 image b code) (hi : 1 ≤ i) (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = ad b i) :
    ∃ t, MSteps M image s 1 1 t ∧ t.pc = ad b i + signExtend21 off ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, MSteps.of_jal_ra (off := off) ((hc.fetch_at i w hi hw s hpc).trans hd), by rw [← hpc]; rfl, ?_, fun r hr => ?_, fun a => rfl⟩
  · rw [← adAdd b i 1, ← hpc]; rfl
  · rw [MachineState.getReg_setPC]
    have : r ≠ .x1 := by simpa using hr
    cases r <;> first | rfl | exact absurd rfl this

/-- `jal ra` at instruction `i` of a routine at `b`. -/
theorem callS {code : List (BitVec 32)} {off : BitVec 21} {w : BitVec 32} {i : Nat} (hc : CodeAt image b code) (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = ad b i) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = ad b i + signExtend21 off ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, hs, rest⟩ := callSM (M := M_any) hc hw hd s hpc
  exact ⟨t, hs.toSteps, rest⟩

/-- Cold HT code (omits hot slot 222 = `search[0]`, `hout`, `merge`, and stub `ms_f[31..32]`). -/
structure WalkCold (image : Image) (b : Word) (T : Tab) (d : Nat) (dead : Prop := True) : Prop extends SrCold image b dead where
  search : CodeAt1 image b (CODE_ms_search.take 101)
  path : (SrAt image b ∧ d = 0) ∨ (SrColdSign image b dead ∧ b = SG_PC_ms_search ∧ T.few = false ∧ d = 3)

/-- Shared HT code. The signer takes three extra instructions at each
of the three dispatch sites. The branch is safe only with x23 clear. -/
structure WalkAt (image : Image) (b : Word) (T : Tab) (d : Nat) : Prop extends SrShared image b where
  search : CodeAt image b (CODE_ms_search.take 101)
  path : (SrAt image b ∧ d = 0) ∨ (SrAtSign image b ∧ b = SG_PC_ms_search ∧ T.few = false ∧ d = 3)

variable {T : Tab} {d : Nat} {dead : Prop}

theorem WalkAt.toCold (hc : WalkAt image b T d) : WalkCold image b T d :=
  ⟨hc.toSrShared.toSrCold, CodeAt.toCodeAt1 hc.search,
    hc.path.elim Or.inl (fun ⟨h, h1, h2, h3⟩ => Or.inr ⟨h.toSrColdSign, h1, h2, h3⟩)⟩

theorem SrAt.walk (hc : SrAt image b) (T : Tab) : WalkAt image b T 0 :=
  ⟨hc.toSrShared, by simpa using CodeAt.sub hc.search 0 101 (by decide), Or.inl ⟨hc, rfl⟩⟩

theorem SrColdSign.walkCold {dead : Prop} (hc : SrColdSign image SG_PC_ms_search dead) (hf : T.few = false) :
    WalkCold image SG_PC_ms_search T 3 dead :=
  ⟨hc.toSrCold, by
    have H := hc.search.take 101
    have heq : CODE_SG_ms_search.take 101 = CODE_ms_search.take 101 := by decide
    rwa [heq] at H, Or.inr ⟨hc, rfl, hf, rfl⟩⟩

theorem SrAtSign.walk (hc : SrAtSign image SG_PC_ms_search) (hf : T.few = false) :
    WalkAt image SG_PC_ms_search T 3 :=
  ⟨hc.toSrShared, by
    have H := CodeAt.sub hc.search 0 101 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at H
    exact H, Or.inr ⟨hc, rfl, hf, rfl⟩⟩

theorem WalkCold.fee (hc : WalkCold image b T d dead) : d = 0 ∨ d = 3 :=
  hc.path.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2.2.2)

theorem WalkAt.fee (hc : WalkAt image b T d) : d = 0 ∨ d = 3 := hc.toCold.fee

private theorem jmpM {M : MemPred} {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt image a code) (hw : code[j]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (s : MachineState) (hp : s.pc = ad a j) (hz : ad a j + signExtend21 off = z) :
    MSteps M image s 1 1 (s.setPC z) := by
  have st := MSteps.of_jal (M := M) (rd := .x0) ((CodeAt.fetch_at hc j w hw s hp).trans hd)
  have h0 : s.setReg .x0 (s.pc + 4#64) = s := by cases s; rfl
  rw [h0, hp, hz] at st
  exact st

private theorem jmpM1 {M : MemPred} {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt1 image a code) (hj : 1 ≤ j) (hw : code[j]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (s : MachineState) (hp : s.pc = ad a j) (hz : ad a j + signExtend21 off = z) :
    MSteps M image s 1 1 (s.setPC z) := by
  have st := MSteps.of_jal (M := M) (rd := .x0) ((hc.fetch_at j w hj hw s hp).trans hd)
  have h0 : s.setReg .x0 (s.pc + 4#64) = s := by cases s; rfl
  rw [h0, hp, hz] at st
  exact st

private theorem ifHTM {M : MemPred} {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {off : BitVec 13}
    (hc : CodeAt image a code) (hw : code[j]? = some w)
    (hd : decodeInstruction w = some (.base (.BEQ .x23 .x0 off)))
    (s : MachineState) (hp : s.pc = ad a j) (hz : ad a j + signExtend13 off = z)
    (hf : s.getReg .x23 = 0#64) :
    MSteps M image s 1 1 (s.setPC z) := by
  refine MSteps.step ((CodeAt.fetch_at hc j w hw s hp).trans hd) ?_ trivial (MSteps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, hz, hf,
    show s.getReg .x0 = 0#64 from rfl]

private theorem zero17M {M : MemPred} {a : Word} {code : List (BitVec 32)} {j : Nat}
    (hc : CodeAt image a code) (hw : code[j]? = some 0x00000893#32)
    (s : MachineState) (hp : s.pc = ad a j) :
    MSteps M image s 1 1 ((s.setReg .x17 0#64).setPC (ad a (j+1))) := by
  have hf : fetch image s = some (.base (.ADDI .x17 .x0 0)) := (CodeAt.fetch_at hc j _ hw s hp).trans rfl
  refine MSteps.step hf ?_ trivial (MSteps.refl _)
  rw [← adAdd, ← hp]
  rfl

theorem WalkCold.zeroM {M : MemPred} (hc : WalkCold image b T d dead) (s : MachineState) (hp : s.pc = ad (ad b 495) 3)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) :
    MSteps M image s (1+d) (1+d) ((s.setReg .x17 0#64).setPC (ad (ad b 495) 4)) := by
  rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
  · exact zero17M (j := 3) h.twins rfl s hp
  have h128 := h.few128 rfl
  have h167 := h.few167 rfl
  have j := jmpM (M := M) (j := 3) (z := ad SG_PC_ms_f 130) h.twinsPre rfl rfl s hp rfl
  have a := zero17M (M := M) (j := 2) h128 rfl _ (show (s.setPC (ad SG_PC_ms_f 130)).pc = ad (ad SG_PC_ms_f 128) 2 from rfl)
  have c := ifHTM (M := M) (j := 3) (z := ad SG_PC_ms_f 167) h128 rfl rfl
    (((s.setPC (ad SG_PC_ms_f 130)).setReg .x17 0#64).setPC (ad (ad SG_PC_ms_f 128) 3)) rfl rfl
    (flag.trans (by rw [f]; rfl))
  exact ((j.trans a).trans c).trans (jmpM (M := M) (j := 0) h167 rfl rfl _ rfl rfl)

theorem WalkAt.zero (hc : WalkAt image b T d) (s : MachineState) (hp : s.pc = ad (ad b 495) 3)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) :
    Steps image s (1+d) (1+d) ((s.setReg .x17 0#64).setPC (ad (ad b 495) 4)) :=
  (hc.toCold.zeroM (M := M_any) s hp flag).toSteps

private theorem load12M {M : MemPred} {a : Word} {code : List (BitVec 32)} {j : Nat}
    (hc : CodeAt image a code) (hw : code[j]? = some 0x00053603#32)
    (s : MachineState) (hp : s.pc = ad a j) (ok : OkM M (s.getReg .x10)) :
    MSteps M image s 1 1 ((s.setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad a (j+1))) := by
  have hf : fetch image s = some (.base (.LD .x12 .x10 0)) := (CodeAt.fetch_at hc j _ hw s hp).trans rfl
  have hm : MInstr M s (.base (.LD .x12 .x10 0)) := by
    change M (s.getReg .x10 + 0#64).toNat 8
    rw [BitVec.add_zero]; exact ok.2
  refine MSteps.step hf ?_ hm (MSteps.refl _)
  rw [← adAdd, ← hp]
  have v : memoryArgumentsValid s (.LD .x12 .x10 0) = true := by
    change Ok (s.getReg .x10 + 0#64)
    rw [BitVec.add_zero]; exact ok.1
  simp only [ordinaryStep, if_pos v]
  change some ((s.setReg .x12 (s.getMem (s.getReg .x10 + 0#64))).setPC (s.pc + 4)) = _
  rw [BitVec.add_zero]
  rfl

theorem WalkCold.loadM {M : MemPred} (hc : WalkCold image b T d dead) (s : MachineState) (hp : s.pc = ad (ad b 381) 1)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (ok : OkM M (s.getReg .x10)) :
    MSteps M image s (1+d) (1+d) ((s.setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad (ad b 381) 2)) := by
  rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
  · exact load12M (j := 1) h.hjoin rfl s hp ok
  have h29 := h.few29 rfl
  have h107 := h.few107 rfl
  have j := jmpM (M := M) (j := 1) (z := ad SG_PC_ms_f 29) h.hjoin rfl rfl s hp rfl
  have a := load12M (j := 0) h29 rfl (s.setPC (ad SG_PC_ms_f 29)) rfl ok
  have c := ifHTM (M := M) (j := 1) (z := ad SG_PC_ms_f 107) h29 rfl rfl
    (((s.setPC (ad SG_PC_ms_f 29)).setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad (ad SG_PC_ms_f 29) 1)) rfl rfl
    (flag.trans (by rw [f]; rfl))
  exact ((j.trans a).trans c).trans (jmpM (M := M) (j := 0) h107 rfl rfl _ rfl rfl)

theorem WalkAt.load (hc : WalkAt image b T d) (s : MachineState) (hp : s.pc = ad (ad b 381) 1)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (ok : Ok (s.getReg .x10)) :
    Steps image s (1+d) (1+d) ((s.setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad (ad b 381) 2)) :=
  (hc.toCold.loadM (M := M_any) s hp flag ⟨ok, trivial⟩).toSteps

private theorem clearHiBitM {M : MemPred} {a : Word} {code : List (BitVec 32)} {j : Nat}
    (hc : CodeAt image a code) (hw : code[j]? = some 0x000fb823#32)
    (s : MachineState) (hp : s.pc = ad a j) (ok : OkM M (s.getReg .x31 + 16#64)) :
    MSteps M image s 1 1 ((s.setMem (s.getReg .x31 + 16#64) 0#64).setPC (ad a (j+1))) := by
  have hf : fetch image s = some (.base (.SD .x31 .x0 16)) := (CodeAt.fetch_at hc j _ hw s hp).trans rfl
  have hm : MInstr M s (.base (.SD .x31 .x0 16)) := ok.2
  refine MSteps.step hf ?_ hm (MSteps.refl _)
  rw [← adAdd, ← hp]
  have v : memoryArgumentsValid s (.SD .x31 .x0 16) = true := ok.1
  simp only [ordinaryStep, if_pos v]
  rfl

theorem WalkCold.clearM {M : MemPred} (hc : WalkCold image b T d dead) (s : MachineState) (hp : s.pc = ad b 101)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (ok : OkM M (s.getReg .x31 + 16#64)) :
    MSteps M image s (1+d) (1+d) ((s.setMem (s.getReg .x31 + 16#64) 0#64).setPC (ad b 102)) := by
  rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
  · exact clearHiBitM (j := 101) h.search rfl s hp ok
  have h107 := h.few107 rfl
  have h128 := h.few128 rfl
  have j := jmpM1 (M := M) (j := 101) h.search (by decide) rfl rfl s hp rfl
  have c := ifHTM (M := M) (j := 1) (z := ad SG_PC_ms_f 128) h107 rfl rfl (s.setPC (ad SG_PC_ms_f 108))
    rfl rfl (flag.trans (by rw [f]; rfl))
  have a := clearHiBitM (j := 0) h128 rfl (s.setPC (ad SG_PC_ms_f 128)) rfl ok
  exact ((j.trans c).trans a).trans (jmpM (M := M) (j := 1) h128 rfl rfl _ rfl rfl)

theorem WalkAt.clear (hc : WalkAt image b T d) (s : MachineState) (hp : s.pc = ad b 101)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (ok : Ok (s.getReg .x31 + 16#64)) :
    Steps image s (1+d) (1+d) ((s.setMem (s.getReg .x31 + 16#64) 0#64).setPC (ad b 102)) :=
  (hc.toCold.clearM (M := M_any) s hp flag ⟨ok, trivial⟩).toSteps

/-! ### `ms_base` -/

theorem log2_lt {T : Tab} (h : TabOK T) {i : Nat} (hi : T.Nd i) : i.log2 < 2 + T.extra := h.depth i hi

/-- Word `k` of the row of node `i`. -/
theorem rowW {T : Tab} (h : TabOK T) {s : MachineState} (e : Env T s) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : s.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k :=
  e.tab _ (log2_lt h hi) k hk

theorem rowOk {T : Tab} (h : TabOK T) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : Ok (BitVec.ofNat 64 (T.row i + 8 * k)) := by
  have h1 := log2_lt h hi
  have h2 := h.tb
  exact ok (by unfold Tab.row; omega) (by unfold Tab.row; omega)

shrincs_block baS := symRun {} (CODE_ms_base.take 4) 0x1000#64 4

/-- `ms_base`, from the two table words that it reads (`MSteps`). -/
theorem sharedBaseM {M : MemPred} {dead : Prop} (hc : SrCold image b dead) {T : Tab} (h : TabOK T) (hM : TabM M T) {s : MachineState} {i : Nat} (hi : T.Nd i) (w0 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 0)) = T.w i.log2 0)
    (w1 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 1)) = T.w i.log2 1) (hA : AtN T s i) (hpc : s.pc = ad b 361) :
    ∃ t, MSteps M image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have v0 := hM.okRow h hi (k := 0) (by omega)
  have v1 := hM.okRow h hi (k := 1) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at v0 w0
  rw [Nat.mul_one, ← ad8] at v1 w1
  rw [← hA.2] at v0 w0 v1 w1
  have r := symRun_msteps_reloc_sr hM.lo baS rfl (CodeAt.sub hc.base 0 4 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsM, baS.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨v0, v1⟩)
  have p : baS.res.pc.eval s + (ad b 361 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 361) 4 := by dsimp only [baS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, r.trans (MSteps.of_ret hc.base 4 rfl _ p), ?_, rfl, SymState.regsPreserved (clob := [.x5, .x6, .x13]) rfl s _, fun a => rfl⟩
  rw [← (h.eb i hi).1, ← w0, ← w1, ← hA.1]; rfl

theorem sharedBase (hc : SrShared image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (hi : T.Nd i) (w0 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 0)) = T.w i.log2 0)
    (w1 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 1)) = T.w i.log2 1) (hA : AtN T s i) (hpc : s.pc = ad b 361) :
    ∃ t, Steps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, hs, rest⟩ := sharedBaseM hc.toSrCold h (tabM_any T) hi w0 w1 hA hpc
  exact ⟨t, hs.toSteps, rest⟩

theorem base_core (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (hi : T.Nd i) (w0 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 0)) = T.w i.log2 0)
    (w1 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 1)) = T.w i.log2 1) (hA : AtN T s i) (hpc : s.pc = ad b 361) :
    ∃ t, Steps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  sharedBase hc.toSrShared h hi w0 w1 hA hpc

/-- **`ms_base`.** -/
theorem base_spec (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 361) :
    ∃ t, Steps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  base_core hc h hi (rowW h e hi (by omega)) (rowW h e hi (by omega)) hA hpc

/-! ### `ms_twins` -/

shrincs_block tw0 := symRun {} (CODE_ms_twins.take 1) 0x1000#64 1
shrincs_block twRestore := symRun {} ((CODE_ms_twins.drop 2).take 1) 0x1000#64 1
shrincs_block twArrays := symRun {} ((CODE_ms_twins.drop 4).take 2) 0x1000#64 2

theorem WalkCold.twStart (hc : WalkCold image b T d dead) :
    CodeAt image (ad b 495) (CODE_ms_twins.take 3) := by
  rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩
  · have H := CodeAt.sub h.twins 0 3 (by decide); rw [Nat.mul_zero, BitVec.add_zero] at H; exact H
  · have H := CodeAt.sub h.twinsPre 0 3 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero, show ((CODE_SG_ms_twins.take 6).drop 0).take 3 = CODE_ms_twins.take 3 by decide] at H
    exact H

theorem WalkCold.twSetupM {M : MemPred} (hc : WalkCold image b T d dead) (hlo : LoM M) (s : MachineState) (p : s.pc = ad (ad b 495) 2)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (v : OkM M (s.getReg .x2 + 120#64)) :
    ∃ t, StpM M image (ad b 495) (4 + d) 6 [.x1,.x10,.x11,.x17] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2 + 120#64) ∧ t.getReg .x10 = BitVec.ofNat 64 MS_SA ∧
      t.getReg .x11 = BitVec.ofNat 64 MS_SB ∧ t.getReg .x17 = 0#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  have suf : CodeAt image (ad (ad b 495) 4) ((CODE_ms_twins.drop 4).take 2) := by
    rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩
    · exact CodeAt.sub h.twins 4 2 (by decide)
    · have H := CodeAt.sub h.twinsPre 4 2 (by decide)
      rwa [show ((CODE_SG_ms_twins.take 6).drop 4).take 2 = (CODE_ms_twins.drop 4).take 2 by decide] at H
  have a := symRun_msteps_reloc_sr hlo twRestore rfl (CodeAt.sub hc.twStart 2 1 (by decide)) s p
    (by simp only [Result.obligsM, twRestore.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact v)
  have p1 : twRestore.res.pc.eval s + (ad b 495 + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = ad (ad b 495) 3 := by
    dsimp only [twRestore.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p1] at a
  let u := twRestore.res.st.toState s (ad (ad b 495) 3)
  let w := (u.setReg .x17 0#64).setPC (ad (ad b 495) 4)
  have z := hc.zeroM (M := M) u rfl flag
  have r := symRun_msteps_reloc_sr hlo twArrays rfl suf w rfl trivial
  have p2 : twArrays.res.pc.eval w + (ad (ad b 495) 4 - 0x1000#64) = ad (ad b 495) 6 := by
    dsimp only [twArrays.res, E.eval]
    exact bv_reloc_off _ _ _ _ rfl
  rw [p2] at r
  refine ⟨_,⟨((a.trans z).trans r).of_eq (by simp only [twRestore.res,twArrays.res]; omega)
    (by simp only [twRestore.res,twArrays.res]; omega),rfl,?_⟩,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  intro reg hr
  cases reg <;> first | rfl | exact absurd (by decide) hr

theorem WalkAt.twSetup (hc : WalkAt image b T d) (s : MachineState) (p : s.pc = ad (ad b 495) 2)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (v : Ok (s.getReg .x2 + 120#64)) :
    ∃ t, Stp image (ad b 495) (4 + d) 6 [.x1,.x10,.x11,.x17] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2 + 120#64) ∧ t.getReg .x10 = BitVec.ofNat 64 MS_SA ∧
      t.getReg .x11 = BitVec.ofNat 64 MS_SB ∧ t.getReg .x17 = 0#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, rest⟩ := hc.toCold.twSetupM loM_any s p flag ⟨v, trivial⟩
  exact ⟨t, h.toStp, rest⟩



theorem code_twins : CODE_ms_twins.drop 6 = CODE_sort := by decide +kernel

/-- **The sort arrays (task 45).** `MS_SA` lies in the work window below `0x190000`, `MS_SB` from `srEntHi` to `srTabLo`;
both hold 22,528 pointers, and they are disjoint from each other and from the entries of every node (which end below
`srEntHi`, `TabOK.eb`). `twins_spec` uses it, so the keygen and the sign image share it. -/
theorem sort_geo {T : Tab} (h : TabOK T) {i m : Nat} (hi : T.Nd i) (hm : m ≤ T.room i) (hm' : m ≤ 22528) :
    Geo MS_SA MS_SB (T.eb i) m ∧ MS_SA + 8 * 22528 ≤ MS_HN ∧ MS_SB = srEntHi ∧ MS_SB + 8 * 22528 = srTabLo := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hSA : MS_SA = 0x146000 := rfl
  have hSB : MS_SB = 0x58c000 := rfl
  have hHN : MS_HN = 0x172000 := rfl
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  exact ⟨⟨by decide, by decide, e8, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega, rfl, by omega⟩

/-- Standard `CODE_sort` cycle bound. -/
def sCStd (m : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 3

theorem sCStd_mono {m₁ m₂ : Nat} (h : m₁ ≤ m₂) : sCStd m₁ ≤ sCStd m₂ := by
  unfold sCStd
  have hc : Nat.clog 2 m₁ ≤ Nat.clog 2 m₂ := Nat.clog_mono_right 2 h
  have hm : Nat.clog 2 m₁ * (16 * m₁ + 21) ≤ Nat.clog 2 m₂ * (16 * m₂ + 21) :=
    Nat.mul_le_mul hc (by omega)
  omega

/-- Abstract `CODE_sort` backend (`ad (ad b 495) 6`) parameterized by `SimImpl M` and
    a monotonic per-entry sort cost bound `sC m ≤ sCStd m`. -/
structure SortOps {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (sC : Nat → Nat) : Prop where
  le : ∀ m, sC m ≤ sCStd m
  mono : ∀ {m₁ m₂}, m₁ ≤ m₂ → sC m₁ ≤ sC m₂
  sort : ∀ (s : MachineState) {a c eb m : Nat},
    Geo a c eb m → GeoM M a c eb m →
    s.pc = ad (ad b 495) 6 →
    s.getReg .x25 = BitVec.ofNat 64 m →
    s.getReg .x10 = BitVec.ofNat 64 a →
    s.getReg .x11 = BitVec.ofNat 64 c →
    s.getReg .x13 = BitVec.ofNat 64 eb →
    s.getReg .x17 = 0#64 →
    (∀ j < m, lw s eb j < 2 ^ 49) →
    I.Run image s (pure ()) (sC m) (fun t _ cst =>
      cst.cycles ≤ sC m ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)])

open Classical in
theorem SortOps.ofCode {M : MemPred} (I : SimImpl M) {image : Image} {b : Word}
    (hc : CodeAt image (ad (ad b 495) 6) CODE_sort) : SortOps I image b sCStd where
  le _ := le_rfl
  mono h := sCStd_mono h
  sort := fun s {a c eb m} g gM hpc r25 r10 r11 r13 r17 _ => by
    obtain ⟨t, k, hk, hr, t17, tE, tret⟩ := sort_specM hc g gM hpc r25 r10 r11 r13 r17
    exact I.conseq (I.of_steps_val () hr) hk fun u _ c ⟨hu, _, hc_eq⟩ _ => by
      subst hu hc_eq
      exact ⟨hk, rfl, rfl, t17, tE, tret⟩

theorem WalkAt.codeSort (hc : WalkAt image b T d) : CodeAt image (ad (ad b 495) 6) CODE_sort := by
  rw [← code_twins]
  rcases hc.path with ⟨h, _⟩ | ⟨h, _⟩ <;> exact CodeAt.sub h.twins 6 72 (by decide)

open Classical in
/-- Prefix of `ms_twins` up to `ad (ad b 495) 6` (`CODE_sort` entry). -/
private theorem walkTwinsPreM {M : MemPred} (hc : WalkCold image b T d dead) (h : TabOK T) (hM : TabM M T)
    {s : MachineState} {i m : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 495)
    (r25 : s.getReg .x25 = BitVec.ofNat 64 m) :
    ∃ s3 n k, n ≤ k ∧ k ≤ 14 + d ∧ MSteps M image s n k s3 ∧
      s3.pc = ad (ad b 495) 6 ∧
      s3.getReg .x1 = s.getReg .x1 ∧
      s3.getReg .x10 = BitVec.ofNat 64 MS_SA ∧
      s3.getReg .x11 = BitVec.ofNat 64 MS_SB ∧
      s3.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧
      s3.getReg .x17 = 0#64 ∧
      s3.getReg .x25 = BitVec.ofNat 64 m ∧
      RegsPreserved leafClob s s3 ∧
      MemEqOutside [(T.F + 120, T.F + 128)] s s3 := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  have r0 := symRun_msteps_reloc_sr hM.lo tw0 rfl (CodeAt.sub hc.twStart 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsM, tw0.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; rw [e.sp]; exact (ad8 T.F 120).symm ▸ hM.okF h (by omega) (by omega))
  have p0 : tw0.res.pc.eval s + (ad b 495 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 495) 1 := by dsimp only [tw0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (tw0.res.st.toState s (ad (ad b 495) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (tw0.res.st.toState s (ad (ad b 495) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (tw0.res.st.toState s (ad (ad b 495) 1)).pc = ad (ad b 495) 1 := rfl
  generalize tw0.res.st.toState s (ad (ad b 495) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callSM (M := M) (i := 1) hc.twStart rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad b 361 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := sharedBaseM hc.toSrCold h hM hi (e1' 0 (by omega)) (e1' 1 (by omega)) ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven hc.twStart] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  obtain ⟨s3, ⟨r3, q3, g3⟩, x1, x10, x11, x17, m3⟩ := hc.twSetupM hM.lo s2 q2 ((k2 _ (by decide)).trans e.s7)
    (by rw [k2 _ (by decide), e.sp]; exact (ad8 T.F 120).symm ▸ hM.okF h (by omega) (by omega))
  rw [l2] at x1
  have o3 : MemEqOutside [(T.F + 120, T.F + 128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  refine ⟨s3, _, _, ?_, ?_, ((r0.trans r1).trans r2).trans r3, q3, x1, x10, x11,
    (g3 _ (by decide)).trans x13, x17, (g3 _ (by decide)).trans ((k2 _ (by decide)).trans r25), ?_, o3⟩
  · simp only [tw0.res]; omega
  · simp only [tw0.res]; omega
  · intro r hr
    by_cases c : r = .x1
    · rw [c, x1]
    · simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [g3 r (by simp [hr, c]), k2 r (by simp [hr, c])]

open Classical in
/-- **`ms_twins`** (`SimImpl` + abstract `SortOps`). -/
theorem walkTwinsI {M : MemPred} {I : SimImpl M} {sC : Nat → Nat}
    (hc : WalkCold image b T d dead) (hso : SortOps I image b sC)
    (h : TabOK T) (hM : TabM M T) {s : MachineState} {i m : Nat}
    (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 495)
    (r25 : s.getReg .x25 = BitVec.ofNat 64 m) (hm : m ≤ T.room i) (hm' : m ≤ 22528)
    (hmk : ∀ j < m, lw s (T.eb i) j < 2 ^ 49) :
    I.Run image s (pure ()) (14 + d + sC m) (fun t _ cst =>
      cst.cycles ≤ 14 + d + sC m ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s (T.eb i)) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) ||| if Dup (keyAt s (T.eb i)) m j then tbit else 0#64) ∧
      Ret s t leafClob [(T.F + 120, T.F + 128), (MS_SA, MS_HN), (MS_SB, 0x5b8000), (T.eb i, T.eb i + 24 * m)]) := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hSA : MS_SA = 0x146000 := rfl
  have hSB : MS_SB = 0x58c000 := rfl
  have hHN : MS_HN = 0x172000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  obtain ⟨s3, n3, k3, hn3, hk3, r3, q3, x1, x10, x11, x13, x17, x25, g3, o3⟩ :=
    walkTwinsPreM hc h hM e hi hA hpc r25
  have hE : ∀ y, T.eb i ≤ y → y < T.eb i + 24 * m → s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 h2 =>
    o3 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)
  have hK : ∀ j < m, keyAt s3 (T.eb i) j = keyAt s (T.eb i) j := fun j hj => by
    unfold keyAt; rw [hE _ (by omega) (by omega), hE _ (by omega) (by omega)]
  have hD : ∀ j < m, (Dup (keyAt s3 (T.eb i)) m j ↔ Dup (keyAt s (T.eb i)) m j) := fun j hj =>
    exists_congr fun y => and_congr_right fun hy => by rw [hK y hy, hK j hj]
  have gM : GeoM M MS_SA MS_SB (T.eb i) m := geoM_of_lo hM.lo (by omega) (by omega) (by omega)
  have hsort := hso.sort s3 (sort_geo h hi hm hm').1 gM q3 x25 x10 x11 x13 x17 (fun j hj => by
    unfold lw
    rw [hE _ (by omega) (by omega)]
    exact hmk j hj)
  refine I.conseq (I.steps_then r3 hsort) (by omega) ?_
  rintro t _ c ⟨c', ⟨hc'c, hc'b, hc'cl, t17, tE, tp, tr, tm⟩, _, hc_eq⟩ _
  refine ⟨by subst hc_eq; simp only [ExecCost.add]; omega,
    by subst hc_eq; simp only [ExecCost.add, hc'b],
    by subst hc_eq; simp only [ExecCost.add, hc'cl], ?_, fun j hj => ?_, by rw [tp, x1], fun r hr => ?_, fun a ha => ?_⟩
  · rw [t17]
    have : (∃ j < m, Dup (keyAt s3 (T.eb i)) m j) ↔ ∃ j < m, Dup (keyAt s (T.eb i)) m j :=
      exists_congr fun j => and_congr_right fun hj => hD j hj
    by_cases c : ∃ j < m, Dup (keyAt s3 (T.eb i)) m j
    · rw [if_pos c, if_pos (this.mp c)]
    · rw [if_neg c, if_neg (fun h => c (this.mpr h))]
  · obtain ⟨t0, t1, t2⟩ := tE j hj
    refine ⟨t0.trans (hE _ (by omega) (by omega)), t1.trans (hE _ (by omega) (by omega)), ?_⟩
    rw [t2, hE _ (by omega) (by omega)]
    by_cases c : Dup (keyAt s (T.eb i)) m j
    · rw [if_pos c, if_pos ((hD j hj).mpr c)]
    · rw [if_neg c, if_neg (fun h => c ((hD j hj).mp h))]
  · exact (tr r hr).trans (g3 r hr)
  · have a1 := ha (T.F + 120, T.F + 128) (by simp)
    have a2 := ha (MS_SA, MS_HN) (by simp)
    have a4 := ha (MS_SB, 0x5b8000) (by simp)
    have a3 := ha (T.eb i, T.eb i + 24 * m) (by simp)
    dsimp only at a1 a2 a3 a4
    rw [tm a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega), o3 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a1)]

open Classical in
/-- **`ms_twins`** (`MSteps`). -/
theorem walkTwinsM {M : MemPred} (hc : WalkCold image b T d dead)
    (cs : CodeAt image (ad (ad b 495) 6) CODE_sort) (h : TabOK T) (hM : TabM M T) {s : MachineState} {i m : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 495)
    (r25 : s.getReg .x25 = BitVec.ofNat 64 m) (hm : m ≤ T.room i) (hm' : m ≤ 22528) :
    ∃ t n k, n ≤ k ∧ k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 17 + d ∧ MSteps M image s n k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s (T.eb i)) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) ||| if Dup (keyAt s (T.eb i)) m j then tbit else 0#64) ∧
      Ret s t leafClob [(T.F + 120, T.F + 128), (MS_SA, MS_HN), (MS_SB, 0x5b8000), (T.eb i, T.eb i + 24 * m)] := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hSA : MS_SA = 0x146000 := rfl
  have hSB : MS_SB = 0x58c000 := rfl
  have hHN : MS_HN = 0x172000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  -- save ra
  have r0 := symRun_msteps_reloc_sr hM.lo tw0 rfl (CodeAt.sub hc.twStart 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsM, tw0.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; rw [e.sp]; exact (ad8 T.F 120).symm ▸ hM.okF h (by omega) (by omega))
  have p0 : tw0.res.pc.eval s + (ad b 495 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 495) 1 := by dsimp only [tw0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (tw0.res.st.toState s (ad (ad b 495) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (tw0.res.st.toState s (ad (ad b 495) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (tw0.res.st.toState s (ad (ad b 495) 1)).pc = ad (ad b 495) 1 := rfl
  generalize tw0.res.st.toState s (ad (ad b 495) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  -- ms_base
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callSM (M := M) (i := 1) hc.twStart rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad b 361 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := sharedBaseM hc.toSrCold h hM hi (e1' 0 (by omega)) (e1' 1 (by omega)) ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven hc.twStart] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  -- restore ra, set the registers of the sort
  obtain ⟨s3,⟨r3,q3,g3⟩,x1,x10,x11,x17,m3⟩ := hc.twSetupM hM.lo s2 q2 ((k2 _ (by decide)).trans e.s7)
    (by rw [k2 _ (by decide), e.sp]; exact (ad8 T.F 120).symm ▸ hM.okF h (by omega) (by omega))
  rw [l2] at x1
  have o3 : MemEqOutside [(T.F + 120, T.F + 128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  have hE : ∀ y, T.eb i ≤ y → y < T.eb i + 24 * m → s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 h2 =>
    o3 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)
  have hK : ∀ j < m, keyAt s3 (T.eb i) j = keyAt s (T.eb i) j := fun j hj => by unfold keyAt; rw [hE _ (by omega) (by omega), hE _ (by omega) (by omega)]
  have hD : ∀ j < m, (Dup (keyAt s3 (T.eb i)) m j ↔ Dup (keyAt s (T.eb i)) m j) := fun j hj =>
    exists_congr fun y => and_congr_right fun hy => by rw [hK y hy, hK j hj]
  have gM : GeoM M MS_SA MS_SB (T.eb i) m := geoM_of_lo hM.lo (by omega) (by omega) (by omega)
  obtain ⟨t, k, hk, r4, t17, tE, tp, tr, tm⟩ := sort_specM cs (s := s3) (a := MS_SA) (c := MS_SB) (eb := T.eb i) (m := m)
    (sort_geo h hi hm hm').1 gM q3 (by rw [g3 _ (by decide), k2 _ (by decide), r25]) x10 x11
    (by rw [g3 _ (by decide), x13]) x17
  refine ⟨t, _, _, ?_, ?_, (((r0.trans r1).trans r2).trans r3).trans r4, ?_, fun j hj => ?_, by rw [tp, x1], fun r hr => ?_, fun a ha => ?_⟩
  · simp only [tw0.res]; omega
  · simp only [tw0.res]; omega
  · rw [t17]
    have : (∃ j < m, Dup (keyAt s3 (T.eb i)) m j) ↔ ∃ j < m, Dup (keyAt s (T.eb i)) m j := exists_congr fun j => and_congr_right fun hj => hD j hj
    by_cases c : ∃ j < m, Dup (keyAt s (T.eb i)) m j
    · rw [if_pos c, if_pos (this.mpr c)]
    · rw [if_neg c, if_neg (fun h => c (this.mp h))]
  · obtain ⟨t0, t1, t2⟩ := tE j hj
    refine ⟨t0.trans (hE _ (by omega) (by omega)), t1.trans (hE _ (by omega) (by omega)), ?_⟩
    rw [t2, hE _ (by omega) (by omega)]
    by_cases c : Dup (keyAt s (T.eb i)) m j
    · rw [if_pos c, if_pos ((hD j hj).mpr c)]
    · rw [if_neg c, if_neg (fun h => c ((hD j hj).mp h))]
  · rw [tr r hr]
    by_cases c : r = .x1
    · rw [c, x1]
    · simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [g3 r (by simp [hr, c]), k2 r (by simp [hr, c])]
  · have a1 := ha (T.F + 120, T.F + 128) (by simp)
    have a2 := ha (MS_SA, MS_HN) (by simp)
    have a4 := ha (MS_SB, 0x5b8000) (by simp)
    have a3 := ha (T.eb i, T.eb i + 24 * m) (by simp)
    dsimp only at a1 a2 a3 a4
    rw [tm a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega), o3 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a1)]

open Classical in
/-- **`ms_twins`.** The first `m` entries of node `i`: the twin bit is set exactly where a value occurs twice, and a7 tells if there is such an entry. -/
theorem walkTwins (hc : WalkAt image b T d) (h : TabOK T) {s : MachineState} {i m : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 495)
    (r25 : s.getReg .x25 = BitVec.ofNat 64 m) (hm : m ≤ T.room i) (hm' : m ≤ 22528) :
    ∃ t n k, n ≤ k ∧ k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 17 + d ∧ Steps image s n k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s (T.eb i)) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) ||| if Dup (keyAt s (T.eb i)) m j then tbit else 0#64) ∧
      Ret s t leafClob [(T.F + 120, T.F + 128), (MS_SA, MS_HN), (MS_SB, 0x5b8000), (T.eb i, T.eb i + 24 * m)] := by
  obtain ⟨t, n, k, h1, h2, hs, rest⟩ := walkTwinsM hc.toCold hc.codeSort h (tabM_any T) e hi hA hpc r25 hm hm'
  exact ⟨t, n, k, h1, h2, hs.toSteps, rest⟩

open Classical in
/-- **`ms_twins`.** The first `m` entries of node `i`: the twin bit is set exactly where a value occurs twice, and a7 tells if there is such an entry. -/
theorem twins_spec (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i m : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 495)
    (r25 : s.getReg .x25 = BitVec.ofNat 64 m) (hm : m ≤ T.room i) (hm' : m ≤ 22528) :
    ∃ t n k, n ≤ k ∧ k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 17 ∧ Steps image s n k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s (T.eb i)) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) ||| if Dup (keyAt s (T.eb i)) m j then tbit else 0#64) ∧
      Ret s t leafClob [(T.F + 120, T.F + 128), (MS_SA, MS_HN), (MS_SB, 0x5b8000), (T.eb i, T.eb i + 24 * m)] :=
  walkTwins (hc.walk T) h e hi hA hpc r25 hm hm'

/-! ### Statements of part 2 -/

/-- The run from `s` to `t` takes at most `K` cycles. -/
def Run (image : Image) (s t : MachineState) (K : Nat) : Prop := ∃ n k, n ≤ k ∧ k ≤ K ∧ Steps image s n k t

/-- Memory-predicated version of `Run`. -/
def RunM (M : MemPred) (image : Image) (s t : MachineState) (K : Nat) : Prop :=
  ∃ n k, n ≤ k ∧ k ≤ K ∧ MSteps M image s n k t

theorem RunM.toRun {M : MemPred} {image : Image} {s t : MachineState} {K : Nat} (h : RunM M image s t K) :
    Run image s t K := by
  obtain ⟨n, k, h1, h2, hs⟩ := h
  exact ⟨n, k, h1, h2, hs.toSteps⟩

/-- What a list of entries keeps while chains change: values and indices. `g` names the field that stays. -/
def SameF (g : Nat) (s t : MachineState) (eb n : Nat) : Prop := ∀ k < n, fld g t eb k = fld g s eb k

section
variable (image : Image) (b : Word) (T : Tab)

/-- **`ms_kids`** at a join node, the root included: addresses of entry `x` of the left child and entry `y` of the right child. -/
def KidsSpec : Prop := ∀ (s : MachineState) (i x y : Nat), s.pc = ad b 366 → Env T s → 1 ≤ i → i < T.tip0 → AtN T s i → s.getReg .x10 = BitVec.ofNat 64 x → s.getReg .x11 = BitVec.ofNat 64 y →
  ∃ t, Run image s t 18 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a

/-- **`ms_append`**: one more entry. `rd` entries are linked, as before. -/
def AppendSpec : Prop := ∀ (s : MachineState) (i rd : Nat) (es : List PEnt) (e : PEnt), s.pc = ad b 420 → Env T s → T.Nd i → AtS T s i es.length → NodeL T s i rd es → es.length < T.room i →
  s.getReg .x10 = nodeLo0 e.v → s.getReg .x11 = nodeLo1 e.v → nodeHiBit e.v = 0 → s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) → e.li < 2 ^ 16 → e.ri < 2 ^ 16 →
  ∃ t, Run image s t 17 ∧ AtS T t i (es.length + 1) ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ NodeL T t i rd (es ++ [e]) ∧
    Ret s t [.x5, .x6, .x13, .x25] [(T.eb i + 24 * es.length, T.eb i + 24 * es.length + 24), (Tab.sa i, Tab.sa i + 8)]

/-- **`ms_link`**: entry `j` goes to the end of its bucket. `f = 32`: lazy buckets. `f = 48`: usable buckets. `L`: the entries that are linked, in order. -/
def LinkSpec : Prop := ∀ (s : MachineState) (i j f B : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 434 → Env T s → T.Nd i → AtN T s i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.bias i 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.bias i 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt i - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) (T.bt i) es L →
  ∃ t, Run image s t 38 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ T.bt i)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) (T.bt i) es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ T.bt i), (T.eb i, T.eb i + 24 * es.length)]

/-- **`ms_pair`**: the first waiting pair. -/
def PairSpec : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 573 → 1 ≤ i → i < T.tip0 → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) →
  s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  ∃ t, Run image s t 10 ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧ t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x10, .x11] s t ∧
    ∀ a, t.getMem a = s.getMem a

/-- **`ms_next_pair`, first part**, up to the first instruction of `ms_hjoin`: the pair is taken from the queue; a0, a1 = addresses of its entries. The return address and the indices
wait in the frame for `NextEnd`. -/
def NextSpec : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 583 → Env T s → 1 ≤ i → i < T.tip0 → AtN T s i →
  s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  (∀ r ∈ p :: q, r.1 < T.room (2 * i) ∧ r.2 < T.room (2 * i + 1)) →
  s.getReg .x10 = BitVec.ofNat 64 p.1 → s.getReg .x11 = BitVec.ofNat 64 p.2 →
  ∃ t, Run image s t 33 ∧ t.pc = ad b 381 ∧ t.getReg .x1 = ad b 598 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * p.1) ∧
    t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * p.2) ∧ WaitAt T t i st q ∧ t.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) ∧
    t.getMem (BitVec.ofNat 64 (T.F + 136)) = s.getReg .x1 ∧ RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s t ∧
    MemEqOutside [(T.F + 128, T.F + 144), (Tab.sa i + 24, Tab.sa i + 32)] s t

/-- **`ms_next_pair`, last part**, after the return of `ms_hjoin`. -/
def NextEnd : Prop := ∀ (s : MachineState) (ra : Word), s.pc = ad b 598 → s.getReg .x2 = BitVec.ofNat 64 T.F → s.getMem (BitVec.ofNat 64 (T.F + 136)) = ra →
  ∃ t, Run image s t 3 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x12 = s.getMem (BitVec.ofNat 64 (T.F + 128)) ∧ RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a

/-- **`ms_read`**: node `i` reads entry `j` of its child `c`, left child after an even number `st` of half-steps. The program goes on at `i`; its partners are the linked entries of
the sibling with the same bits, oldest first (`newP_eq` turns them into `newP`). -/
def ReadSpec : Prop := ∀ (s : MachineState) (i c d st j rd n : Nat) (es es' : List PEnt), s.pc = ad b 601 → Env T s → 1 ≤ i → i < T.tip0 → c = 2 * i + st % 2 → d = 2 * i + (st + 1) % 2 →
  AtN T s c → s.getReg .x10 = BitVec.ofNat 64 j → s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
  NodeL T s c j es → j < es.length → NodeL T s d rd es' →
  ∃ t, Run image s t 109 ∧ AtS T t i n ∧ NodeL T t c (j + 1) es ∧ NodeL T t d rd es' ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n ∧
    t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
    WaitAt T t i (st + 1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
    Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
      [(T.F + 112, T.F + 120), (T.F + 136, T.F + 144), (T.eb c, T.eb c + 24 * es.length), (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa i + 8, Tab.sa i + 32)]

variable (M : MemPred)

def KidsSpecM : Prop := ∀ (s : MachineState) (i x y : Nat), s.pc = ad b 366 → Env T s → 1 ≤ i → i < T.tip0 → AtN T s i → s.getReg .x10 = BitVec.ofNat 64 x → s.getReg .x11 = BitVec.ofNat 64 y →
  ∃ t, RunM M image s t 18 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a

def AppendSpecM : Prop := ∀ (s : MachineState) (i rd : Nat) (es : List PEnt) (e : PEnt), s.pc = ad b 420 → Env T s → T.Nd i → AtS T s i es.length → NodeL T s i rd es → es.length < T.room i →
  s.getReg .x10 = nodeLo0 e.v → s.getReg .x11 = nodeLo1 e.v → nodeHiBit e.v = 0 → s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) → e.li < 2 ^ 16 → e.ri < 2 ^ 16 →
  ∃ t, RunM M image s t 17 ∧ AtS T t i (es.length + 1) ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ NodeL T t i rd (es ++ [e]) ∧
    Ret s t [.x5, .x6, .x13, .x25] [(T.eb i + 24 * es.length, T.eb i + 24 * es.length + 24), (Tab.sa i, Tab.sa i + 8)]

def LinkSpecM : Prop := ∀ (s : MachineState) (i j f B : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 434 → Env T s → T.Nd i → AtN T s i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.bias i 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.bias i 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt i - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) (T.bt i) es L →
  ∃ t, RunM M image s t 38 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ T.bt i)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) (T.bt i) es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ T.bt i), (T.eb i, T.eb i + 24 * es.length)]

def PairSpecM : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 573 → 1 ≤ i → i < T.tip0 → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) →
  s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  ∃ t, RunM M image s t 10 ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧ t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x10, .x11] s t ∧
    ∀ a, t.getMem a = s.getMem a

def NextSpecM : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 583 → Env T s → 1 ≤ i → i < T.tip0 → AtN T s i →
  s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  (∀ r ∈ p :: q, r.1 < T.room (2 * i) ∧ r.2 < T.room (2 * i + 1)) →
  s.getReg .x10 = BitVec.ofNat 64 p.1 → s.getReg .x11 = BitVec.ofNat 64 p.2 →
  ∃ t, RunM M image s t 33 ∧ t.pc = ad b 381 ∧ t.getReg .x1 = ad b 598 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * p.1) ∧
    t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * p.2) ∧ WaitAt T t i st q ∧ t.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) ∧
    t.getMem (BitVec.ofNat 64 (T.F + 136)) = s.getReg .x1 ∧ RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s t ∧
    MemEqOutside [(T.F + 128, T.F + 144), (Tab.sa i + 24, Tab.sa i + 32)] s t

def NextEndM : Prop := ∀ (s : MachineState) (ra : Word), s.pc = ad b 598 → s.getReg .x2 = BitVec.ofNat 64 T.F → s.getMem (BitVec.ofNat 64 (T.F + 136)) = ra →
  ∃ t, RunM M image s t 3 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x12 = s.getMem (BitVec.ofNat 64 (T.F + 128)) ∧ RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a

def ReadSpecM : Prop := ∀ (s : MachineState) (i c d st j rd n : Nat) (es es' : List PEnt), s.pc = ad b 601 → Env T s → 1 ≤ i → i < T.tip0 → c = 2 * i + st % 2 → d = 2 * i + (st + 1) % 2 →
  AtN T s c → s.getReg .x10 = BitVec.ofNat 64 j → s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
  NodeL T s c j es → j < es.length → NodeL T s d rd es' →
  ∃ t, RunM M image s t 109 ∧ AtS T t i n ∧ NodeL T t c (j + 1) es ∧ NodeL T t d rd es' ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n ∧
    t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
    WaitAt T t i (st + 1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
    Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
      [(T.F + 112, T.F + 120), (T.F + 136, T.F + 144), (T.eb c, T.eb c + 24 * es.length), (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa i + 8, Tab.sa i + 32)]

end

/-- The partners of `ReadSpec` are the pairs of `newP`. `X`, `Y`: lists of the left and the right child; `rd` of them are linked on the other side. -/
theorem newP_eq (bt : Nat) (X Y : List PEnt) (st : Nat) (h : st / 2 < (if st % 2 = 0 then X else Y).length) :
    newP bt X Y st = (inB bt (if st % 2 = 0 then Y else X) (List.range (if st % 2 = 0 then min (st / 2) Y.length else min (st / 2 + 1) X.length))
      (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % 2 ^ bt)).map fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) := by
  unfold newP inB agree
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h ⊢
    rw [List.getElem?_eq_getElem h]
    simp only [List.getD_eq_getElem _ _ h]
    congr 1
    exact List.filter_congr fun k _ => by rw [Bool.beq_comm]
  · simp only [if_neg c] at h ⊢
    rw [List.getElem?_eq_getElem h]
    simp only [List.getD_eq_getElem _ _ h]

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrCall

section E1SrChain

/-! # Tree search, part 2: `ms_kids`, `ms_append`, `ms_pair`, `ms_next_pair` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

shrincs_block kdS := symRun {} (CODE_ms_kids.take 14) 0x1000#64 14
shrincs_block apS := symRun { noAlias := true } (CODE_ms_append.take 13) 0x1000#64 13
shrincs_block pr1 := symRun {} (CODE_ms_pair.take 6) 0x1000#64 9
shrincs_block pr2 := symRun {} ((CODE_ms_pair.drop 6).take 3) 0x1000#64 3
shrincs_block nx1 := symRun { noAlias := true } (CODE_ms_next_pair.take 4) 0x1000#64 4
shrincs_block nx2 := symRun {} ((CODE_ms_next_pair.drop 5).take 4) 0x1000#64 9
shrincs_block nx3 := symRun {} ((CODE_ms_next_pair.drop 9).take 1) 0x1000#64 1
shrincs_block nx4 := symRun {} ((CODE_ms_next_pair.drop 10).take 4) 0x1000#64 4
shrincs_block nx5 := symRun {} ((CODE_ms_next_pair.drop 15).take 2) 0x1000#64 2

/-! ### Words -/

theorem t24 (x : Nat) : (BitVec.ofNat 64 x <<< 1 + BitVec.ofNat 64 x) <<< 3 = BitVec.ofNat 64 (24 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem shl1 (x : Nat) : BitVec.ofNat 64 x <<< 1 = BitVec.ofNat 64 (2 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem and1 (x : Nat) : BitVec.ofNat 64 x &&& 1#64 = BitVec.ofNat 64 (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
/-- The `nx` field of a last word. -/
theorem fld32 (w : Word) : (w <<< 16) >>> 48 = BitVec.ofNat 64 (w.toNat / 2 ^ 32 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
theorem dec1 (x : Nat) : BitVec.ofNat 64 (x + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  rw [← ad8 x 1, BitVec.add_assoc, show (BitVec.ofNat 64 1 + 18446744073709551615#64 : Word) = 0#64 by decide, BitVec.add_zero]

/-! ### Memory that stays -/

/-- The words from `x` to `y` are the same. -/
def Eqr (s t : MachineState) (x y : Nat) : Prop := ∀ a, x ≤ a → a < y → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

theorem Eqr.of_out {s t : MachineState} {rs : List (Nat × Nat)} {x y : Nat} (h : MemEqOutside rs s t) (hy : y ≤ MEMORY_BYTES) (hd : ∀ r ∈ rs, y ≤ r.1 ∨ r.2 ≤ x) : Eqr s t x y := fun a h1 h2 =>
  h _ fun r hr => by rw [tn (by omega)]; have := hd r hr; omega

theorem fld_congr {s t : MachineState} {eb n k f : Nat} (h : Eqr s t eb (eb + 24 * n)) (hk : k < n) : fld f t eb k = fld f s eb k := by
  unfold fld lw; rw [h _ (by omega) (by omega)]
theorem EntAt.congr {s t : MachineState} {eb n k : Nat} {e : PEnt} (h : Eqr s t eb (eb + 24 * n)) (hk : k < n) (he : EntAt s eb k e) : EntAt t eb k e := by
  unfold EntAt Val lw at *
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact he
theorem EntsAt.congr {s t : MachineState} {eb : Nat} {es : List PEnt} (h : Eqr s t eb (eb + 24 * es.length)) (he : EntsAt s eb es) : EntsAt t eb es := fun j hj => (he j hj).congr h hj
theorem Chain.congr {f : Nat} {s t : MachineState} {eb : Nat} : ∀ {l : List Nat}, (∀ k ∈ l, fld f t eb k = fld f s eb k) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | _ :: _, h, hc => ⟨(h _ List.mem_cons_self).trans hc.1, Chain.congr (fun k hk => h k (List.mem_cons_of_mem _ hk)) hc.2⟩
theorem Bkts.congr {f : Nat} {s t : MachineState} {a eb bt n : Nat} {es : List PEnt} {L : List Nat} (h : Eqr s t eb (eb + 24 * n)) (h' : Eqr s t a (a + 8 * 2 ^ bt)) (hL : ∀ k ∈ L, k < n)
    (hB : Bkts f s a eb bt es L) : Bkts f t a eb bt es L := fun x hx =>
  ⟨(h' _ (by omega) (by omega)).trans (hB x hx).1, (hB x hx).2.congr fun k hk => fld_congr h (hL k (List.mem_filter.mp hk).1)⟩

theorem NodeL.congr {s t : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeL T s i rd es) (h0 : t.getMem (BitVec.ofNat 64 (Tab.sa i)) = s.getMem (BitVec.ofNat 64 (Tab.sa i)))
    (h1 : Eqr s t (T.eb i) (T.eb i + 24 * es.length)) (h2 : Eqr s t (T.lb i) (T.lb i + 8 * 2 ^ T.bt i)) : NodeL T t i rd es :=
  ⟨h0.trans h.cnt, h.room, h.le, h.ents.congr h1, fun j hj hr => (fld_congr h1 hj).trans (h.nx j hj hr), fun j hj => by rw [fld_congr h1 hj]; exact h.us j hj,
    h.bk.congr h1 h2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) h.le⟩

/-! ### The table at a join node -/

theorem log2_half {c : Nat} (h : 2 ≤ c) : c.log2 = (c / 2).log2 + 1 := by rw [Nat.log2_def, if_pos h]

theorem kidNd {i : Nat} (h1 : 1 ≤ i) (h2 : i < T.tip0) (k : Nat) (hk : k < 2) : T.Nd (2 * i + k) := ⟨by omega, by omega⟩

theorem row_kid {i k : Nat} (h1 : 1 ≤ i) (hk : k < 2) : T.row (2 * i + k) = T.row i + 64 := by
  unfold Tab.row; rw [log2_half (by omega : 2 ≤ 2 * i + k), show (2 * i + k) / 2 = i by omega]; ring

/-- `ms_kids`, from the two table words that it reads (`MSteps`). -/
theorem shared_kids_coreM {M : MemPred} {dead : Prop} (hc : SrCold image b dead) (h : TabOK T) (hM : TabM M T) {s : MachineState} {i x y : Nat} (hpc : s.pc = ad b 366) (h1 : 1 ≤ i) (h2 : i < T.tip0)
    (w0 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 0)) = T.w (2 * i + 0).log2 0) (w1 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 1)) = T.w (2 * i + 0).log2 1)
    (hA : AtN T s i) (r10 : s.getReg .x10 = BitVec.ofNat 64 x) (r11 : s.getReg .x11 = BitVec.ofNat 64 y) :
    ∃ t, RunM M image s t 18 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := kidNd h1 h2 0 (by omega)
  have hN' := kidNd h1 h2 1 (by omega)
  have v0 := hM.okRow h hN (k := 0) (by omega)
  have v1 := hM.okRow h hN (k := 1) (by omega)
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 0 = T.row i + 64 by omega, ← ad8, ← hA.2] at v0 w0
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 1 = T.row i + 72 by omega, ← ad8, ← hA.2] at v1 w1
  have r := symRun_msteps_reloc_sr hM.lo kdS rfl (CodeAt.sub hc.kids 0 14 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsM, kdS.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨v0, v1⟩)
  have p : kdS.res.pc.eval s + (ad b 366 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 366) 14 := by dsimp only [kdS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have el : (2 * i + 1).log2 = (2 * i + 0).log2 := by rw [log2_half (by omega), log2_half (by omega : 2 ≤ 2 * i + 0)]; congr 2; omega
  have b0 := (h.eb _ hN).1
  have b1 := (h.eb _ hN').1
  rw [el] at b1
  have o1 : BitVec.ofNat 64 (2 * i + 1) = BitVec.ofNat 64 (2 * i) + 1#64 := (ad8 _ 1).symm
  rw [Nat.add_zero] at b0 w0 w1 b1
  refine ⟨_, ⟨15, 18, by omega, le_rfl, r.trans (MSteps.of_ret hc.kids 14 rfl _ p)⟩, ?_, ?_, rfl, SymState.regsPreserved (clob := [.x6, .x10, .x11, .x28, .x29]) rfl s _, fun a => rfl⟩
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + (s.getReg .x10 <<< 1 + s.getReg .x10) <<< 3 = _
    rw [w0, w1, hA.1, r10, t24, shl1, BitVec.mul_comm, b0, ad8]
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + (s.getReg .x11 <<< 1 + s.getReg .x11) <<< 3 + s.getMem (s.getReg .x9 + 72#64) = _
    rw [w0, w1, hA.1, r11, t24, shl1, ← ad8, ← b1, o1, BitVec.mul_add, BitVec.mul_one, BitVec.mul_comm]
    ac_rfl

theorem shared_kids_core (hc : SrShared image b) (h : TabOK T) {s : MachineState} {i x y : Nat} (hpc : s.pc = ad b 366) (h1 : 1 ≤ i) (h2 : i < T.tip0)
    (w0 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 0)) = T.w (2 * i + 0).log2 0) (w1 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 1)) = T.w (2 * i + 0).log2 1)
    (hA : AtN T s i) (r10 : s.getReg .x10 = BitVec.ofNat 64 x) (r11 : s.getReg .x11 = BitVec.ofNat 64 y) :
    ∃ t, Run image s t 18 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, hr, rest⟩ := shared_kids_coreM hc.toSrCold h (tabM_any T) hpc h1 h2 w0 w1 hA r10 r11
  exact ⟨t, hr.toRun, rest⟩

theorem kids_core (hc : SrAt image b) (h : TabOK T) {s : MachineState} {i x y : Nat} (hpc : s.pc = ad b 366) (h1 : 1 ≤ i) (h2 : i < T.tip0)
    (w0 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 0)) = T.w (2 * i + 0).log2 0) (w1 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 1)) = T.w (2 * i + 0).log2 1)
    (hA : AtN T s i) (r10 : s.getReg .x10 = BitVec.ofNat 64 x) (r11 : s.getReg .x11 = BitVec.ofNat 64 y) :
    ∃ t, Run image s t 18 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  shared_kids_core hc.toSrShared h hpc h1 h2 w0 w1 hA r10 r11

theorem shared_kids_specM {M : MemPred} {dead : Prop} (hc : SrCold image b dead) (h : TabOK T) (hM : TabM M T) : KidsSpecM image b T M := fun _ _ _ _ hpc e h1 h2 hA r10 r11 =>
  shared_kids_coreM hc h hM hpc h1 h2 (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) hA r10 r11

theorem shared_kids_spec (hc : SrShared image b) (h : TabOK T) : KidsSpec image b T := fun _ _ _ _ hpc e h1 h2 hA r10 r11 =>
  shared_kids_core hc h hpc h1 h2 (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) hA r10 r11

/-- **`ms_kids`.** -/
theorem kids_spec (hc : SrAt image b) (h : TabOK T) : KidsSpec image b T := fun _ _ _ _ hpc e h1 h2 hA r10 r11 =>
  kids_core hc h hpc h1 h2 (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) hA r10 r11

/-! ### `ms_append` -/

theorem inB_append {bt rd x : Nat} {es : List PEnt} {e : PEnt} (h : rd ≤ es.length) : inB bt (es ++ [e]) (List.range rd) x = inB bt es (List.range rd) x :=
  List.filter_congr fun k hk => by rw [List.getD_append _ _ _ _ (lt_of_lt_of_le (List.mem_range.mp hk) h)]

theorem Twin.append {es : List PEnt} {e : PEnt} {j : Nat} (hj : j < es.length) (h : Twin es j) : Twin (es ++ [e]) j := by
  unfold Twin at *
  rw [List.getD_append _ _ _ _ hj, List.map_append, List.count_append]; omega

/-- **`ms_append`** (`MSteps`). -/
theorem shared_append_specM {M : MemPred} {dead : Prop} (hc : SrCold image b dead) (h : TabOK T) (hM : TabM M T) : AppendSpecM image b T M := by
  intro s i rd es e hpc hE hi hA hN hlt r10 r11 hv r12 l1 l2
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨⟨r8, r9⟩, r24, r25⟩ := hA
  obtain ⟨eb1, e8, e0, eB⟩ := h.eb i hi
  have hl := h.lb i hi
  have i2 := hi.2
  have t2 := h.tip0.2
  have v0 := hM.okRow h hi (k := 0) (by omega)
  have v1 := hM.okRow h hi (k := 1) (by omega)
  have w0 := rowW h hE hi (k := 0) (by omega)
  have w1 := rowW h hE hi (k := 1) (by omega)
  rw [Nat.mul_zero, Nat.add_zero, ← r9] at v0 w0
  rw [Nat.mul_one, ← ad8, ← r9] at v1 w1
  generalize hn : es.length = n at *
  have eA : (s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9)) + (s.getReg .x25 <<< 1 + s.getReg .x25) <<< 3 = BitVec.ofNat 64 (T.eb i + 24 * n) := by
    rw [w0, w1, r8, r25, t24, eb1, ad8]
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have o0 : OkM M (BitVec.ofNat 64 (T.eb i + 24 * n)) := hM.okLo (by omega) (by omega)
  have o1 : OkM M (BitVec.ofNat 64 (T.eb i + 24 * n) + 8#64) := by rw [ad8]; exact hM.okLo (by omega) (by omega)
  have o2 : OkM M (BitVec.ofNat 64 (T.eb i + 24 * n) + 16#64) := by rw [ad8]; exact hM.okLo (by omega) (by omega)
  have o3 : OkM M (s.getReg .x24) := by rw [r24]; exact hM.okLo (by omega) (by omega)
  rw [← eA] at o0 o1 o2
  have r := symRun_msteps_reloc_sr hM.lo apS rfl (CodeAt.sub hc.append 0 13 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsM, apS.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨o3, o2, o1, o0, v0, v1⟩)
  have p : apS.res.pc.eval s + (ad b 420 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 420) 13 := by dsimp only [apS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have r' := r.trans (MSteps.of_ret hc.append 13 rfl _ p)
  have m : ∀ a, (apS.res.st.toState s (apS.res.pc.eval s + (ad b 420 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getMem a =
      if a = BitVec.ofNat 64 (Tab.sa i) then BitVec.ofNat 64 (n + 1) else if a = BitVec.ofNat 64 (T.eb i + 24 * n + 16) then s.getReg .x12 else
        if a = BitVec.ofNat 64 (T.eb i + 24 * n + 8) then s.getReg .x11 else if a = BitVec.ofNat 64 (T.eb i + 24 * n) then s.getReg .x10 else s.getMem a := fun a => by
    rw [← ad8 (T.eb i + 24 * n) 16, ← ad8 (T.eb i + 24 * n) 8, ← eA, ← r24, ← ad8 n 1, ← r25]
    simp only [SymState.toState_getMem, apS.res, memEval, Addr.eval, E.eval, BitVec.add_zero, BinOp.eval, show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
  have g : RegsPreserved [.x5, .x6, .x13, .x25] s (apS.res.st.toState s (apS.res.pc.eval s + (ad b 420 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))) := SymState.regsPreserved rfl s _
  have g13 : (apS.res.st.toState s (apS.res.pc.eval s + (ad b 420 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 (T.eb i) := by
    rw [← eb1, ← w0, ← w1, ← r8]; rfl
  have g25 : (apS.res.st.toState s (apS.res.pc.eval s + (ad b 420 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getReg .x25 = BitVec.ofNat 64 (n + 1) := by
    rw [← ad8 n 1, ← r25]; rfl
  generalize apS.res.st.toState s (apS.res.pc.eval s + (ad b 420 + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) = u at *
  have hO : MemEqOutside [(T.eb i + 24 * n, T.eb i + 24 * n + 24), (Tab.sa i, Tab.sa i + 8)] s u := fun a ha => by
    have a1 := ha _ List.mem_cons_self
    have a2 := ha (Tab.sa i, Tab.sa i + 8) (by simp)
    dsimp only at a1 a2
    rw [m, if_neg, if_neg, if_neg, if_neg] <;> rintro rfl <;> rw [tn (by omega)] at a1 a2 <;> omega
  have m0 : u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 (n + 1) := by rw [m, if_pos rfl]
  have mw : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * n + 16)) = s.getReg .x12 := by rw [m, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have mv1 : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * n + 8)) = s.getReg .x11 := by
    rw [m, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have mv0 : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * n)) = s.getReg .x10 := by
    rw [m, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have q1 : Eqr s u (T.eb i) (T.eb i + 24 * es.length) := Eqr.of_out hO (by omega) (by simp; omega)
  have q2 : Eqr s u (T.lb i) (T.lb i + 8 * 2 ^ T.bt i) := Eqr.of_out hO (by omega) (by simp; omega)
  have lwn : lw u (T.eb i) n = e.li + 2 ^ 16 * e.ri := by unfold lw; rw [mw, r12, bv_ofNat_toNat_of_lt (by omega)]
  have gl : ∀ j < n, (es ++ [e]).getD j default = es.getD j default := fun j hj => List.getD_append _ _ _ _ (by omega)
  have gn : (es ++ [e]).getD n default = e := by rw [List.getD_append_right _ _ _ _ (by omega), hn, Nat.sub_self]; rfl
  have ll : (es ++ [e]).length = n + 1 := by rw [List.length_append, hn]; rfl
  refine ⟨_, ⟨14, 17, by omega, le_rfl, r'⟩, ⟨⟨(g _ (by decide)).trans r8, (g _ (by decide)).trans r9⟩, (g _ (by decide)).trans r24, g25⟩, g13, ?_, congrArg (· &&& ~~~1#64) (g .x1 (by decide)), fun r hr => g r hr, fun a ha => hO a ha⟩
  have hN' : NodeL T u i rd (es ++ [e]) := by
    refine ⟨by rw [m0, ll], by omega, by have := hN.le; omega, fun j hj => ?_, fun j hj hr => ?_, fun j hj => ?_, fun x hx => ?_⟩
    · by_cases c : j < n
      · rw [gl j c]; exact EntAt.congr q1 (by omega) (hN.ents j (by omega))
      · obtain rfl : j = n := by omega
        rw [gn]
        exact ⟨⟨mv0.trans r10, mv1.trans r11, hv⟩, by rw [lwn]; omega, l1, l2⟩
    · by_cases c : j < n
      · rw [fld_congr q1 (by omega)]; exact hN.nx j (by omega) hr
      · obtain rfl : j = n := by omega
        unfold fld; rw [lwn]; omega
    · by_cases c : j < n
      · rw [fld_congr q1 (by omega)]
        rcases hN.us j (by omega) with k | ⟨k, k'⟩
        · exact Or.inl k
        · exact Or.inr ⟨k, k'.append (by omega)⟩
      · obtain rfl : j = n := by omega
        left; unfold fld; rw [lwn]; omega
    · rw [inB_append hN.le]
      exact (hN.bk.congr q1 q2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) hN.le) x hx
  exact hN'.congr rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem shared_append_spec (hc : SrShared image b) (h : TabOK T) : AppendSpec image b T := by
  intro s i rd es e hpc hE hi hA hN hlt r10 r11 hv r12 l1 l2
  obtain ⟨t, hr, rest⟩ := shared_append_specM hc.toSrCold h (tabM_any T) s i rd es e hpc hE hi hA hN hlt r10 r11 hv r12 l1 l2
  exact ⟨t, hr.toRun, rest⟩

theorem append_spec (hc : SrAt image b) (h : TabOK T) : AppendSpec image b T := shared_append_spec hc.toSrShared h

/-! ### `ms_pair` -/

theorem codeA {base : Word} {code : List (BitVec 32)} {s : MachineState} (h : s.pc = base) (_ : CodeAt image base code) : s.pc = ad base 0 := h.trans (BitVec.add_zero _).symm

/-- The first pair of a queue. -/
theorem WaitAt.cons {s : MachineState} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h : WaitAt T s i st (p :: q)) :
    ∃ e j ps, p = (if st % 2 = 1 then (e, j) else (j, e)) ∧ q = ps.map (fun j => if st % 2 = 1 then (e, j) else (j, e)) ∧ s.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 e ∧
      s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (j + 1) ∧ fld 32 s (T.eb (2 * i + st % 2)) j = hd1 ps ∧ Chain 32 s (T.eb (2 * i + st % 2)) ps := by
  obtain ⟨e, ps, h1, h2, h3, h4⟩ := h
  cases ps with
  | nil => simp at h1
  | cons j ps =>
    rw [List.map_cons, List.cons.injEq] at h1
    exact ⟨e, j, ps, h1.1, h1.2, h2, h3, h4.1, h4.2⟩

theorem odd_ne (st : Nat) : (BitVec.ofNat 64 (st % 2) != 0#64) = true ↔ st % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one st with h | h <;> rw [h] <;> decide

/-- **`ms_pair`** (`MSteps`). -/
theorem shared_pair_specM {M : MemPred} {dead : Prop} (hc : SrCold image b dead) (h : TabOK T) (hM : TabM M T) : PairSpecM image b T M := by
  intro s i st p q hpc h1 h2 r24 c1 hW
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have t2 := h.tip0.2
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨e, j, ps, hp, -, w16, w24, -, -⟩ := hW.cons
  have v8 : OkM M (s.getReg .x24 + 8#64) := by rw [r24, ad8]; exact hM.okLo (by omega) (by omega)
  have v16 : OkM M (s.getReg .x24 + 16#64) := by rw [r24, ad8]; exact hM.okLo (by omega) (by omega)
  have v24 : OkM M (s.getReg .x24 + 24#64) := by rw [r24, ad8]; exact hM.okLo (by omega) (by omega)
  rw [← ad8, ← r24] at c1 w16 w24
  obtain ⟨u, hu, u10, u11, mu⟩ : ∃ u, StpM M image (ad b 573) 6 (if st % 2 = 1 then 9 else 6) [.x5, .x6, .x10, .x11] s u ∧ u.getReg .x10 = BitVec.ofNat 64 e ∧ u.getReg .x11 = BitVec.ofNat 64 j ∧
      ∀ a, u.getMem a = s.getMem a := by
    refine ⟨_, ⟨symRun_msteps_reloc_sr hM.lo pr1 rfl (CodeAt.sub hc.pair 0 6 (by decide)) s (codeA hpc hc.pair)
      (by simp only [Result.obligsM, pr1.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨v8, v24, v16⟩), ?_, SymState.regsPreserved rfl s _⟩, w16, ?_, fun a => rfl⟩
    · rw [SymState.toState_pc]; dsimp only [pr1.res, E.eval]
      exact pcT (c := CmpOp.ne.eval (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) 0#64) (by rw [c1, and1]; exact odd_ne st) rfl rfl
    · exact (congrArg (· + 18446744073709551615#64) w24).trans (dec1 j)
  by_cases c : st % 2 = 1
  · rw [if_pos c] at hu hp
    exact ⟨_, ⟨_, _, le_rfl, by omega, hu.run.trans (MSteps.of_ret hc.pair 9 rfl u hu.pc)⟩, by rw [hp]; exact u10, by rw [hp]; exact u11, congrArg (· &&& ~~~1#64) (hu.keep .x1), hu.regs, mu⟩
  · rw [if_neg c] at hu hp
    obtain ⟨w, hw, w10, w11, mw⟩ : ∃ w, StpM M image (ad b 573) 3 9 [.x6, .x10, .x11] u w ∧ w.getReg .x10 = u.getReg .x11 ∧ w.getReg .x11 = u.getReg .x10 ∧ ∀ a, w.getMem a = u.getMem a :=
      ⟨_, ⟨symRun_msteps_reloc_sr hM.lo pr2 rfl (CodeAt.sub hc.pair 6 3 (by decide)) u hu.pc (by trivial), by rw [SymState.toState_pc]; dsimp only [pr2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
        SymState.regsPreserved rfl u _⟩, rfl, rfl, fun a => rfl⟩
    have j2 := hu.trans hw [.x5, .x6, .x10, .x11]
    exact ⟨_, ⟨_, _, le_rfl, by omega, j2.run.trans (MSteps.of_ret hc.pair 9 rfl w j2.pc)⟩, by rw [hp]; exact w10.trans u11, by rw [hp]; exact w11.trans u10, congrArg (· &&& ~~~1#64) (j2.keep .x1),
      j2.regs, fun a => (mw a).trans (mu a)⟩

theorem shared_pair_spec (hc : SrShared image b) (h : TabOK T) : PairSpec image b T := by
  intro s i st p q hpc h1 h2 r24 c1 hW
  obtain ⟨t, hr, rest⟩ := shared_pair_specM hc.toSrCold h (tabM_any T) s i st p q hpc h1 h2 r24 c1 hW
  exact ⟨t, hr.toRun, rest⟩

theorem pair_spec (hc : SrAt image b) (h : TabOK T) : PairSpec image b T :=
  shared_pair_spec hc.toSrShared h

/-! ### `ms_next_pair` -/

/-- **`ms_next_pair`, last part** (`MSteps`). -/
theorem shared_next_endM {M : MemPred} {dead : Prop} (hc : SrCold image b dead) (h : TabOK T) (hM : TabM M T) : NextEndM image b T M := by
  intro s ra hpc r2 hr
  obtain ⟨F8, F0, F1⟩ := h.F
  have v1 : OkM M (s.getReg .x2 + 128#64) := by rw [r2, ad8]; exact hM.okF h (by omega) (by omega)
  have v2 : OkM M (s.getReg .x2 + 136#64) := by rw [r2, ad8]; exact hM.okF h (by omega) (by omega)
  rw [← ad8, ← r2] at hr
  have r := symRun_msteps_reloc_sr hM.lo nx5 rfl (CodeAt.sub hc.next 15 2 (by decide)) s (hpc.trans (adAdd b 583 15).symm)
    (by simp only [Result.obligsM, nx5.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨v2, v1⟩)
  have p : nx5.res.pc.eval s + (ad b 583 + BitVec.ofNat 64 (4 * 15) - 0x1000#64) = ad (ad b 583) 17 := by dsimp only [nx5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  exact ⟨_, ⟨3, 3, le_rfl, le_rfl, r.trans (MSteps.of_ret hc.next 17 rfl _ p)⟩, congrArg (· &&& ~~~1#64) hr, hr, by rw [← ad8, ← r2]; rfl,
    SymState.regsPreserved (clob := [.x1, .x12]) rfl s _, fun a => rfl⟩

theorem shared_next_end (hc : SrShared image b) (h : TabOK T) : NextEnd image b T := by
  intro s ra hpc r2 hr
  obtain ⟨t, hr', rest⟩ := shared_next_endM hc.toSrCold h (tabM_any T) s ra hpc r2 hr
  exact ⟨t, hr'.toRun, rest⟩

theorem next_end (hc : SrAt image b) (h : TabOK T) : NextEnd image b T := shared_next_end hc.toSrShared h

/-- **`ms_next_pair`, first part** (`MSteps`, works for any `SrCold`). -/
theorem shared_next_specM {M : MemPred} {dead : Prop} (hc : SrCold image b dead) (h : TabOK T) (hM : TabM M T) : NextSpecM image b T M := by
  intro s i st p q hpc hE h1 h2 hA r24 c1 hW hq r10 r11
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have t2 := h.tip0.2
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  have hN := kidNd h1 h2 0 (by omega)
  have hN' := kidNd h1 h2 1 (by omega)
  rw [Nat.add_zero] at hN
  have hb := h.eb _ hN
  have hb' := h.eb _ hN'
  have c2 := (h.cap _ hN).2.2
  have c2' := (h.cap _ hN').2.2
  obtain ⟨hp1, hp2⟩ := hq p List.mem_cons_self
  obtain ⟨e, j, ps, hp, hq', w16, w24, fj, cj⟩ := hW.cons
  -- save the return address and the indices
  obtain ⟨s1, t1, m1⟩ : ∃ u, StpM M image (ad b 583) 4 4 [.x6] s u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) else
      if a = BitVec.ofNat 64 (T.F + 136) then s.getReg .x1 else s.getMem a := by
    have v1 : OkM M (s.getReg .x2 + 128#64) := by rw [hE.sp, ad8]; exact hM.okF h (by omega) (by omega)
    have v2 : OkM M (s.getReg .x2 + 136#64) := by rw [hE.sp, ad8]; exact hM.okF h (by omega) (by omega)
    refine ⟨_, ⟨symRun_msteps_reloc_sr hM.lo nx1 rfl (CodeAt.sub hc.next 0 4 (by decide)) s (codeA hpc hc.next)
      (by simp only [Result.obligsM, nx1.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨v1, v2⟩), by rw [SymState.toState_pc]; dsimp only [nx1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
      SymState.regsPreserved rfl s _⟩, fun a => ?_⟩
    have eo : s.getReg .x10 ||| s.getReg .x11 <<< 16 = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) := by
      rw [r10, r11]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
        Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : p.1 < 2 ^ 16)]; omega
    rw [← eo, ← ad8 T.F 128, ← ad8 T.F 136, ← hE.sp]
    simp only [SymState.toState_getMem, nx1.res, memEval, Addr.eval, E.eval, BinOp.eval, show (16#64 : Word).toNat % 64 = 16 from rfl]; rfl
  have o1 : MemEqOutside [(T.F + 128, T.F + 144)] s s1 := fun a ha => by
    have := ha _ List.mem_cons_self
    dsimp only at this
    rw [m1, if_neg, if_neg] <;> rintro rfl <;> rw [tn (by omega)] at this <;> omega
  -- the addresses
  obtain ⟨s2, t2', q2, ra2, g2, m2⟩ := callSM (M := M) (i := 4) hc.next rfl rfl s1 t1.pc
  have q2' : s2.pc = ad b 366 := by rw [q2]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x6], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (t1.regs r (by simp [hr]))
  have om : ∀ a, (∀ x ∈ [(T.F + 128, T.F + 144)], a.toNat < x.1 ∨ x.2 ≤ a.toNat) → s2.getMem a = s.getMem a := fun a ha => (m2 a).trans (o1 a ha)
  have tabW : ∀ k < 8, s2.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * k)) = T.w (2 * i + 0).log2 k := fun k hk => by
    have h0 := log2_lt h (kidNd h1 h2 0 (by omega))
    have h2 := h.tb
    have h3 := (h.tbo (T.row (2 * i + 0) + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [om _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact hE.tab _ h0 k hk
  obtain ⟨s3, ⟨n3, k3, hn3, hk3, t3⟩, x10, x11, q3, g3, m3⟩ := shared_kids_coreM hc h hM q2' h1 h2 (tabW 0 (by omega)) (tabW 1 (by omega)) ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩
    ((k2 _ (by decide)).trans r10) ((k2 _ (by decide)).trans r11)
  rw [ra2, adEven hc.next] at q3
  have o3 : MemEqOutside [(T.F + 128, T.F + 144)] s s3 := fun a ha => (m3 a).trans (om a ha)
  have k3' : ∀ r ∉ [Reg.x1, .x6, .x10, .x11, .x28, .x29], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g3 r (by simp [hr])).trans (k2 r (by simp [hr]))
  -- the address of the partner
  have x24 := (k3' .x24 (by decide)).trans r24
  have c3 : s3.getMem (s3.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by
    rw [x24, ad8, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact c1
  have v8 : OkM M (s3.getReg .x24 + 8#64) := by rw [x24, ad8]; exact hM.okLo (by omega) (by omega)
  have hj : j < T.room (2 * i + st % 2) := by
    rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at hp ⊢ <;> simp at hp <;> rw [hp] at hp1 hp2
    · exact hp1
    · exact hp2
  have hbj := h.eb _ (kidNd h1 h2 (st % 2) (Nat.mod_lt _ (by omega)))
  obtain ⟨s4, n4, hn4, t4, x6, m4⟩ : ∃ u n, n ≤ 5 ∧ StpM M image (ad b 583) n 10 [.x5, .x6] s3 u ∧ u.getReg .x6 = BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j) ∧ ∀ a, u.getMem a = s3.getMem a := by
    obtain ⟨u, hu, u6, mu⟩ : ∃ u, StpM M image (ad b 583) 4 (if st % 2 = 1 then 10 else 9) [.x5, .x6] s3 u ∧ u.getReg .x6 = s3.getReg .x11 ∧ ∀ a, u.getMem a = s3.getMem a := by
      refine ⟨_, ⟨symRun_msteps_reloc_sr hM.lo nx2 rfl (CodeAt.sub hc.next 5 4 (by decide)) s3 q3 (by simp only [Result.obligsM, nx2.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact v8), ?_,
        SymState.regsPreserved rfl s3 _⟩, rfl, fun a => rfl⟩
      rw [SymState.toState_pc]; dsimp only [nx2.res, E.eval]
      exact pcT (c := CmpOp.ne.eval (s3.getMem (s3.getReg .x24 + 8#64) &&& 1#64) 0#64) (by rw [c3, and1]; exact odd_ne st) rfl rfl
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hu hp
      exact ⟨u, 4, by omega, hu, by rw [u6, x11, hp, c], mu⟩
    · rw [if_neg c] at hu hp
      obtain ⟨w, hw, w6, mw⟩ : ∃ w, StpM M image (ad b 583) 1 10 [.x6] u w ∧ w.getReg .x6 = u.getReg .x10 ∧ ∀ a, w.getMem a = u.getMem a :=
        ⟨_, ⟨symRun_msteps_reloc_sr hM.lo nx3 rfl (CodeAt.sub hc.next 9 1 (by decide)) u hu.pc (by trivial), by rw [SymState.toState_pc]; dsimp only [nx3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
          SymState.regsPreserved rfl u _⟩, rfl, fun a => rfl⟩
      exact ⟨w, 5, le_rfl, hu.trans hw [.x5, .x6], by rw [w6, hu.keep .x10, x10, hp, show st % 2 = 0 by omega]; rfl, fun a => (mw a).trans (mu a)⟩
  have hlw : s4.getMem (s4.getReg .x6 + 16#64) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j + 16)) := by
    rw [x6, ad8, m4, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]
  have y24 := (t4.keep .x24).trans x24
  -- the queue moves on
  obtain ⟨s5, t5, m5⟩ : ∃ u, StpM M image (ad b 583) 4 14 [.x6] s4 u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (Tab.sa i + 24) then BitVec.ofNat 64 (hd1 ps) else s4.getMem a := by
    have v1 : OkM M (s4.getReg .x24 + 24#64) := by rw [y24, ad8]; exact hM.okLo (by omega) (by omega)
    have v2 : OkM M (s4.getReg .x6 + 16#64) := by rw [x6, ad8]; exact hM.okLo (by omega) (by omega)
    refine ⟨_, ⟨symRun_msteps_reloc_sr hM.lo nx4 rfl (CodeAt.sub hc.next 10 4 (by decide)) s4 t4.pc (by simp only [Result.obligsM, nx4.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨v1, v2⟩),
      by rw [SymState.toState_pc]; dsimp only [nx4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s4 _⟩, fun a => ?_⟩
    have ev : (s4.getMem (s4.getReg .x6 + 16#64) <<< 16) >>> 48 = BitVec.ofNat 64 (hd1 ps) := by rw [hlw, fld32, ← fj]; rfl
    rw [← ev, ← ad8 (Tab.sa i) 24, ← y24]
    simp only [SymState.toState_getMem, nx4.res, memEval, Addr.eval, E.eval, BinOp.eval, show (16#64 : Word).toNat % 64 = 16 from rfl, show (48#64 : Word).toNat % 64 = 48 from rfl]
  obtain ⟨s6, t6, q6, ra6, g6, m6⟩ := callSM (M := M) (i := 14) hc.next rfl rfl s5 t5.pc
  have q6' : s6.pc = ad b 381 := by rw [q6]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k6 : ∀ r ∉ [Reg.x1, .x5, .x6], s6.getReg r = s3.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g6 r (by simp [hr])).trans ((t5.regs r (by simp [hr])).trans (t4.regs r (by simp [hr])))
  have far : ∀ a, a ≤ MEMORY_BYTES → a ≠ Tab.sa i + 24 → s6.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun a ha hne => by
    rw [m6, m5, if_neg (ne' ha (by omega) hne), m4]
  have low : ∀ a, a < T.F + 128 → a ≠ Tab.sa i + 24 → s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by
    rw [far a (by omega) hne, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; exact Or.inl ha)]
  refine ⟨s6, ⟨_, _, ?_, ?_, ((((t1.run.trans t2').trans t3).trans t4.run).trans t5.run).trans t6⟩, q6', by rw [ra6, adAdd], (k6 _ (by decide)).trans x10, (k6 _ (by decide)).trans x11, ?_, ?_, ?_,
    fun r hr => ?_, fun a ha => ?_⟩
  · omega
  · omega
  · refine ⟨e, ps, hq', by rw [low _ (by omega) (by omega)]; exact w16, by rw [m6, m5, if_pos rfl], cj.congr fun k hk => ?_⟩
    have hk' : k < T.room (2 * i + st % 2) := by
      have := hq (if st % 2 = 1 then (e, k) else (k, e)) (List.mem_cons_of_mem _ (by rw [hq']; exact List.mem_map.mpr ⟨k, hk, rfl⟩))
      rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at this ⊢ <;> simp at this
      · exact this.1
      · exact this.2
    unfold fld lw; rw [low _ (by omega) (by omega)]
  · rw [far _ (by omega) (by omega), m3, m2, m1, if_pos rfl]
  · rw [far _ (by omega) (by omega), m3, m2, m1, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (k6 r (by simp [hr])).trans (k3' r (by simp [hr]))
  · have a1 := ha _ List.mem_cons_self
    have a2 := ha (Tab.sa i + 24, Tab.sa i + 32) (by simp)
    dsimp only at a1 a2
    rw [m6, m5, if_neg, m4, o3 a (fun x hx => by rw [List.mem_singleton.mp hx]; exact a1)]
    rintro rfl; rw [tn (by omega)] at a2; omega

theorem next_specM {M : MemPred} (hc : SrAt image b) (h : TabOK T) (hM : TabM M T) : NextSpecM image b T M :=
  shared_next_specM hc.toSrShared.toSrCold h hM

/-- **`ms_next_pair`, first part.** -/
theorem next_spec (hc : SrAt image b) (h : TabOK T) : NextSpec image b T := by
  intro s i st p q hpc hE h1 h2 hA r24 c1 hW hq r10 r11
  obtain ⟨t, hr, rest⟩ := next_specM hc h (tabM_any T) s i st p q hpc hE h1 h2 hA r24 c1 hW hq r10 r11
  exact ⟨t, hr.toRun, rest⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrChain
