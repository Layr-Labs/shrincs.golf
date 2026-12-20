-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import Mathlib.Data.List.GetD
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

/-- The signer has separate detours for F joining, twin checks and picking. -/
structure SrAt (image : Image) (b : Word) : Prop extends SrShared image b where
  search : CodeAt image b CODE_ms_search
  hjoin : CodeAt image (ad b 381) CODE_ms_hjoin
  twins : CodeAt image (ad b 495) CODE_ms_twins

structure SrAtSign (image : Image) (b : Word) : Prop extends SrShared image b where
  search : CodeAt image b CODE_SG_ms_search
  hjoin : CodeAt image (ad b 381) CODE_SG_ms_hjoin
  twins : CodeAt image (ad b 495) CODE_SG_ms_twins

namespace TopE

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

/-- `jal ra` at instruction `i` of a routine at `b`. -/
theorem callS {code : List (BitVec 32)} {off : BitVec 21} {w : BitVec 32} {i : Nat} (hc : CodeAt image b code) (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = ad b i) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = ad b i + signExtend21 off ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, Steps.of_jal_ra (off := off) ((CodeAt.fetch_at hc i w hw s hpc).trans hd), by rw [← hpc]; rfl, ?_, fun r hr => ?_, fun a => rfl⟩
  · rw [← adAdd b i 1, ← hpc]; rfl
  · rw [MachineState.getReg_setPC]
    have : r ≠ .x1 := by simpa using hr
    cases r <;> first | rfl | exact absurd rfl this

/-- Shared HT code. The signer takes three extra instructions at each
of the three dispatch sites. The branch is safe only with x23 clear. -/
structure WalkAt (image : Image) (b : Word) (T : Tab) (d : Nat) : Prop extends SrShared image b where
  search : CodeAt image b (CODE_ms_search.take 101)
  path : (SrAt image b ∧ d = 0) ∨ (SrAtSign image b ∧ b = SG_PC_ms_search ∧ T.few = false ∧ d = 3)

variable {T : Tab} {d : Nat}

theorem SrAt.walk (hc : SrAt image b) (T : Tab) : WalkAt image b T 0 :=
  ⟨hc.toSrShared, by simpa using CodeAt.sub hc.search 0 101 (by decide), Or.inl ⟨hc,rfl⟩⟩

theorem SrAtSign.walk (hc : SrAtSign image SG_PC_ms_search) (hf : T.few = false) :
    WalkAt image SG_PC_ms_search T 3 :=
  ⟨hc.toSrShared, by
    have H := CodeAt.sub hc.search 0 101 (by decide)
    rw [Nat.mul_zero,BitVec.add_zero] at H
    exact H, Or.inr ⟨hc,rfl,hf,rfl⟩⟩

theorem WalkAt.fee (hc : WalkAt image b T d) : d = 0 ∨ d = 3 :=
  hc.path.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2.2.2)

private theorem jmp {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt image a code) (hw : code[j]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (s : MachineState) (hp : s.pc = ad a j) (hz : ad a j + signExtend21 off = z) :
    Steps image s 1 1 (s.setPC z) := by
  have st := ShrincsGolfCandidate.S2795.Machine.MemPreds.Steps.of_j ((CodeAt.fetch_at hc j w hw s hp).trans hd)
  rwa [hp, hz] at st

private theorem ifHT {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {off : BitVec 13}
    (hc : CodeAt image a code) (hw : code[j]? = some w)
    (hd : decodeInstruction w = some (.base (.BEQ .x23 .x0 off)))
    (s : MachineState) (hp : s.pc = ad a j) (hz : ad a j + signExtend13 off = z)
    (hf : s.getReg .x23 = 0#64) :
    Steps image s 1 1 (s.setPC z) := by
  refine Steps.step ((CodeAt.fetch_at hc j w hw s hp).trans hd) ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, hz, hf,
    show s.getReg .x0 = 0#64 from rfl]

private theorem zero17 {a : Word} {code : List (BitVec 32)} {j : Nat}
    (hc : CodeAt image a code) (hw : code[j]? = some 0x00000893#32)
    (s : MachineState) (hp : s.pc = ad a j) :
    Steps image s 1 1 ((s.setReg .x17 0#64).setPC (ad a (j+1))) := by
  have hf : fetch image s = some (.base (.ADDI .x17 .x0 0)) := (CodeAt.fetch_at hc j _ hw s hp).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [← adAdd, ← hp]
  rfl

theorem WalkAt.zero (hc : WalkAt image b T d) (s : MachineState) (hp : s.pc = ad (ad b 495) 3)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) :
    Steps image s (1+d) (1+d) ((s.setReg .x17 0#64).setPC (ad (ad b 495) 4)) := by
  rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
  · exact zero17 (j := 3) h.twins rfl s hp
  have body : CodeAt image SG_PC_ms_f CODE_SG_ms_f := h.few
  have j := jmp (j := 3) (z := ad SG_PC_ms_f 130) h.twins rfl rfl s hp rfl
  have a := zero17 (j := 130) body rfl _ (show (s.setPC (ad SG_PC_ms_f 130)).pc = _ from rfl)
  have c := ifHT (j := 131) (z := ad SG_PC_ms_f 167) body rfl rfl
    (((s.setPC (ad SG_PC_ms_f 130)).setReg .x17 0#64).setPC (ad SG_PC_ms_f 131)) rfl rfl
    (flag.trans (by rw [f]; rfl))
  exact ((j.trans a).trans c).trans (jmp (j := 167) body rfl rfl _ rfl rfl)

private theorem load12 {a : Word} {code : List (BitVec 32)} {j : Nat}
    (hc : CodeAt image a code) (hw : code[j]? = some 0x00053603#32)
    (s : MachineState) (hp : s.pc = ad a j) (ok : Ok (s.getReg .x10)) :
    Steps image s 1 1 ((s.setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad a (j+1))) := by
  have hf : fetch image s = some (.base (.LD .x12 .x10 0)) := (CodeAt.fetch_at hc j _ hw s hp).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [← adAdd, ← hp]
  have v : memoryArgumentsValid s (.LD .x12 .x10 0) = true := by
    change Ok (s.getReg .x10 + 0#64)
    rwa [BitVec.add_zero]
  simp only [ordinaryStep, if_pos v]
  change some ((s.setReg .x12 (s.getMem (s.getReg .x10 + 0#64))).setPC (s.pc + 4)) = _
  rw [BitVec.add_zero]
  rfl

theorem WalkAt.load (hc : WalkAt image b T d) (s : MachineState) (hp : s.pc = ad (ad b 381) 1)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (ok : Ok (s.getReg .x10)) :
    Steps image s (1+d) (1+d) ((s.setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad (ad b 381) 2)) := by
  rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
  · exact load12 (j := 1) h.hjoin rfl s hp ok
  have body : CodeAt image SG_PC_ms_f CODE_SG_ms_f := h.few
  have j := jmp (j := 1) (z := ad SG_PC_ms_f 29) h.hjoin rfl rfl s hp rfl
  have a := load12 (j := 29) body rfl (s.setPC (ad SG_PC_ms_f 29)) rfl ok
  have c := ifHT (j := 30) (z := ad SG_PC_ms_f 107) body rfl rfl
    (((s.setPC (ad SG_PC_ms_f 29)).setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad SG_PC_ms_f 30)) rfl rfl
    (flag.trans (by rw [f]; rfl))
  exact ((j.trans a).trans c).trans (jmp (j := 107) body rfl rfl _ rfl rfl)

private theorem clearHiBit {a : Word} {code : List (BitVec 32)} {j : Nat}
    (hc : CodeAt image a code) (hw : code[j]? = some 0x000fb823#32)
    (s : MachineState) (hp : s.pc = ad a j) (ok : Ok (s.getReg .x31 + 16#64)) :
    Steps image s 1 1 ((s.setMem (s.getReg .x31 + 16#64) 0#64).setPC (ad a (j+1))) := by
  have hf : fetch image s = some (.base (.SD .x31 .x0 16)) := (CodeAt.fetch_at hc j _ hw s hp).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [← adAdd, ← hp]
  have v : memoryArgumentsValid s (.SD .x31 .x0 16) = true := ok
  simp only [ordinaryStep, if_pos v]
  rfl

theorem WalkAt.clear (hc : WalkAt image b T d) (s : MachineState) (hp : s.pc = ad b 101)
    (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (ok : Ok (s.getReg .x31 + 16#64)) :
    Steps image s (1+d) (1+d) ((s.setMem (s.getReg .x31 + 16#64) 0#64).setPC (ad b 102)) := by
  rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
  · exact clearHiBit (j := 101) h.search rfl s hp ok
  have body : CodeAt image SG_PC_ms_f CODE_SG_ms_f := h.few
  have j := jmp (j := 101) (z := ad SG_PC_ms_f 108) h.search rfl rfl s hp rfl
  have c := ifHT (j := 108) (z := ad SG_PC_ms_f 128) body rfl rfl (s.setPC (ad SG_PC_ms_f 108))
    rfl rfl (flag.trans (by rw [f]; rfl))
  have a := clearHiBit (j := 128) body rfl (s.setPC (ad SG_PC_ms_f 128)) rfl ok
  exact ((j.trans c).trans a).trans (jmp (j := 129) body rfl rfl _ rfl rfl)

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

/-- `ms_base`, from the two table words that it reads. -/
theorem sharedBase (hc : SrShared image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (hi : T.Nd i) (w0 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 0)) = T.w i.log2 0)
    (w1 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 1)) = T.w i.log2 1) (hA : AtN T s i) (hpc : s.pc = ad b 361) :
    ∃ t, Steps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have v0 := rowOk h hi (k := 0) (by omega)
  have v1 := rowOk h hi (k := 1) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at v0 w0
  rw [Nat.mul_one, ← ad8] at v1 w1
  rw [← hA.2] at v0 w0 v1 w1
  have r := symRun_reloc baS rfl (CodeAt.sub hc.base 0 4 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligs, baS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨v0, v1⟩)
  have p : baS.res.pc.eval s + (ad b 361 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 361) 4 := by dsimp only [baS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, r.trans (Steps.of_ret hc.base 4 rfl _ p), ?_, rfl, SymState.regsPreserved (clob := [.x5, .x6, .x13]) rfl s _, fun a => rfl⟩
  rw [← (h.eb i hi).1, ← w0, ← w1, ← hA.1]; rfl

/-! ### `ms_twins` -/

shrincs_block tw0 := symRun {} (CODE_ms_twins.take 1) 0x1000#64 1
shrincs_block twRestore := symRun {} ((CODE_ms_twins.drop 2).take 1) 0x1000#64 1
shrincs_block twArrays := symRun {} ((CODE_ms_twins.drop 4).take 2) 0x1000#64 2

/-! ### Statements of part 2 -/

/-- The run from `s` to `t` takes at most `K` cycles. -/
def Run (image : Image) (s t : MachineState) (K : Nat) : Prop := ∃ n k, n ≤ k ∧ k ≤ K ∧ Steps image s n k t

/-- What a list of entries keeps while chains change: values and indices. `g` names the field that stays. -/
def SameF (g : Nat) (s t : MachineState) (eb n : Nat) : Prop := ∀ k < n, fld g t eb k = fld g s eb k

section
variable (image : Image) (b : Word) (T : Tab)

/-- **`ms_link`**: entry `j` goes to the end of its bucket. `f = 32`: lazy buckets. `f = 48`: usable buckets. `L`: the entries that are linked, in order. -/
def LinkSpec : Prop := ∀ (s : MachineState) (i j f B : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 434 → Env T s → T.Nd i → AtN T s i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.bias i 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.bias i 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt i - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) (T.bt i) es L →
  ∃ t, Run image s t 38 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ T.bt i)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) (T.bt i) es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ T.bt i), (T.eb i, T.eb i + 24 * es.length)]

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

end

/-- The survivor table stores the full modulus. Preserve FIFO order even for
a bucket containing all the indices, as on the three guard joins. -/
def inResidue (m : Nat) (es : List PEnt) (L : List Nat) (x : Nat) : List Nat :=
  L.filter fun j => (es.getD j default).v.toNat % m == x

theorem inResidue_one (es : List PEnt) (L : List Nat) : inResidue 1 es L 0 = L := by
  simp [inResidue, Nat.mod_one]

theorem inResidue_append {m rd x : Nat} {es : List PEnt} {e : PEnt} (h : rd ≤ es.length) :
    inResidue m (es ++ [e]) (List.range rd) x = inResidue m es (List.range rd) x := by
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hi.trans_le h)]

theorem newP_eq (bt : Nat) (X Y : List PEnt) (st : Nat) (h : st / 2 < (if st % 2 = 0 then X else Y).length) :
    newP bt X Y st = (inResidue bt (if st % 2 = 0 then Y else X) (List.range (if st % 2 = 0 then min (st / 2) Y.length else min (st / 2 + 1) X.length))
      (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % bt)).map fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) := by
  unfold newP inResidue agree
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

/-- SFIT's lazy append, after loading m and 2^64 % m from the parent.
a3:a4 are the low and high words. The only joins consuming a 129-bit
endpoint are the unfiltered guard joins. -/
def residueCode : List (BitVec 32) := [
  0x0266f6b3#32, 0x02677733#32, 0x02770733#32, 0x00d70733#32, 0x02677733#32]

shrincs_block residueBlock := symRun {} residueCode 0x1000#64 5

theorem residue_eq (v : Node) (d k : Word) (hd : 0 < d.toNat) (hu : d.toNat ≤ 2^20)
    (hk : k.toNat = 2^64 % d.toNat) (hv : InMerkle v ∨ d.toNat = 1) :
    (rv64_remu (rv64_remu (nodeLo1 v) d * k + rv64_remu (nodeLo0 v) d) d).toNat =
      v.toNat % d.toNat := by
  have hn : d ≠ 0#64 := by intro e; rw [e] at hd; contradiction
  rw [rv64_remu_toNat _ _ hn, BitVec.toNat_add, BitVec.toNat_mul,
    rv64_remu_toNat _ _ hn, rv64_remu_toNat _ _ hn, hk]
  rcases hv with hv | hv
  · have hm := Nat.mul_le_mul (Nat.mod_lt (nodeLo1 v).toNat hd).le (Nat.mod_lt (2^64) hd).le
    have hh := Nat.mul_le_mul hu hu
    have hl := Nat.mod_lt (nodeLo0 v).toNat hd
    rw [Nat.mod_eq_of_lt (show (nodeLo1 v).toNat % d.toNat * (2^64 % d.toNat) < 2^64 by omega),
      Nat.mod_eq_of_lt (show (nodeLo1 v).toNat % d.toNat * (2^64 % d.toNat) +
        (nodeLo0 v).toNat % d.toNat < 2^64 by omega), Nat.add_mod_mod,
      ← Nat.mod_add_mod, ← Nat.mul_mod, Nat.mod_add_mod]
    have he : (nodeLo1 v).toNat * 2^64 + (nodeLo0 v).toNat = v.toNat := by
      unfold InMerkle MERKLE_RADIX HI_A at hv
      simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [he]
  · simp [hv, Nat.mod_one]

theorem residue_run {im : Image} {pc : Word} (hc : CodeAt im pc residueCode)
    (s : MachineState) (hp : s.pc = pc) (v : Node) (m : Nat) (hm : 0 < m) (hu : m ≤ 2^20)
    (hv : InMerkle v ∨ m = 1)
    (lo : s.getReg .x13 = nodeLo0 v) (hi : s.getReg .x14 = nodeLo1 v)
    (hd : (s.getReg .x6).toNat = m) (hk : (s.getReg .x7).toNat = 2^64 % m) :
    ∃ t, Steps im s 5 17 t ∧ t.pc = pc + 20 ∧ (t.getReg .x14).toNat = v.toNat % m ∧
      RegsPreserved [.x13,.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc residueBlock (by decide) hc s hp trivial, bv_reloc_pc0 pc 20,
    ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  change (rv64_remu (rv64_remu (s.getReg .x14) (s.getReg .x6) * s.getReg .x7 +
    rv64_remu (s.getReg .x13) (s.getReg .x6)) (s.getReg .x6)).toNat = _
  rw [lo, hi]
  subst m
  exact residue_eq _ _ _ hm hu hk hv

/-! ### Words -/

theorem t24 (x : Nat) : (BitVec.ofNat 64 x <<< 1 + BitVec.ofNat 64 x) <<< 3 = BitVec.ofNat 64 (24 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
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

/-! ### `ms_append` -/

theorem Twin.append {es : List PEnt} {e : PEnt} {j : Nat} (hj : j < es.length) (h : Twin es j) : Twin (es ++ [e]) j := by
  unfold Twin at *
  rw [List.getD_append _ _ _ _ hj, List.map_append, List.count_append]; omega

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

/-! ### `ms_next_pair` -/

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrChain
