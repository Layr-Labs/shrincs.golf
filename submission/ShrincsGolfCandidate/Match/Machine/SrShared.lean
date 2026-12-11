import ShrincsGolfCandidate.Match.Machine.SrBase
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.SearchP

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
example : MS_TAB = srTabLo ∧ MS_TAB_END = srTabHi := ⟨rfl, rfl⟩

/-! ### Code -/

theorem sr_ok_nat {a : Word} (h : accessValid a 8 = true) : a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ MEMORY_BYTES := by
  have h' : (decide (a.toNat + 8 ≤ MEMORY_BYTES) && decide (a.toNat % 8 = 0)) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.2, h'.1⟩

theorem ok_al8 {a : Word} (h : accessValid a 8 = true) : a.toNat % 8 = 0 := (sr_ok_nat h).1

theorem ok_av4 {a : Word} (h : accessValid a 8 = true) : accessValid a 4 = true := by
  obtain ⟨h8, hm⟩ := sr_ok_nat h
  exact accessValid_of_nat _ 4 (by omega) (by omega)

theorem ok_al8_16 {a : Word} (h : accessValid (a + 16#64) 8 = true) : a.toNat % 8 = 0 := by
  obtain ⟨h8, _⟩ := sr_ok_nat h
  rw [BitVec.toNat_add] at h8
  have : (16#64 : Word).toNat = 16 := rfl
  rw [this] at h8
  omega

theorem ok_av2_22 {a : Word} (h : accessValid (a + 16#64) 8 = true) : accessValid (a + 22#64) 2 = true := by
  obtain ⟨h8, hm⟩ := sr_ok_nat h
  have e : a + 22#64 = (a + 16#64) + 6#64 := by bv_omega
  rw [e]
  have h6 : (6#64 : Word).toNat = 6 := rfl
  have ht : ((a + 16#64) + 6#64).toNat = (a + 16#64).toNat + 6 := by
    rw [BitVec.toNat_add, h6]; unfold MEMORY_BYTES at hm; omega
  exact accessValid_of_nat _ 2 (by omega) (by omega)

theorem sr_lwu0 (w : Word) : LoadKind.wu.fromWord w 0 = (w <<< 32) >>> 32 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractWord32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

theorem sr_lhu6 (w : Word) : LoadKind.hu.fromWord w 6 = w >>> 48 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractHalfword, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- Search body with the four flag-dependent continuations in a separate routine. -/
structure GoAt (image : Image) (b : Word) : Prop where
  body : CodeAt image (ad b 14) ((CODE_ms_search.drop 14).take 315)
  go : CodeAt image (b - 64#64) CODE_ms_go

/-- The keygen body inlines the flag-zero path at each of the four continuations. -/
abbrev InlinedAt (image : Image) (b : Word) : Prop :=
  CodeAt image (ad b 14) ((CODE_KG_ms_search.drop 7).take 315)

/-- Words 14 through 333 of the search, with either implementation of the continuations. -/
structure SearchAt (image : Image) (b : Word) : Prop where
  code : GoAt image b ∨ InlinedAt image b

theorem bodySlice (L : List (BitVec 32)) (base k n : Nat) (h : k + n ≤ 315) : (((L.drop base).take 315).drop k).take n = (L.drop (base + k)).take n := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

private theorem at_search_slice {image : Image} {b : Word} {L : List (BitVec 32)} {base : Nat}
    (hc : CodeAt image (ad b 14) ((L.drop base).take 315)) (hlen : ((L.drop base).take 315).length = 315)
    (i n : Nat) (hr : 14 ≤ i ∧ i + n ≤ 329) :
    CodeAt image (ad b i) ((L.drop (base + (i - 14))).take n) := by
  have h := CodeAt.sub hc (i - 14) n (by rw [hlen]; omega)
  rw [bodySlice _ _ _ _ (by omega)] at h
  rwa [show ad b 14 + BitVec.ofNat 64 (4 * (i - 14)) = ad b i from by
    unfold ad; rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega] at h

theorem GoAt.sub {image : Image} {b : Word} (h : GoAt image b) (i n : Nat) (hr : 14 ≤ i ∧ i + n ≤ 329) :
    CodeAt image (ad b i) ((CODE_ms_search.drop i).take n) := by
  simpa only [show 14 + (i - 14) = i by omega] using at_search_slice h.body (by decide +kernel) i n hr

theorem InlinedAt.sub {image : Image} {b : Word} (h : InlinedAt image b) (i n : Nat) (hr : 14 ≤ i ∧ i + n ≤ 329) :
    CodeAt image (ad b i) ((CODE_KG_ms_search.drop (i - 7)).take n) := by
  simpa only [show 7 + (i - 14) = i - 7 by omega] using at_search_slice h (by decide +kernel) i n hr

theorem SearchAt.sub {image : Image} {b : Word} (h : SearchAt image b) (i n : Nat) (hr : 14 ≤ i ∧ i + n ≤ 329)
    (same : (CODE_KG_ms_search.drop (i - 7)).take n = (CODE_ms_search.drop i).take n := by decide +kernel) :
    CodeAt image (ad b i) ((CODE_ms_search.drop i).take n) :=
  h.code.elim (fun h => h.sub i n hr) (fun h => same ▸ h.sub i n hr)

/-- The search body and the routines it calls. -/
structure SrAt (image : Image) (b : Word) : Prop where
  search : SearchAt image b
  base : CodeAt image (ad b 344) CODE_ms_base
  kids : CodeAt image (ad b 349) CODE_ms_kids
  hjoin : CodeAt image (ad b 361) CODE_ms_hjoin
  htip : CodeAt image (ad b 375) CODE_ms_htip
  append : CodeAt image (ad b 398) CODE_ms_append
  link : CodeAt image (ad b 411) CODE_ms_link
  mark : CodeAt image (ad b 436) CODE_ms_mark
  pair : CodeAt image (ad b 539) CODE_ms_pair
  next : CodeAt image (ad b 549) CODE_ms_next_pair
  read : CodeAt image (ad b 565) CODE_ms_read
  hout : CodeAt image (ad b 605) CODE_hout_nodem
  merge : CodeAt image (ad b 617) CODE_hash_merge_m

/-- Code for the table's duplicate-marking routine. -/
def TwinsAt (image : Image) (b : Word) (scan : Bool) : Prop :=
  CodeAt image (ad b 461) (if scan then CODE_KG_ms_twins else CODE_ms_twins)

/-- Cost of the signer duplicate check, including the base-pointer setup. -/
def sortCycles (m : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 17

def scanPotential (j : Nat) : Nat := 3 * j * j + 13 * j

/-- Worst-case scanner cycles, including its caller's base-pointer setup. -/
def scanCycles (m : Nat) : Nat := scanPotential m + 22

def twinsCycles (scan : Bool) (m : Nat) : Nat :=
  if scan then scanCycles m else sortCycles m

theorem twinsCycles_mono (scan : Bool) {m n : Nat} (h : m ≤ n) : twinsCycles scan m ≤ twinsCycles scan n := by
  cases scan
  · have hc : Nat.clog 2 m ≤ Nat.clog 2 n := Nat.clog_mono_right 2 h
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul hc (by omega)) (Nat.mul_le_mul_left 36 h)) 17
  · exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) h) (Nat.mul_le_mul_left 13 h)) 22

/-! ### The numbers of one call -/

/-- `w d k`: word `k` of row `d`. By heap node: first entry `eb`, lazy buckets `lb`, usable buckets `ub`, match bits with the sibling `bt`, limit `cap`, hash inputs
`inp` of a nonce node. `F`: stack pointer inside `ms_search`; `tb`: table; `hp`: heap; `x2`: second hash word. -/
structure Tab where
  tip0 : Nat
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
  inp : Nat → Node × Node

namespace Tab
variable (T : Tab)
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
def hdT (i n : Nat) : Word := T.w i.log2 6 + (BitVec.ofNat 64 n <<< 33) + (if T.few then 0#64 else BitVec.ofNat 64 i <<< 16)
def w1T (i : Nat) : Word := if T.few then T.x2 ||| ((BitVec.ofNat 64 i - BitVec.ofNat 64 T.tip0) <<< 48) else T.x2
end Tab

/-- Memory of node `j`: state, entries, both kinds of buckets. -/
def Own (T : Tab) (j a : Nat) : Prop :=
  (Tab.sa j ≤ a ∧ a < Tab.sa j + 32) ∨
  (T.Nd j ∧ ((T.eb j ≤ a ∧ a < T.eb j + 24 * T.room j) ∨ (T.lb j ≤ a ∧ a < T.lb j + 8 * 2 ^ T.bt j) ∨ (T.ub j ≤ a ∧ a < T.ub j + 8 * 2 ^ T.bt j)))

/-- Hash buffer, and the frame words 112 to 143 that the routines use. -/
def Scr (T : Tab) (a : Nat) : Prop := (0x1000 ≤ a ∧ a < 0x1060) ∨ (T.F + 112 ≤ a ∧ a < T.F + 144)

structure TabOK (T : Tab) : Prop where
  tip0 : 2 ≤ T.tip0 ∧ T.tip0 ≤ 512
  R : 1 ≤ T.R ∧ T.R < 2 ^ 7
  F : T.F % 8 = 0 ∧ srTabHi ≤ T.F ∧ T.F + 144 ≤ MEMORY_BYTES
  tb : T.tb % 8 = 0 ∧ T.tb + 640 ≤ MEMORY_BYTES
  hp : T.hp % 8 = 0 ∧ T.hp + 128 * T.tip0 ≤ 0x110000
  eb : ∀ i, T.Nd i → T.w i.log2 1 * BitVec.ofNat 64 i + T.w i.log2 0 = BitVec.ofNat 64 (T.eb i) ∧ T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ srTabLo
  cap : ∀ i, T.Nd i → T.w i.log2 2 = BitVec.ofNat 64 (T.cap i) ∧ 1 ≤ T.room i ∧ T.room i < 2 ^ 16
  bt : ∀ i, T.Nd i → T.bt i ≤ 20 ∧ T.bt (i ^^^ 1) = T.bt i ∧ if i < T.tip0 then T.w i.log2 3 = BitVec.ofNat 64 (2 ^ T.bt i - 1) else T.bt i = if T.few then 3 else 0
  sh : ∀ i, T.Nd i → (T.w i.log2 5).toNat < 64
  lb : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 4 = BitVec.ofNat 64 (T.lb i) ∧ T.lb i % 8 = 0 ∧ srTabLo ≤ T.lb i ∧ T.lb i + 8 * 2 ^ T.bt i ≤ srTabHi
  ub : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 7 = BitVec.ofNat 64 (T.ub i) ∧ T.ub i % 8 = 0 ∧ srTabLo ≤ T.ub i ∧ T.ub i + 8 * 2 ^ T.bt i ≤ srTabHi
  /-- No address belongs to two nodes. The two bucket tables of a node are apart below depth 1 (nodes 2 and 3 use one table for both). -/
  sep : ∀ i j a, 1 ≤ i → i < 2 * T.tip0 → 1 ≤ j → j < 2 * T.tip0 → Own T i a → Own T j a → i = j
  lu : ∀ i, T.Nd i → 4 ≤ i → T.lb i + 8 * 2 ^ T.bt i ≤ T.ub i ∨ T.ub i + 8 * 2 ^ T.bt i ≤ T.lb i
  /-- The table is not in the memory of the search. -/
  tbo : ∀ a, T.tb ≤ a → a < T.tb + 640 → ¬ Scr T a ∧ (a < 0x110000 ∨ srTabHi ≤ a)
  hpo : 0x1060 ≤ T.hp

/-- What stays the same in every part: registers, the table, the inputs of the nonce nodes. -/
structure Env (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s2 : s.getReg .x18 = T.x2
  s3 : s.getReg .x19 = BitVec.ofNat 64 T.hp
  s4 : s.getReg .x20 = BitVec.ofNat 64 T.tip0
  s5 : s.getReg .x21 = BitVec.ofNat 64 T.R
  s6 : s.getReg .x22 = BitVec.ofNat 64 0x110000
  s7 : s.getReg .x23 = if T.few then 7#64 else 0#64
  tab : ∀ d < 10, ∀ k < 8, s.getMem (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) = T.w d k
  inp : ∀ i, T.tip0 ≤ i → i < 2 * T.tip0 → NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i)) (T.inp i).1 ∧ NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i + 32)) (T.inp i).2

/-- The program is at node `i`: s0 and s1. -/
def AtN (T : Tab) (s : MachineState) (i : Nat) : Prop := s.getReg .x8 = BitVec.ofNat 64 i ∧ s.getReg .x9 = BitVec.ofNat 64 (T.row i)
/-- Also s8 and s9. -/
def AtS (T : Tab) (s : MachineState) (i n : Nat) : Prop := AtN T s i ∧ s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) ∧ s.getReg .x25 = BitVec.ofNat 64 n

/-- The query `q` has header `hd` and second word `w1`. -/
def IsAsk (q : Node → Node → Query) (hd w1 : Word) : Prop :=
  ∃ kind layer w i1 i2 st, hd = packHdr0 0 kind layer i1 i2 st 0 ∧ w1 = BitVec.ofNat 64 w ∧ ∀ a b, q a b = wireCircuit 1 le_rfl kind layer w i1 i2 st [a, b]

/-- Tree `t` sits at heap node `i`, with height `k` and index `x` in the hash calls. -/
def Fits (T : Tab) (c : Ctx) : Tr → Nat → Nat → Nat → Prop
  | .tip r, i, k, x => T.tip0 ≤ i ∧ i < 2 * T.tip0 ∧ r = T.R ∧ c.lv k x = T.inp i ∧ ∀ n < T.R, IsAsk (c.ask k x n) (T.hdT i n) (T.w1T i)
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

/-! ### Narrow-load helpers (`lwu`/`lhu` from 8-byte `accessValid` obligations) -/

theorem ok_mod8 {a : Word} (h : accessValid a 8 = true) : a.toNat % 8 = 0 := by
  unfold accessValid rangeValid at h; simp at h; omega


theorem ok_sub16_mod8 {a : Word} (h : accessValid (a + 16#64) 8 = true) : a.toNat % 8 = 0 := by
  have hm := ok_mod8 h
  rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl] at hm
  omega

theorem ok_av2_off {a : Word} (h : accessValid (a + 16#64) 8 = true) {k : Nat} (hk : k = 18 ∨ k = 20 ∨ k = 22) :
    accessValid (a + BitVec.ofNat 64 k) 2 = true := by
  have h1 : (a + 16#64).toNat + 8 ≤ MEMORY_BYTES ∧ (a + 16#64).toNat % 8 = 0 := by
    unfold accessValid rangeValid at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have heq : a + BitVec.ofNat 64 k = (a + 16#64) + BitVec.ofNat 64 (k - 16) := by
    rw [BitVec.add_assoc]; congr 1; rcases hk with rfl | rfl | rfl <;> decide
  rw [heq]
  have htn : ((a + 16#64) + BitVec.ofNat 64 (k - 16)).toNat = (a + 16#64).toNat + (k - 16) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at h1; omega
  exact accessValid_of_nat _ 2 (by rw [htn]; omega) (by rw [htn]; omega)

theorem ok_av2_18 {a : Word} (h : accessValid (a + 16#64) 8 = true) : accessValid (a + 18#64) 2 = true := ok_av2_off h (Or.inl rfl)
theorem ok_av2_20 {a : Word} (h : accessValid (a + 16#64) 8 = true) : accessValid (a + 20#64) 2 = true := ok_av2_off h (Or.inr (Or.inl rfl))

theorem lwu0_eq (w : Word) : LoadKind.wu.fromWord w 0 = (w <<< 32) >>> 32 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractWord32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

theorem lhu2_eq (w : Word) : LoadKind.hu.fromWord w 2 = (w <<< 32) >>> 48 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractHalfword, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

theorem lhu4_eq' (w : Word) : LoadKind.hu.fromWord w 4 = (w <<< 16) >>> 48 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractHalfword, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

theorem lhu6_eq (w : Word) : LoadKind.hu.fromWord w 6 = w >>> 48 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractHalfword, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem ok_av4_4 {a : Word} (h : accessValid a 8 = true) : accessValid (a + 4#64) 4 = true := by
  have h1 : a.toNat + 8 ≤ MEMORY_BYTES ∧ a.toNat % 8 = 0 := by
    unfold accessValid rangeValid at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have htn : (a + 4#64).toNat = a.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : Word).toNat = 4 from rfl]
    unfold MEMORY_BYTES at h1; omega
  exact accessValid_of_nat _ 4 (by rw [htn]; omega) (by rw [htn]; omega)

theorem ok_av2_16 {a : Word} (h : accessValid (a + 16#64) 8 = true) : accessValid (a + 16#64) 2 = true := by
  unfold accessValid rangeValid at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega

theorem lhu0_eq (w : Word) : LoadKind.hu.fromWord w 0 = (w <<< 48) >>> 48 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractHalfword, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

theorem lwu4_eq (w : Word) : LoadKind.wu.fromWord w 4 = w >>> 32 := by
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  simp only [LoadKind.fromWord, extractWord32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

private theorem tb_lo32 {a b i : Nat} (hi : i < 32) : (a + 4294967296 * b).testBit i = a.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : 4294967296 = 2 ^ i * (2 * 2 ^ (31 - i)) := by
    have : 4294967296 = 2 ^ 32 := rfl
    rw [this, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [h1, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.mul_assoc,
    Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod]
  congr 1; omega

private theorem tb_hi32 {a b i : Nat} (ha : a < 2 ^ 32) (hi : 32 ≤ i) : (a + 4294967296 * b).testBit i = b.testBit (i - 32) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : 2 ^ i = 4294967296 * 2 ^ (i - 32) := by
    have : 4294967296 = 2 ^ 32 := rfl
    rw [this, ← Nat.pow_add]; congr 1; omega
  have h0 : a / 4294967296 = 0 := Nat.div_eq_of_lt (by omega)
  rw [h1, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega : 0 < 4294967296), h0, Nat.zero_add]

theorem sw4_eq {x y z : Nat} (hx : x < 2 ^ 32) (_hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    StoreKind.w.merge (BitVec.ofNat 64 (x + 2 ^ 32 * y)) 4 (BitVec.ofNat 64 z) = BitVec.ofNat 64 (x + 2 ^ 32 * z) := by
  have hm : ∀ k < 32, Nat.testBit 4294967295 k = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [StoreKind.merge, replaceWord32, show (4 : Nat) / 4 * 32 = 32 from rfl,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases c : i < 32
  · simp [c]
    rw [tb_lo32 c, tb_lo32 c]
  · have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 64 := by omega
    have hsub32 : i - 32 < 32 := by omega
    simp [c, hsub, hm _ hsub32, hsub32]
    rw [tb_hi32 hx hge]

theorem sw0_eq {x y z : Nat} (hx : x < 2 ^ 32) (_hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    StoreKind.w.merge (BitVec.ofNat 64 (x + 2 ^ 32 * y)) 0 (BitVec.ofNat 64 z) = BitVec.ofNat 64 (z + 2 ^ 32 * y) := by
  have hm : ∀ i < 64, (4294967295#64 : Word).getLsbD i = decide (i < 32) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [StoreKind.merge, replaceWord32, show (0 : Nat) / 4 * 32 = 0 from rfl, BitVec.shiftLeft_zero,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, hm i hi]
  by_cases c : i < 32
  · simp [c]
    rw [tb_lo32 c]
  · have hge : 32 ≤ i := by omega
    simp [c]
    rw [tb_hi32 hx hge, tb_hi32 hz hge]

theorem mul24_eq (x : Word) : x * 24#64 = (x <<< 1 + x) <<< 3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.shiftLeft_eq]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr
