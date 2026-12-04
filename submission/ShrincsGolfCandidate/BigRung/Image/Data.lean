/-
Image.Data (MLIB). The 928-byte data table of the three images (CONTRACTS.md 3, "Data table") as typed
constants, every one of them stated against `Spec.Params` (no numeral of SPEC 9-11 is retyped here):

* `layerEntry i` — the twelve doublewords at `sp + 96 i`;
* `TAU` — the gate constant, the doubleword at `sp + 384`. It is `Spec.GATE_THRESHOLD` BY DEFINITION, the
  one named constant every machine proof cites (the coordinator may still lower it: then `data.bin` and
  `Spec.GATE_THRESHOLD` change together and `data_tau` re-checks);
* `CODEWORDS` at `sp + 392`, the digest cutoff at `sp + 400`;
* the count tables CNTA (`cnt(r, 32, e)`, `sp + 416`) and CNTB (`cnt(r, 16, e)`, `sp + 608`) as halfwords.

Machine view: `dataDw j` is the doubleword the loader writes at `dataBase + 8 j`
(`MachineState.writeBytesAsWords`, little-endian), `dataHalf off` the halfword `lhu` reads at
`dataBase + off`. `Loaded s` says the table is in memory; the routine contracts that read it assume it.
-/
import ShrincsGolfCandidate.BigRung.Image.DataBytes
import ShrincsGolfCandidate.BigRung.Spec.Tuples
import ShrincsGolfCandidate.BigRung.Spec.Bits
import ShrincsGolfCandidate.BigRung.Rv.Memory

namespace ShrincsGolfCandidate.BigRung.Image

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec

/-! ### Machine view of the table -/

/-- Doubleword `j` of the table, as the loader stores it. -/
def dataDw (j : ℕ) : Word := bytesToWordLE ((dataBytes.drop (8 * j)).take 8)

/-- The halfword at byte offset `off` (2-aligned), as `lhu` reads it. -/
def dataHalf (off : ℕ) : BitVec 16 := extractHalfword (dataDw (off / 8)) ((off % 8) / 2)

/-- The table is in memory at `DATA.base`. -/
def Loaded (s : MachineState) : Prop :=
  ∀ j < 116, s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) = dataDw j

/-- Only the fields of layer entry `i` that `OTSKEY`/`STREE` read (0-3, 6-8) are in memory. Keygen,
which carries no data table, writes exactly these before calling `STREE`. -/
def ELoaded (i : Fin LAYERS) (s : MachineState) : Prop :=
  ∀ k < 9, k ≠ 4 → k ≠ 5 →
    s.getMem (BitVec.ofNat 64 (Rv.DATA.base + 8 * (12 * i.val + k))) = dataDw (12 * i.val + k)

theorem Loaded.eloaded {s : MachineState} (h : Loaded s) (i : Fin LAYERS) : ELoaded i s :=
  fun k hk _ _ => h _ (by have := i.isLt; simp only [LAYERS] at this; omega)

/-! ### Layer entries -/

/-- The twelve fields of a layer entry (CONTRACTS.md 3). -/
structure LayerEntry where
  index : ℕ
  height : ℕ
  chains : ℕ
  radix : ℕ
  digitSum : ℕ
  offset : ℕ
  /-- absolute address of the layer's first slot in the signature buffer -/
  slot : ℕ
  /-- tail bit of the first extra bit of the layer's values -/
  extraBit : ℕ
  /-- OPK input length in bytes -/
  opkLength : ℕ
  /-- tail bit of the layer counter -/
  counterBit : ℕ
  split : ℕ
  cutoff : ℕ
  deriving DecidableEq

/-- Tail bit of the first extra bit of layer `i`. -/
def layerExtraBit (i : Fin LAYERS) : ℕ :=
  LAYER_EXTRA_BIT + ∑ j : Fin LAYERS, if j < i then (layer j).chains else 0

/-- Layer entry `i`, from the specification's parameters. -/
def layerEntry (i : Fin LAYERS) : LayerEntry where
  index := i
  height := (layer i).height
  chains := (layer i).chains
  radix := (layer i).radix
  digitSum := (layer i).digitSum
  offset := Spec.offset i
  slot := 2048 + layerOffset i
  extraBit := layerExtraBit i
  opkLength := 64 * opkBlocks (layer i)
  counterBit := layerCounterBit i
  split := (layer i).split
  cutoff := LAYER_CUTOFF

/-- The fields in table order. -/
def LayerEntry.fields (e : LayerEntry) : List ℕ :=
  [e.index, e.height, e.chains, e.radix, e.digitSum, e.offset, e.slot, e.extraBit, e.opkLength,
    e.counterBit, e.split, e.cutoff]

/-- The gate constant tau (named; `Spec.GATE_THRESHOLD`). -/
abbrev TAU : ℕ := GATE_THRESHOLD

/-- Byte offset of layer entry `i` from `sp`. -/
def entryOffset (i : Fin LAYERS) : ℕ := 96 * i

def TAU_OFFSET : ℕ := 384
def CODEWORDS_OFFSET : ℕ := 392
def CUTOFF_OFFSET : ℕ := 400
def CNTA_OFFSET : ℕ := 416
def CNTB_OFFSET : ℕ := 608

/-! ### The table equals the constants (by `decide` on the literal) -/

set_option maxRecDepth 10000

theorem data_entries : ∀ i : Fin LAYERS, ∀ k : Fin 12,
    dataDw (12 * i + k) = BitVec.ofNat 64 ((layerEntry i).fields.getD k 0) := by decide +kernel

theorem data_tau : dataDw (TAU_OFFSET / 8) = BitVec.ofNat 64 TAU := by decide +kernel

theorem data_codewords : dataDw (CODEWORDS_OFFSET / 8) = BitVec.ofNat 64 CODEWORDS := by decide +kernel

theorem data_cutoff : dataDw (CUTOFF_OFFSET / 8) = BitVec.ofNat 64 DIGEST_CUTOFF := by decide +kernel

/-! The count tables are checked against a row-by-row computation of `cnt` (`cntRow`, proved equal to
`cnt` below): evaluating `cnt` directly is exponential in `r` (9.4 GB for CNTB). -/

/-- Rows of `cnt(·, w, e)` for `e < N`, computed by the recurrence one row at a time. -/
def cntRow (w N : ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map fun e => if e = 0 then 1 else 0
  | r + 1 => (List.range N).map fun e =>
      sumTo (fun v => if v ≤ e then (cntRow w N r).getD (e - v) 0 else 0) w

theorem sumTo_congr {f g : ℕ → ℕ} (n : ℕ) (h : ∀ v < n, f v = g v) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih (fun v hv => h v (by omega)), h n (by omega)]

theorem cntRow_eq (w N r e : ℕ) (he : e < N) : (cntRow w N r).getD e 0 = cnt r w e := by
  induction r generalizing e with
  | zero => simp [cntRow, he, cnt]
  | succ r ih =>
    simp only [cntRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he,
      Option.map_some, Option.getD_some, cnt]
    apply sumTo_congr
    intro v _
    split
    · rw [← List.getD_eq_getElem?_getD, ih _ (by omega)]
    · rfl

/-- CNTA: row `r` (64 bytes) holds `cnt(r, 32, e)`, `e = 0..31`. -/
theorem data_cnta : ∀ r : Fin 3, ∀ e : Fin 32,
    dataHalf (CNTA_OFFSET + 64 * r + 2 * e) = BitVec.ofNat 16 (cnt r 32 e) := by
  have h : ∀ r : Fin 3, ∀ e : Fin 32,
      dataHalf (CNTA_OFFSET + 64 * r + 2 * e) = BitVec.ofNat 16 ((cntRow 32 32 r).getD e 0) := by
    decide +kernel
  intro r e; rw [h, cntRow_eq _ _ _ _ e.isLt]

/-- CNTB: row `r` (64 bytes) holds `cnt(r, 16, e)` for `e ≤ 25`, zero above. -/
theorem data_cntb : ∀ r : Fin 5, ∀ e : Fin 32,
    dataHalf (CNTB_OFFSET + 64 * r + 2 * e) = BitVec.ofNat 16 (if e ≤ 25 then cnt r 16 e else 0) := by
  have h : ∀ r : Fin 5, ∀ e : Fin 32, dataHalf (CNTB_OFFSET + 64 * r + 2 * e) =
      BitVec.ofNat 16 (if e ≤ 25 then (cntRow 16 32 r).getD e 0 else 0) := by
    decide +kernel
  intro r e; rw [h, cntRow_eq _ _ _ _ e.isLt]

/-- The table values fit their machine widths (halfwords are exact). -/
theorem cnt_fits : (∀ r : Fin 3, ∀ e : Fin 32, cnt r 32 e < 2 ^ 16) ∧
    (∀ r : Fin 5, ∀ e : Fin 26, cnt r 16 e < 2 ^ 16) := by
  have h : (∀ r : Fin 3, ∀ e : Fin 32, (cntRow 32 32 r).getD e 0 < 2 ^ 16) ∧
      (∀ r : Fin 5, ∀ e : Fin 26, (cntRow 16 32 r).getD e 0 < 2 ^ 16) := by decide +kernel
  exact ⟨fun r e => cntRow_eq _ _ _ _ e.isLt ▸ h.1 r e,
    fun r e => cntRow_eq 16 32 r e (by omega) ▸ h.2 r e⟩

/-- Layout check: the entries, the three constants and the two tables tile the 928 bytes (the last 12, zero,
are not embedded: the loader leaves them zero). -/
theorem data_layout : entryOffset 3 + 96 = TAU_OFFSET ∧ CUTOFF_OFFSET + 16 = CNTA_OFFSET ∧
    CNTA_OFFSET + 3 * 64 = CNTB_OFFSET ∧ CNTB_OFFSET + 5 * 64 = dataBytes.length + 12 := by
  refine ⟨rfl, rfl, rfl, ?_⟩; rw [dataBytes_length]; rfl

end ShrincsGolfCandidate.BigRung.Image
