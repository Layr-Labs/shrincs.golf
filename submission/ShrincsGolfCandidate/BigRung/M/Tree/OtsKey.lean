/-
M.Tree.OtsKey (KEYGEN-M). The one-time key routine OTSKEY (CONTRACTS.md 5, level tp; 49 instructions, link
tp), shared by keygen (top layer, never recording) and sign (any layer, recording the signing leaf's chain
values into the signature). Its path equations are `OTSKEY.Blocks` (`M.Tree.OtsKeyBlocks`, instances
`M.Tree.Blocks.{Keygen,Sign}.otskey`).

Contract (`contract`), for layer `i` (s5 = entry `i` of the loaded data table), `q = a0 < 2^40`, the record
flag `a6`, the digits `XD[c]` (read only when `a6 ≠ 0`, each `< w_i`): the run asks EXACTLY the inputs of
`Spec.otsKey (frozen.layer i) sk i q digits` (`qtrace`), leaves its public key at NB[8..23] (`Post.opk`), and,
when recording, the values it records in the layer's slots and extra bits of the signature (`Post.slots`,
`Post.bits`, OR into the tail). Nothing is written outside CB, NB[8..39], PB[0 .. 16 l + 16) and (recording
only) the signature. Costs `steps i s` / `cycles i s` (`fx = 17` extra per chain when recording).
-/
import ShrincsGolfCandidate.BigRung.M.Tree.OtsKeyBlocks
import ShrincsGolfCandidate.BigRung.M.Tree.OtsKeyWords
import ShrincsGolfCandidate.BigRung.M.Lib.Bytes
import ShrincsGolfCandidate.BigRung.Image.Data

namespace ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved MemPreserved Region CB NB PB SIG TAIL
  read128 tailBit tailDw lo64 hi64)
open ShrincsGolfCandidate.BigRung.M.Lib (cbWords cbWords_eq W SlotAddr)

set_option maxRecDepth 4096

/-! ### The layer (data table entry `i`) -/

/-- Address of layer entry `i` in the loaded data table. -/
def entryAddr (i : Fin LAYERS) : Word := BitVec.ofNat 64 (Rv.DATA.base + Image.entryOffset i)

/-- Chains `l_i`, radix `w_i`, first slot and first extra bit of layer `i`. -/
abbrev nl (i : Fin LAYERS) : ℕ := (layer i).chains
abbrev nw (i : Fin LAYERS) : ℕ := (layer i).radix
abbrev slot0 (i : Fin LAYERS) : ℕ := (Image.layerEntry i).slot
abbrev bit0 (i : Fin LAYERS) : ℕ := (Image.layerEntry i).extraBit
/-- Blocks of the OPK input. -/
abbrev nb (i : Fin LAYERS) : ℕ := opkBlocks (layer i)

theorem layer_facts : ∀ i : Fin LAYERS, 1 ≤ nl i ∧ nl i ≤ 24 ∧ 2 ≤ nw i ∧ nw i ≤ 255 ∧ 2048 ≤ slot0 i ∧
    slot0 i + 16 * nl i ≤ 5328 ∧ slot0 i % 8 = 0 ∧ bit0 i + nl i ≤ 256 ∧ i.val < 256 ∧
    8 * nb i = 2 * nl i + 2 + (8 * nb i - 2 * nl i - 2) ∧ 8 * nb i - 2 * nl i - 2 ≤ 6 ∧
    (Image.layerEntry i).opkLength = 64 * nb i ∧ 1 ≤ nb i ∧
    nb i = blocksFor (8 + 16 * nl i + (nl i + 7) / 8) := by decide

theorem fin4 (i : Fin LAYERS) : (i : ℕ) < 4 := by have := i.isLt; simpa [LAYERS] using this

theorem entryAddr_toNat (i : Fin LAYERS) : (entryAddr i).toNat = 16777088 + 24 * i := by
  have := fin4 i
  simp only [entryAddr, BitVec.toNat_ofNat, show Rv.DATA.base = 16776576 from rfl, Image.entryOffset]
  omega

/-- Field `k < 11` of entry `i` in the loaded table, as `lhu` reads it. -/
theorem entry_hw_loaded (i : Fin LAYERS) (t : MachineState) (hl : Image.Loaded t) (k : ℕ) (hk : k < 11) :
    Rv.hw (t.getMem (entryAddr i + BitVec.ofNat 64 (8 * (k / 4)))) (k % 4) =
      BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0) := by
  have hi := fin4 i
  have e : entryAddr i + BitVec.ofNat 64 (8 * (k / 4)) = BitVec.ofNat 64 (Rv.DATA.base + 8 * (64 + 3 * i + k / 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [entryAddr, BitVec.toNat_add, BitVec.toNat_ofNat, show Rv.DATA.base = 16776576 from rfl,
      Image.entryOffset]
    omega
  rw [e, hl _ (by omega), Rv.hw, Image.data_entries i ⟨k, hk⟩]
  exact Image.hw_ofNat16 _ (Image.fields_lt i ⟨k, hk⟩)

/-- The first nine fields of layer entry `i` are in memory at `e` as halfwords (`lhu` at `e + 2 k`), and `e`
is 8-aligned in the top 640 bytes of memory (above every region the routines write). Sign:
`e = entryAddr i` in the loaded table (`EntryAt.of_loaded`); keygen: its own 18-byte table. -/
structure EntryAt (i : Fin LAYERS) (e : Word) (t : MachineState) : Prop where
  lo : 16776576 ≤ e.toNat
  hi : e.toNat + 24 ≤ 16777216
  al : e.toNat % 8 = 0
  mem : ∀ k < 9, k ≠ 4 → k ≠ 5 → Rv.hw (t.getMem (e + BitVec.ofNat 64 (8 * (k / 4)))) (k % 4) =
    BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0)

theorem EntryAt.of_loaded (i : Fin LAYERS) (t : MachineState) (hl : Image.Loaded t) :
    EntryAt i (entryAddr i) t :=
  ⟨by rw [entryAddr_toNat]; omega, by rw [entryAddr_toNat]; have := fin4 i; omega,
    by rw [entryAddr_toNat]; omega, fun k hk _ _ => entry_hw_loaded i t hl k (by omega)⟩

theorem EntryAt.add_toNat {i : Fin LAYERS} {e : Word} {t : MachineState} (h : EntryAt i e t) (k : ℕ)
    (hk : k ≤ 24) : (e + BitVec.ofNat 64 k).toNat = e.toNat + k := by
  have := h.hi
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem EntryAt.frame {i : Fin LAYERS} {e : Word} {s t : MachineState} (P : Word → Prop)
    (hm : ∀ a, P a → t.getMem a = s.getMem a) (hP : ∀ a : Word, 16776576 ≤ a.toNat → P a)
    (h : EntryAt i e s) : EntryAt i e t :=
  ⟨h.lo, h.hi, h.al, fun k hk h4 h5 => by
    rw [hm _ (hP _ (by rw [h.add_toNat _ (by omega)]; have := h.lo; omega))]; exact h.mem k hk h4 h5⟩

/-- Field `k` through `x21 = e`, in the executor's shape (doubleword `e`, `e + 8` or `e + 16`). -/
theorem entry_f0 (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e) (hl : EntryAt i e t)
    (k : ℕ) (hk : k < 4) : Rv.hw (t.getMem (t.getReg .x21)) k = BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0) := by
  have := hl.mem k (by omega) (by omega) (by omega)
  rw [show k / 4 = 0 by omega, show k % 4 = k by omega, Nat.mul_zero] at this; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
  rw [hx]; exact this

theorem entry_f1 (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e) (hl : EntryAt i e t)
    (k : ℕ) (hk : 6 ≤ k ∧ k < 8) :
    Rv.hw (t.getMem (t.getReg .x21 + 8)) (k - 4) = BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0) := by
  have := hl.mem k (by omega) (by omega) (by omega)
  rw [show k / 4 = 1 by omega, show k % 4 = k - 4 by omega] at this
  rw [hx]; exact this

theorem entry_i (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e) (hl : EntryAt i e t) :
    Rv.hw (t.getMem (t.getReg .x21)) 0 = BitVec.ofNat 64 i := by
  simpa [Image.LayerEntry.fields, Image.layerEntry] using entry_f0 i t hx hl 0 (by norm_num)

theorem entry_l (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e) (hl : EntryAt i e t) :
    Rv.hw (t.getMem (t.getReg .x21)) 2 = BitVec.ofNat 64 (nl i) := by
  simpa [Image.LayerEntry.fields, Image.layerEntry] using entry_f0 i t hx hl 2 (by norm_num)

theorem entry_w (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e) (hl : EntryAt i e t) :
    Rv.hw (t.getMem (t.getReg .x21)) 3 = BitVec.ofNat 64 (nw i) := by
  simpa [Image.LayerEntry.fields, Image.layerEntry] using entry_f0 i t hx hl 3 (by norm_num)

theorem entry_slot (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e)
    (hl : EntryAt i e t) : Rv.hw (t.getMem (t.getReg .x21 + 8)) 2 = BitVec.ofNat 64 (slot0 i) := by
  simpa [Image.LayerEntry.fields] using entry_f1 i t hx hl 6 (by norm_num)

theorem entry_bit (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e)
    (hl : EntryAt i e t) : Rv.hw (t.getMem (t.getReg .x21 + 8)) 3 = BitVec.ofNat 64 (bit0 i) := by
  simpa [Image.LayerEntry.fields] using entry_f1 i t hx hl 7 (by norm_num)

theorem entry_opk (i : Fin LAYERS) (t : MachineState) {e : Word} (hx : t.getReg .x21 = e)
    (hl : EntryAt i e t) : Rv.hw (t.getMem (t.getReg .x21 + 16)) 0 = BitVec.ofNat 64 (64 * nb i) := by
  have := hl.mem 8 (by omega) (by decide) (by decide)
  rw [show (8 : ℕ) / 4 = 2 from rfl, show (8 : ℕ) % 4 = 0 from rfl] at this
  rw [← (layer_facts i).2.2.2.2.2.2.2.2.2.2.2.1, hx]
  simpa [Image.LayerEntry.fields] using this

/-- The executor's value of `lhu rd, bo(base)` (dword-aligned key, byte offset `bo`). -/
theorem ld_hu (w : Word) (bo : ℕ) : UnOp.eval (.ld .hu bo) w = Rv.hw w (bo / 2) := rfl

/-- The two obligations of one `lhu rd, k(s5)`. -/
theorem entry_obl {i : Fin LAYERS} {t : MachineState} (hl : EntryAt i (t.getReg .x21) t) (k : Word)
    (hk : k.toNat ≤ 22) (h2 : k.toNat % 2 = 0) :
    Oblig.all t [.align8 (.reg .x21), .valid ⟨some (.reg .x21), k⟩ 2] := by
  have hi := hl.hi; have al := hl.al
  have hv : (t.getReg .x21 + k).toNat = (t.getReg .x21).toNat + k.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES, hv,
    decide_eq_true_eq, Bool.and_eq_true]
  omega

/-- `lhu` at `e + k` (`k` even, `k ≤ 22`) is valid. -/
theorem entry_valid {i : Fin LAYERS} {e : Word} {t : MachineState} (hl : EntryAt i e t) (k : ℕ) (hk : k ≤ 22)
    (h2 : k % 2 = 0) : accessValid (e + BitVec.ofNat 64 k) 2 = true := by
  have e1 := hl.add_toNat k (by omega); have := hl.hi; have := hl.al
  simp only [accessValid, rangeValid, MEMORY_BYTES, e1]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  omega

/-! ### Spec side: the layer as SPEC-B's `LayerP` -/

theorem frozen_l (i : Fin LAYERS) : (frozen.layer i).l = nl i := by
  rw [frozen_layer]; simp [ofLayer, LayerP.l]

theorem frozen_radix (i : Fin LAYERS) (c : ℕ) (hc : c < nl i) : (frozen.layer i).radix c = nw i := by
  rw [frozen_layer]; simp [ofLayer, LayerP.radix, List.getD_eq_getElem?_getD, hc]

/-! ### The inputs of one call -/

/-- `q = a0`. -/
def q (s : MachineState) : ℕ := (s.getReg .x10).toNat
/-- The digit `XD[c]`. -/
def xd (s : MachineState) (c : ℕ) : ℕ := (s.getByte (BitVec.ofNat 64 (1352 + c))).toNat
/-- The digits the call records with: none when `a6 = 0`, else `XD[0 .. l-1]`. -/
def digitsOf (i : Fin LAYERS) (s : MachineState) : Option (List ℕ) :=
  if s.getReg .x16 = 0 then none else some ((List.range (nl i)).map (xd s))

/-- The functional program the call runs. -/
def prog (i : Fin LAYERS) (s : MachineState) : Prog (BitVec 128 × List (BitVec 129)) :=
  otsKey (frozen.layer i) (skOf s) i (q s) (digitsOf i s)

/-- Chain `c` of the call, as `Spec.otsKey` runs it. -/
def chainP (i : Fin LAYERS) (s : MachineState) (c : ℕ) : Prog (BitVec 129 × Option (BitVec 129)) :=
  chain (wordAH 1 i 0 (q s)) (wordAH 2 i 0 (q s)) c (skOf s) ((frozen.layer i).radix c)
    ((digitsOf i s).map fun x => x.getD c 0)

/-! ### Machine-side chain values (equal to `chainP`'s, `chain_spec`) -/

/-- The digit the code uses for chain `c`: `XD[c]` when recording, else 0. -/
def xx (s : MachineState) (c : ℕ) : ℕ := if s.getReg .x16 = 0 then 0 else xd s c
def seedQ (i : Fin LAYERS) (s : MachineState) (c : ℕ) : Query := seedQuery (wordAH 1 i 0 (q s)) c (skOf s)
def v0 (H : Hash) (i : Fin LAYERS) (s : MachineState) (c : ℕ) : BitVec 129 := T129 (H (seedQ i s c))
def n1 (i : Fin LAYERS) (s : MachineState) (c : ℕ) : ℕ := nw i - 1 - xx s c
/-- The recorded value (position `w - 1 - x`). -/
def rv (H : Hash) (i : Fin LAYERS) (s : MachineState) (c : ℕ) : BitVec 129 :=
  eval H (walk (wordAH 2 i 0 (q s)) c 0 (v0 H i s c) (n1 i s c))
/-- The chain end. -/
def ev (H : Hash) (i : Fin LAYERS) (s : MachineState) (c : ℕ) : BitVec 129 :=
  eval H (walk (wordAH 2 i 0 (q s)) c (n1 i s c) (rv H i s c) (xx s c))
/-- The inputs of chain `c`, machine order. -/
def chainQs (H : Hash) (i : Fin LAYERS) (s : MachineState) (c : ℕ) : List Query :=
  seedQ i s c :: (qtrace H (walk (wordAH 2 i 0 (q s)) c 0 (v0 H i s c) (n1 i s c)) ++
    qtrace H (walk (wordAH 2 i 0 (q s)) c (n1 i s c) (rv H i s c) (xx s c)))

theorem walk_zero (w0 c p : ℕ) (v : BitVec 129) : walk w0 c p v 0 = pure v := by simp [walk]

theorem chain_spec (H : Hash) (i : Fin LAYERS) (s : MachineState) (c : ℕ) (hc : c < nl i) :
    qtrace H (chainP i s c) = chainQs H i s c ∧ (eval H (chainP i s c)).1 = ev H i s c ∧
      (s.getReg .x16 ≠ 0 → (eval H (chainP i s c)).2 = some (rv H i s c)) := by
  have hr := frozen_radix i c hc
  unfold chainP chainQs ev rv n1 v0 xx seedQ
  rw [hr]
  by_cases hf : s.getReg .x16 = 0
  · simp only [digitsOf, hf, if_true, Option.map_none, chain, chainStart]
    simp [walk_zero]
  · have hd : (digitsOf i s).map (fun x => x.getD c 0) = some (xd s c) := by
      simp only [digitsOf, if_neg hf, Option.map_some]
      simp [hc]
    rw [hd]
    simp only [chain, chainStart, hf, if_false]
    simp

/-! ### Costs -/

/-- Extra cost per chain when recording (`lbu`, `jal REC`, REC). -/
def fx (s : MachineState) : ℕ := if s.getReg .x16 = 0 then 0 else 17
def chainK (i : Fin LAYERS) (s : MachineState) : ℕ := 61 + 15 * (nw i - 1) + fx s
def chainC (i : Fin LAYERS) (s : MachineState) : ℕ := 190 + 144 * (nw i - 1) + fx s
/-- Steps of one call: prologue 12, the chains, `li/ld/jal` 3, HN 4, return 1. -/
def steps (i : Fin LAYERS) (s : MachineState) : ℕ := 12 + nl i * chainK i s + 3 + 4 + 1
def cycles (i : Fin LAYERS) (s : MachineState) : ℕ := 12 + nl i * chainC i s + 3 + (3 + 130 * nb i) + 1

/-! ### Pre / Post -/

/-- Memory OTSKEY may write: CB, PB up to the bitmap word, and (recording) the layer's slots and the tail. -/
def Wr (i : Fin LAYERS) (s : MachineState) (a : Word) : Prop :=
  CB.contains a ∨ (PB.sub 0 (16 * nl i + 16)).contains a ∨
    (s.getReg .x16 ≠ 0 ∧ ((slot0 i ≤ a.toNat ∧ a.toNat < slot0 i + 16 * nl i) ∨ TAIL.contains a))

structure Pre (i : Fin LAYERS) (s : MachineState) : Prop where
  ent : EntryAt i (s.getReg .x21) s
  q : q s < 2 ^ 40
  cb48 : s.getMem 0xb0 = 0
  cb56 : s.getMem 0xb8 = 0
  pbz : ∀ j < 6, s.getMem (BitVec.ofNat 64 (1232 + 8 * j)) = 0
  link : (s.getReg .x4).toNat % 2 = 0
  digits : s.getReg .x16 ≠ 0 → ∀ c < nl i, xd s c < nw i

/-- The registers OTSKEY may change (with its callees' links t5, t6). -/
def clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x24, .x25, .x28, .x29, .x30, .x31]

/-- What OTSKEY leaves. -/
structure Post (H : Hash) (i : Fin LAYERS) (s t : MachineState) : Prop where
  /-- The public key at NB[8..23]. -/
  opk : read128 t 0xc8 = (eval H (prog i s)).1
  /-- Recording: slot `c` of the layer holds `lo` of the recorded value `c`. -/
  slots : s.getReg .x16 ≠ 0 → ∀ c < nl i,
    read128 t (BitVec.ofNat 64 (slot0 i + 16 * c)) = lo (((eval H (prog i s)).2).getD c 0)
  /-- Recording: extra bit `bit0 + c` is ORed with `x` of the recorded value `c`; other tail bits stay. -/
  bits : s.getReg .x16 ≠ 0 → ∀ b < 256, tailBit t b = (tailBit s b ||
    (decide (bit0 i ≤ b ∧ b < bit0 i + nl i) && xbit (((eval H (prog i s)).2).getD (b - bit0 i) 0)))
  /-- Nothing else written. -/
  frame : ∀ a, ¬ Wr i s a → ¬ (NB.sub 8 32).contains a → t.getMem a = s.getMem a
  cb48 : t.getMem 0xb0 = 0
  cb56 : t.getMem 0xb8 = 0
  regs : RegsPreserved s t clob

/-! ### Branch segments -/

section Segs
variable {image : Image} (B : Blocks image) (H : Hash)

/-- `beq a6, zero; lbu a7, XD(s9)`: from +0x48 to +0x50, reading the digit when recording. -/
theorem seg_digit (t : MachineState) (hpc : t.pc = B.entry + 0x48)
    (hv : t.getReg .x16 ≠ 0 → accessValid (t.getReg .x25 + signExtend12 0x548) 1 = true) :
    ∃ u, Reaches H image t u (if t.getReg .x16 = 0 then 1 else 2) (if t.getReg .x16 = 0 then 1 else 2) [] ∧
      u.pc = B.entry + 0x50 ∧
      u.getReg .x17 = (if t.getReg .x16 = 0 then t.getReg .x17 else
        (t.getByte (t.getReg .x25 + signExtend12 0x548)).zeroExtend 64) ∧
      (∀ r, r ≠ .x17 → u.getReg r = t.getReg r) ∧ (∀ a, u.getMem a = t.getMem a) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.br1 t hpc)
    (show classify (.base (.BEQ .x16 .x0 8)) = some (.branch .eq .x16 .x0 8) from rfl) rfl
  have hx0 : t.getReg .x0 = 0 := rfl
  rw [hpc, B.pc48, B.pc48'] at h
  by_cases hf : t.getReg .x16 = 0
  · replace h : Steps image t 1 1 (t.setPC (B.entry + 0x50)) := by
      convert h using 2; simp [CmpOp.eval, hf, hx0]
    exact ⟨_, (Reaches.of_steps (H := H) h).of_eq (by rw [if_pos hf]) (by rw [if_pos hf]) rfl, rfl,
      by rw [if_pos hf]; rfl, fun r _ => by simp, fun a => rfl⟩
  · have hne : (t.getReg .x16 == t.getReg .x0) = false := by rw [hx0]; simpa using hf
    replace h : Steps image t 1 1 (t.setPC (B.entry + 0x4c)) := by
      convert h using 2; simp only [CmpOp.eval, hne, Bool.false_eq_true, if_false]
    have h2 := ShrincsGolfCandidate.BigRung.M.Lib.Steps.lbu (image := image)
      (s := t.setPC (B.entry + 0x4c)) (B.lbu _ rfl) (by simpa using hv hf)
    rw [show (t.setPC (B.entry + 0x4c)).pc + 4 = B.entry + 0x50 from B.pc4c] at h2
    refine ⟨_, (Reaches.of_steps (H := H) h).trans (Reaches.of_steps h2) |>.of_eq (by rw [if_neg hf])
      (by rw [if_neg hf]) rfl, rfl, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [if_neg hf, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; simp; rfl
    · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]; simp
    · simp

/-- `beq a6, zero; jal t6, REC`: from +0x60 to +0x68, recording when `a6 ≠ 0`. -/
theorem seg_rec (t : MachineState) (hpc : t.pc = B.entry + 0x60)
    (hp : t.getReg .x16 ≠ 0 → SlotAddr (t.getReg .x14) ∧ (t.getReg .x15).toNat < 256)
    (hok : t.getReg .x16 ≠ 0 → B.recOk) :
    ∃ u, Reaches H image t u (if t.getReg .x16 = 0 then 1 else 17) (if t.getReg .x16 = 0 then 1 else 17) [] ∧
      u.pc = B.entry + 0x68 ∧ RegsPreserved t u [.x6, .x7, .x28, .x29, .x31] ∧
      (t.getReg .x16 = 0 → ∀ a, u.getMem a = t.getMem a) ∧
      (t.getReg .x16 ≠ 0 → ∃ t', (∀ r, r ≠ .x31 → t'.getReg r = t.getReg r) ∧ (∀ a, t'.getMem a = t.getMem a) ∧
        M.Lib.REC.Post t' u) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.br2 t hpc)
    (show classify (.base (.BEQ .x16 .x0 8)) = some (.branch .eq .x16 .x0 8) from rfl) rfl
  have hx0 : t.getReg .x0 = 0 := rfl
  rw [hpc, B.pc60, B.pc60'] at h
  by_cases hf : t.getReg .x16 = 0
  · replace h : Steps image t 1 1 (t.setPC (B.entry + 0x68)) := by
      convert h using 2; simp [CmpOp.eval, hf, hx0]
    exact ⟨_, (Reaches.of_steps (H := H) h).of_eq (by rw [if_pos hf]) (by rw [if_pos hf]) rfl, rfl, fun r _ => by simp,
      fun _ a => rfl, fun h => absurd hf h⟩
  · have hne : (t.getReg .x16 == t.getReg .x0) = false := by rw [hx0]; simpa using hf
    replace h : Steps image t 1 1 (t.setPC (B.entry + 0x64)) := by
      convert h using 2; simp only [CmpOp.eval, hne, Bool.false_eq_true, if_false]
    have ok := hok hf
    obtain ⟨t1, st1, pc1, h31, rg1, mm1⟩ := B.callRec ok (t.setPC (B.entry + 0x64)) rfl
    have rg1' : ∀ r, r ≠ .x31 → t1.getReg r = t.getReg r := fun r hr => by rw [rg1 r hr]; simp
    obtain ⟨hsl, hb⟩ := hp hf
    have pre : M.Lib.REC.Pre t1 := ⟨by rw [rg1' _ (by decide)]; exact hsl,
      by show (t1.getReg .x15).toNat < 256; rw [rg1' _ (by decide)]; exact hb,
      by rw [h31]; exact B.even68⟩
    obtain ⟨u, r2, pc2, post⟩ := (M.Lib.REC.contract (B.recb ok) H).call
      ((Reaches.of_steps (H := H) h).trans (Reaches.of_steps st1)) pc1 pre
    rw [h31] at pc2
    refine ⟨u, r2.of_eq (by rw [if_neg hf]) (by rw [if_neg hf]) rfl, pc2, fun r hr => ?_, fun h => absurd h hf,
      fun _ => ⟨t1, rg1', fun a => by rw [mm1]; rfl, post⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [post.regs r (by simp; tauto), rg1' r hr.2.2.2.2]

end Segs

/-! ### Word arithmetic of the code -/

theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e; rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this)

theorem contains_ofNat (r : Region) {x : ℕ} (hx : x < 2 ^ 64) :
    r.contains (BitVec.ofNat 64 x) ↔ r.base ≤ x ∧ x < r.base + r.size := by
  simp [Region.contains, toNat_ofNat_lt hx]

theorem sub_word (w x : ℕ) (hw : 1 ≤ w) (hx : x ≤ w - 1) (hw64 : w < 2 ^ 64) :
    (BitVec.ofNat 64 w + 0xffffffffffffffff) - BitVec.ofNat 64 x = BitVec.ofNat 64 (w - 1 - x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt hw64, toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega), show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 from rfl]
  omega

theorem shl4_add (c k : ℕ) (hc : c < 2 ^ 20) (hk : k < 2 ^ 20) :
    (BitVec.ofNat 64 c <<< 4) + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 16 * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, shl_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem add_ofNat (a k : ℕ) (h : a + k < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt h,
    Nat.mod_eq_of_lt h]

theorem lbu_addr (c : ℕ) (hc : c < 32) :
    BitVec.ofNat 64 c + signExtend12 0x548 = BitVec.ofNat 64 (1352 + c) := by
  rw [show signExtend12 0x548 = BitVec.ofNat 64 1352 from rfl, add_ofNat _ _ (by omega), Nat.add_comm]

/-- `S8 = i << 8 | q << 24`, the code's s8. -/
def S8 (i : Fin LAYERS) (s : MachineState) : Word := (BitVec.ofNat 64 i <<< 8) ||| (s.getReg .x10 <<< 24)

theorem S8_tag (i : Fin LAYERS) (s : MachineState) (hq : q s < 2 ^ 40) (tag : ℕ) (ht : tag < 256) :
    (S8 i s ||| BitVec.ofNat 64 tag).toNat = wordAH tag i 0 (q s) := by
  have e : s.getReg .x10 = BitVec.ofNat 64 (q s) := eq_ofNat_of_toNat rfl
  unfold S8; rw [e]
  exact ah_word i (q s) tag (by have := fin4 i; omega) hq ht

theorem W_toNat (b : Bool) : (W b).toNat = b.toNat := by
  cases b <;> rfl

theorem W_shl (b : Bool) (c : ℕ) (hc : c < 63) : (W b <<< c).toNat = 2 ^ c * b.toNat := by
  have : 2 ^ c < 2 ^ 63 := Nat.pow_lt_pow_right (by norm_num) hc
  rw [shl_toNat _ _ (by rw [W_toNat]; cases b <;> simp <;> omega), W_toNat, Nat.mul_comm]

theorem xbit_toNat (v : BitVec 129) : (xbit v).toNat = v.toNat / 2 ^ 128 := by
  rw [xbit, ShrincsGolfCandidate.BigRung.M.Lib.bit_toNat]; have := v.isLt; omega

theorem regs_mono {s t : MachineState} {L L' : List Reg} (h : RegsPreserved s t L) (hL : ∀ r ∈ L, r ∈ L') :
    RegsPreserved s t L' := fun r hr => h r (fun m => hr (hL r m))

theorem data_not' (r : Region) (hr : r.base + r.size ≤ 16776576) (a : Word) (ha : 16776576 ≤ a.toNat) :
    ¬ r.contains a := by
  simp only [Region.contains]; omega

theorem data_not (r : Region) (hr : r.base + r.size ≤ 16776576) (j : ℕ) (hj : j < 79) :
    ¬ r.contains (BitVec.ofNat 64 (Rv.DATA.base + 8 * j)) := by
  rw [contains_ofNat _ (by simp [Rv.DATA]; omega)]; simp [Rv.DATA]; omega

/-! ### The loop invariant at the head (after `c` chains) -/

structure Inv (H : Hash) (i : Fin LAYERS) (s : MachineState) (c : ℕ) (t : MachineState) : Prop where
  x21 : t.getReg .x21 = s.getReg .x21
  x24 : t.getReg .x24 = S8 i s
  x25 : t.getReg .x25 = BitVec.ofNat 64 c
  x14 : t.getReg .x14 = BitVec.ofNat 64 (slot0 i + 16 * c)
  x15 : t.getReg .x15 = BitVec.ofNat 64 (bit0 i + c)
  regs : RegsPreserved s t clob
  mem : ∀ a, ¬ Wr i s a → t.getMem a = s.getMem a
  cb48 : t.getMem 0xb0 = 0
  cb56 : t.getMem 0xb8 = 0
  pb0 : t.getMem 832 = S8 i s ||| 3
  slots : ∀ j < c, t.getMem (BitVec.ofNat 64 (840 + 16 * j)) = lo64 (lo (ev H i s j)) ∧
    t.getMem (BitVec.ofNat 64 (848 + 16 * j)) = hi64 (lo (ev H i s j))
  bm : t.getMem (BitVec.ofNat 64 (840 + 16 * nl i)) = BitVec.ofNat 64 (bitsNat ((List.range c).map (ev H i s)))
  rslots : s.getReg .x16 ≠ 0 → ∀ j < c, read128 t (BitVec.ofNat 64 (slot0 i + 16 * j)) = lo (rv H i s j)
  rbits : s.getReg .x16 ≠ 0 → ∀ b < 256, tailBit t b =
    (tailBit s b || (decide (bit0 i ≤ b ∧ b < bit0 i + c) && xbit (rv H i s (b - bit0 i))))

end ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY
