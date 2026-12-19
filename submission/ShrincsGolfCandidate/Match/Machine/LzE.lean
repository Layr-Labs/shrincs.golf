-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): `bEnd` at 0x266c; its entry, back jump and exit re-encoded.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): the generator runs from `bR1` (0x5988), `bR2` (0x5aa8) and `bEnd` (0x6a20); the record body is two blocks (`brec_virt`); `BGap`.
-- Modified 2026-12-18 (Yukon, R-b0: the search books generated at start-up): `bgenCode` (47 words at 0x6a20) writes words 1, 4 and 5 of the 47 band records of `Lower.books` from the stored words (`booksSparseNat` -> `booksNat`, `bgen_run`).
import ShrincsGolfCandidate.Match.Machine.Lz
-- Added 2026-12-16 (Yukon, packed data): an unpacking pass whose packed stream lies outside the part it writes; base PiHiker PR 984.


namespace ShrincsGolfCandidate.S2769.Machine.Lz

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)

set_option maxRecDepth 8000

def lzRunE (n e : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    match lzHead n M r w with
    | none => none
    | some (L, src, r') =>
      match lzCopy n L M src w with
      | none => none
      | some M' =>
        if w + L = e then some M' else if w + L < e then lzRunE n e f M' r' (w + L) else none

theorem loop_runE {im : Image} {base : Word} (hc : CodeAt im base lzLoopCode)
    {B n e : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) (he : e ≤ n) :
    ∀ (f M r w Mf : Nat) (s : MachineState), w ≤ e → r ≤ n →
      lzRunE n e f M r w = some Mf →
      s.pc = base → s.getReg .x10 = W (B + r) → s.getReg .x11 = W (B + w) →
      s.getReg .x12 = W (B + e) → BytesAt s B n M →
      ∃ t k, k ≤ 6 * (e - w) + 8 * (n - r) ∧ Steps im s k k t ∧ t.pc = base + W (4 * 26) ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x12 = s.getReg .x12 ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro f
  induction f with
  | zero => intro M r w Mf s _ _ h; rw [lzRunE] at h; cases h
  | succ f ih =>
    intro M r w Mf s hw hr hrun hp h10 h11 h12 hb
    rw [lzRunE] at hrun
    split at hrun
    · cases hrun
    · rename_i L src r' hhead
      split at hrun
      · cases hrun
      · rename_i M' hcopy
        obtain ⟨u, k1, hk1, hrr, hr', hL1, hL2, st1, hupc, hu7, hu6, hu10, hu11, hu12, hu2, humem⟩ :=
          head_run hc hBn hhead (hw.trans he) hp h10 h11 hb
        obtain ⟨hsrcL, hwL⟩ := lzCopy_bounds L M src w M' hL1 hcopy
        have hr'n : r' ≤ n := by rcases hr' with h | h <;> omega
        obtain ⟨v, st2, hvpc, hv11, hv10, hv12, hv2, hvb, hvout⟩ :=
          copy_run (CodeAt.sub hc 19 6 (by decide)) hB hBn L M src w M' u hL1 hL2 hcopy hupc
            hu7 hu11 hu6 (hb.congr humem)
        rw [pc_add] at hvpc
        obtain ⟨x, st3, hxpc, hx10, hx11, hx12, hx2, hxmem⟩ :=
          end_run (CodeAt.sub hc 25 1 (by decide)) v hvpc (a := B + (w + L)) (b := B + e)
            (by omega) (by omega) hv11 (hv12.trans (hu12.trans h12))
        have hxb : BytesAt x B n M' := hvb.congr hxmem
        have hxout : MemEqOutside [(B, B + n)] s x := fun a ha =>
          (hxmem a).trans ((hvout a ha).trans (humem a))
        have hx2' : x.getReg .x2 = s.getReg .x2 := by rw [hx2, hv2, hu2]
        have hx12' : x.getReg .x12 = s.getReg .x12 := hx12.trans h12.symm
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', hx12', hxb, hxout⟩
        · rename_i hmore
          split at hrun
          · rename_i hlt
            rw [if_neg (by omega)] at hxpc
            obtain ⟨t, k2, hk2, st4, htpc, ht2, ht12, htb, htout⟩ :=
              ih M' r' (w + L) Mf x (by omega) hr'n hrun hxpc (hx10.trans (hv10.trans hu10))
                hx11 hx12 hxb
            exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
              ht2.trans hx2', ht12.trans hx12', htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
          · cases hrun

theorem BytesAt.dataAt_le {s : MachineState} {B n e M : Nat} {target : List Byte}
    (hb : BytesAt s B n M) (hB : B % 8 = 0) (he8 : e % 8 = 0) (he : e ≤ n) (hBn : B + n < 2 ^ 64)
    (hlen : target.length = e) (hm : bytesMatch target M 0 = true) : DataAt target B s :=
  BytesAt.dataAt (n := e) (fun i hi => hb i (by omega)) hB he8 (by omega) hlen hm

theorem byteOf_shiftRight (M d i : Nat) : byteOf (M >>> (8 * d)) i = byteOf M (d + i) := by
  unfold byteOf
  rw [← Nat.shiftRight_add, Nat.mul_add]

theorem BytesAt.suffix {s : MachineState} {B n M : Nat} (hb : BytesAt s B n M) (d : Nat)
    (hd : d ≤ n) : BytesAt s (B + d) (n - d) (M >>> (8 * d)) := by
  intro i hi
  rw [byteOf_shiftRight, Nat.add_assoc]
  exact hb (d + i) (by omega)

theorem Steps.of_jr {im : Image} {s : MachineState} {rs1 : Reg}
    (hf : fetch im s = some (.base (.JALR .x0 rs1 0#12))) :
    Steps im s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-! ### Yukon R-b0: the search books generated at start-up (`bgenCode`, `bgen_run`)

The first pass leaves the books window `[0xff2970, 0xff35b0)` (the four layers' search books, `Lower.books`)
with each layer's 32-byte header and, per band record (64 bytes), words 0 (`cap | md << 32`), 2, 3, 6 (`ds`) and
7 (`n = hi - lo`); record 0's word 5 holds `32 - f`.  The generator (`bgenCode`, 47 words at `0x6a20`, entered
from the F-row generator's exit) writes words 1 (`e | b << 32`), 4 (`(-md) remu md`) and 5 (`es | bs << 32`) of
every record, layer by layer (`bSt`), and returns to `0x51ac`. -/

section BGen

def bgenCode : List (BitVec 32) := [
  0x00ff32b7#32, 0x97028293#32, 0x0002b383#32, 0x0182be03#32, 0x00700337#32, 0x00100613#32,
  0x02028293#32, 0x0282be83#32, 0x0002b683#32, 0x0206d713#32, 0x02069693#32, 0x0206d693#32,
  0x02039813#32, 0x00680833#32, 0x0102b423#32, 0x40e00833#32, 0x02e87833#32, 0x0302b023#32,
  0x0302b783#32, 0x00f037b3#32, 0x03000813#32, 0x00f85833#32, 0x00263793#32, 0xfff78793#32,
  0x00f87833#32, 0x030686b3#32, 0x00263793#32, 0x03d787b3#32, 0x02000813#32, 0x40f80833#32,
  0x03070733#32, 0x02071813#32, 0x00d80833#32, 0x0302b423#32, 0x0382b783#32, 0x02f68833#32,
  0x01030333#32, 0x02f70833#32, 0x010383b3#32, 0x00f60633#32, 0x04028293#32, 0xfffe0e13#32,
  0xf60e1ce3#32, 0x00ff3837#32, 0x5b080813#32, 0xf5029ae3#32, 0xed4fe06f#32]

theorem bgenCode_length : bgenCode.length = 47 := rfl

abbrev bInitCode : List (BitVec 32) := bgenCode.take 2
abbrev bRecCode : List (BitVec 32) := (bgenCode.drop 8).take 35

/-! Yukon R-h2 (idea: Yukon K5; holes: unit P1's prepare subroutine): the generator runs from three places.
`bR1` (30 words at 0x5988, prepare words 221..250): record words 0..28 and `j 0x5aa8`.
`bR2` (16 words at 0x5aa8, prepare words 293..308): record words 29..34 (the loop branch re-encoded), `j 0x6a20`,
the start (`bInitCode`, entered at 0x5ac4) and the layer header (0x5acc) with `j 0x5988`.
`bEnd` (5 words at 0x266c, in the twins free words; Yukon R-f2): the end check (`beq` and `j 0x5acc` in place of the far `bne`) and the exit. -/
abbrev bLayerCode : List (BitVec 32) := (bgenCode.drop 2).take 6 ++ [0xea5ff06f#32]
abbrev bRecACode : List (BitVec 32) := (bgenCode.drop 8).take 29 ++ [0x0ac0006f#32]
abbrev bRecBCode : List (BitVec 32) := (bgenCode.drop 37).take 5 ++ [0xec0e16e3#32]
abbrev bToECode : List (BitVec 32) := [0xbadfc06f#32]
abbrev bChkCode : List (BitVec 32) := (bgenCode.drop 43).take 2 ++ [0x01028463#32]
abbrev bBackCode : List (BitVec 32) := [0x4540306f#32]
def bExit : BitVec 32 := 0x3310206f#32

def bR1 : List (BitVec 32) := bRecACode
def bR2 : List (BitVec 32) := bRecBCode ++ (bToECode ++ (bInitCode ++ bLayerCode))
def bEnd : List (BitVec 32) := bChkCode ++ (bBackCode ++ [bExit])

theorem bR1_length : bR1.length = 30 := rfl
theorem bR2_length : bR2.length = 16 := rfl
theorem bEnd_length : bEnd.length = 5 := rfl

/-- Yukon R-h2: the signer gap holds `bR1` at gap word 307 (0x5988) and `bR2` at gap word 379 (0x5aa8). -/
def BGap (g : List (BitVec 32)) : Prop := (g.drop 307).take 30 = bR1 ∧ (g.drop 379).take 16 = bR2

shrincs_block bInitBlock := symRun {} bInitCode 0x5ac4#64 2
shrincs_block bLayerBlock := symRun {} bLayerCode 0x5acc#64 7
-- The original record block (35 words), kept as a reference for the composed run.
shrincs_block bRecBlock := symRun {} bRecCode 0x6a40#64 35
shrincs_block bRecABlock := symRun {} bRecACode 0x5988#64 30
shrincs_block bRecBBlock := symRun {} bRecBCode 0x5aa8#64 6
shrincs_block bToEBlock := symRun {} bToECode 0x5ac0#64 1
shrincs_block bChkBlock := symRun {} bChkCode 0x266c#64 3
shrincs_block bBackBlock := symRun {} bBackCode 0x2678#64 1

structure BS where
  e : Word
  b : Word
  lo : Word
  cnt : Word
  c : Word

def regsBS (s : MachineState) : BS :=
  ⟨s.getReg .x6, s.getReg .x7, s.getReg .x12, s.getReg .x28, s.getReg .x29⟩

def bMd (w0 : Word) : Word := BinOp.eval .srl w0 32#64
def bCap (w0 : Word) : Word := BinOp.eval .srl (BinOp.eval .sll w0 32#64) 32#64
def bEs (g : BS) (w0 ds : Word) : Word :=
  BinOp.eval .mul (bCap w0) (BinOp.eval .and (BinOp.eval .srl 48#64 (BinOp.eval .sltu 0#64 ds))
    (BinOp.eval .add (BinOp.eval .sltu g.lo 2#64) 18446744073709551615#64))
def bBs (g : BS) (w0 : Word) : Word :=
  BinOp.eval .mul (bMd w0) (BinOp.eval .sub 32#64 (BinOp.eval .mul (BinOp.eval .sltu g.lo 2#64) g.c))

def bOuts (g : BS) (w0 ds : Word) : List Word :=
  [BinOp.eval .add (BinOp.eval .sll g.b 32#64) g.e,
   BinOp.eval .remu (BinOp.eval .sub 0#64 (bMd w0)) (bMd w0),
   BinOp.eval .add (BinOp.eval .sll (bBs g w0) 32#64) (bEs g w0 ds)]

def bStep (g : BS) (w0 ds n : Word) : BS :=
  ⟨BinOp.eval .add g.e (BinOp.eval .mul (bEs g w0 ds) n), BinOp.eval .add g.b (BinOp.eval .mul (bBs g w0) n),
   BinOp.eval .add g.lo n, BinOp.eval .add g.cnt 18446744073709551615#64, g.c⟩

theorem regsBS_mk {t : MachineState} {g : BS} (h6 : t.getReg .x6 = g.e) (h7 : t.getReg .x7 = g.b)
    (h12 : t.getReg .x12 = g.lo) (h28 : t.getReg .x28 = g.cnt) (h29 : t.getReg .x29 = g.c) : regsBS t = g := by
  cases g; simp only [regsBS] at *; rw [h6, h7, h12, h28, h29]

theorem bx5_off {s : MachineState} {a : Nat} (h5 : s.getReg .x5 = W a) (ha : a + 64 < 2 ^ 64) (k : Nat)
    (hk : k < 64) : s.getReg .x5 + BitVec.ofNat 64 k = W (a + k) := by
  rw [h5]; exact bv_ofNat_add a k

theorem brec_obl (s : MachineState) {a : Nat} (ha2 : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0) (h5 : s.getReg .x5 = W a) :
    bRecBlock.res.obligs s := by
  have v (k : Nat) (hk : k < 64) (hk8 : k % 8 = 0) : accessValid (s.getReg .x5 + BitVec.ofNat 64 k) 8 = true := by
    rw [h5, bv_ofNat_add a k]
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  simp only [bRecBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  exact ⟨v 56 (by omega) rfl, v 40 (by omega) rfl, v 48 (by omega) rfl, v 32 (by omega) rfl, v 8 (by omega) rfl,
    v 0 (by omega) rfl⟩

theorem breca_obl (s : MachineState) {a : Nat} (ha2 : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0) (h5 : s.getReg .x5 = W a) :
    bRecABlock.res.obligs s := by
  have v (k : Nat) (hk : k < 64) (hk8 : k % 8 = 0) : accessValid (s.getReg .x5 + BitVec.ofNat 64 k) 8 = true := by
    rw [h5, bv_ofNat_add a k]
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  simp only [bRecABlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  exact ⟨v 56 (by omega) rfl, v 40 (by omega) rfl, v 48 (by omega) rfl, v 32 (by omega) rfl, v 8 (by omega) rfl,
    v 0 (by omega) rfl⟩

def bCellOff (c : Nat) : Nat := [8, 32, 40].getD c 0

theorem bne_cell {s : MachineState} {a : Nat} (h5 : s.getReg .x5 = W a) (ha : a + 64 < 2 ^ 64) {q : Word}
    {k : Nat} (hk : k < 64) (hq : q ≠ W (a + k)) : q ≠ s.getReg .x5 + BitVec.ofNat 64 k := by
  rw [h5, bv_ofNat_add a k]; exact hq

theorem brd_rec (s : MachineState) (off : Word) (v : E)
    (h : readMem {} ⟨some (.reg .x5), off⟩ bRecBlock.res.st.mem = some (v, [])) :
    (bRecBlock.res.toState s).getMem (s.getReg .x5 + off) = v.eval s :=
  Result.toState_getMem_of_read bRecBlock.res s h trivial

theorem brec_virt (s : MachineState)
    {a : Nat} (ha2 : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0) (h5 : s.getReg .x5 = W a) :
    (bRecBlock.res.toState s).getReg .x5 = W (a + 64) ∧
      regsBS (bRecBlock.res.toState s) = bStep (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56))) ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s (bRecBlock.res.toState s) ∧
      (∀ c < 3, (bRecBlock.res.toState s).getMem (W (a + bCellOff c)) =
        (bOuts (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48)))).getD c 0) ∧
      (∀ q : Word, q ≠ W (a + 8) → q ≠ W (a + 32) → q ≠ W (a + 40) → (bRecBlock.res.toState s).getMem q = s.getMem q) := by
  have e0 : s.getReg .x5 = W a := h5
  have e48 : W a + 48#64 = W (a + 48) := bv_ofNat_add a 48
  have e56 : W a + 56#64 = W (a + 56) := bv_ofNat_add a 56
  refine ⟨?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
  · simp only [Result.toState_getReg, bRecBlock.res, RegFile.get, E.eval, BinOp.eval, h5]
    exact bv_ofNat_add a 64
  · apply regsBS_mk <;>
      simp only [Result.toState_getReg, bRecBlock.res, RegFile.get, E.eval, BinOp.eval, e0, e48, e56, bStep,
        bEs, bBs, bCap, bMd, regsBS]
    all_goals rfl
  · intro c hc
    match c, hc with
    | 0, _ =>
      rw [show bCellOff 0 = 8 from rfl]
      rw [show W (a + 8) = s.getReg .x5 + BitVec.ofNat 64 8 by rw [h5]; exact (bv_ofNat_add a 8).symm]
      refine (brd_rec s _ _ rfl).trans ?_
      simp only [E.eval, BinOp.eval, e0, e48, e56, bOuts, bEs, bBs, bCap, bMd, regsBS, List.getD_cons_zero]
    | 1, _ =>
      rw [show bCellOff 1 = 32 from rfl]
      rw [show W (a + 32) = s.getReg .x5 + BitVec.ofNat 64 32 by rw [h5]; exact (bv_ofNat_add a 32).symm]
      refine (brd_rec s _ _ rfl).trans ?_
      simp only [E.eval, BinOp.eval, e0, e48, e56, bOuts, bEs, bBs, bCap, bMd, regsBS, List.getD_cons_zero,
        List.getD_cons_succ]
    | 2, _ =>
      rw [show bCellOff 2 = 40 from rfl]
      rw [show W (a + 40) = s.getReg .x5 + BitVec.ofNat 64 40 by rw [h5]; exact (bv_ofNat_add a 40).symm]
      refine (brd_rec s _ _ rfl).trans ?_
      simp only [E.eval, BinOp.eval, e0, e48, e56, bOuts, bEs, bBs, bCap, bMd, regsBS, List.getD_cons_zero,
        List.getD_cons_succ]
      all_goals rfl
  · intro q h8 h32 h40
    apply Result.toState_getMem_frame
    simp only [bRecBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact bne_cell h5 (by omega) (by decide) h40
    · exact bne_cell h5 (by omega) (by decide) h32
    · exact bne_cell h5 (by omega) (by decide) h8

set_option maxRecDepth 100000 in
/-- Yukon R-h2: the record body runs as `bRecACode` at 0x5988 (all its loads and stores) and `bRecBCode`
(registers only, at 0x5aa8); registers and memory end as in the 35-word reference block. -/
theorem brec_run {im : Image} (hcA : CodeAt im 0x5988#64 bRecACode) (hcB : CodeAt im 0x5aa8#64 bRecBCode)
    (s : MachineState) (hpc : s.pc = 0x5988#64)
    {a : Nat} (ha2 : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0) (h5 : s.getReg .x5 = W a) :
    ∃ t cy, Steps im s 36 cy t ∧ cy ≤ 141 ∧
      t.pc = (if (bStep (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).cnt = 0#64
        then 0x5ac0#64 else 0x5988#64) ∧
      t.getReg .x5 = W (a + 64) ∧
      regsBS t = bStep (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56))) ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s t ∧
      (∀ c < 3, t.getMem (W (a + bCellOff c)) =
        (bOuts (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48)))).getD c 0) ∧
      (∀ q : Word, q ≠ W (a + 8) → q ≠ W (a + 32) → q ≠ W (a + 40) → t.getMem q = s.getMem q) := by
  have stA := symRun_sound bRecABlock hcA s hpc (breca_obl s ha2 ha8 h5)
  let u := bRecABlock.res.toState s
  have stB := symRun_sound bRecBBlock hcB u rfl (by simp only [bRecBBlock.res, Result.obligs, Oblig.all])
  let t := bRecBBlock.res.toState u
  let v := bRecBlock.res.toState s
  have hmA : bRecABlock.res.st.mem = bRecBlock.res.st.mem := rfl
  have hm : ∀ q, t.getMem q = v.getMem q := fun q => by
    have h1 : t.getMem q = u.getMem q := SymState.memEq_of_nil rfl u _ q
    rw [h1]
    show (bRecABlock.res.toState s).getMem q = (bRecBlock.res.toState s).getMem q
    simp only [Result.toState, SymState.toState_getMem, hmA]
  have hr : ∀ r, t.getReg r = v.getReg r := by
    intro r
    cases r <;> simp only [t, u, v, Result.toState_getReg, bRecBBlock.res, bRecABlock.res, bRecBlock.res,
      RegFile.get, E.eval, BinOp.eval]
  obtain ⟨v5, vg, vpres, vcell, vfr⟩ := brec_virt s ha2 ha8 h5
  refine ⟨t, _, stA.trans stB, by decide, ?_, (hr _).trans v5, ?_, fun r h => (hr r).trans (vpres r h),
    fun c hc => (hm _).trans (vcell c hc), fun q h1 h2 h3 => (hm q).trans (vfr q h1 h2 h3)⟩
  · simp only [t, u, Result.toState_pc, Result.toState_getReg, bRecBBlock.res, bRecABlock.res, RegFile.get, E.eval,
      CmpOp.eval, BinOp.eval, bStep, regsBS]
    by_cases h : s.getReg Reg.x28 + 18446744073709551615#64 = 0#64 <;> simp [h]
  · rw [show regsBS t = regsBS v by simp only [regsBS, hr]]; exact vg

def bRecOff : List Nat := [32,96,160,224,288,352,416,480,544,608,704,768,832,896,960,1024,1088,1152,1216,1280,1344,1408,1472,1536,1632,1696,1760,1824,1888,1952,2016,2080,2144,2208,2304,2368,2432,2496,2560,2624,2688,2752,2816,2880,2944,3008,3072]
def bW0L : List Word := [0x480014c954#64,0x200000026df#64,0x1000000093a#64,0x8000000356#64,0x4000000183#64,0x20000000c9#64,0x1000000073#64,0x1000000048#64,0x10000003f#64,0x8#64,0x5a000f7534#64,0x2000000257f#64,0x1000000090f#64,0x800000034d#64,0x3600000180#64,0x20000000b8#64,0x100000006e#64,0x2000000046#64,0x100000046#64,0x100000051#64,0x100000009#64,0x100000009#64,0x3#64,0x3#64,0x500013e2da#64,0x20000002814#64,0x1000000095d#64,0x800000035b#64,0x3c00000184#64,0x20000000c3#64,0x1000000072#64,0x1000000048#64,0x10000003f#64,0x8#64,0x8000000000001#64,0x10000001c5c#64,0x80000005dd#64,0x2400000222#64,0x20000000da#64,0x10000000a0#64,0x2000000079#64,0x100000079#64,0x10000008c#64,0x10000000d#64,0x10000000d#64,0x5#64,0x5#64]
def bDsL : List Word := [0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x48#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x48#64]
def bNL : List Word := [0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x40#64,0x80#64,0x100#64,0x200#64,0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x40#64,0x78#64,0x8#64,0xf0#64,0x10#64,0x1e0#64,0x20#64,0x3c0#64,0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x40#64,0x80#64,0x100#64,0x200#64,0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x27#64,0x19#64,0x4e#64,0x32#64,0x9c#64,0x64#64,0x138#64]
def bBaseL : List Word := [0xad3320#64,0xb0ef60#64,0xad9bc0#64,0x98ec00#64]
def bCntL : List Word := [0xa#64,0xe#64,0xa#64,0xd#64]
def bCL : List Word := [0x10#64,0x10#64,0x10#64,0x18#64]
def bStarts : List Nat := [0,10,24,34]
def booksSparseNat : Nat := 0x13800000000000000480000000000000000000000000000000000000000000d4000000000000000310000000000000000000000000000000005000000000000006400000000000000480000000000000000000000000000000000000000000d97c0000000000138310000000000000000000000000000000005000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000032000000000000000000000000010000000d0000000000000032000000000000000000000000000000000000000000000000000000000000000000000000104e32000000000000000000000000010000000d000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000100032000000000000000000000000010000008c0000000000000019000000000000000000000000000000000000000000000000000000000000000000000000202732000000000000000000000000010000007900000000000000270000000000000000000000000000000000000000000000000000000000000000000000002000320000000000000000000000002000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000030003200000000000000000000000010000000a0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000040003200000000000000000000000020000000da00000000000000080000000000000000000000000000000000000000000000000000000000000000000000005000320000000000000000000000002400000222000000000000000400000000000000000000000000000000000000000000000000000000000000000000000060003200000000000000000000000080000005dd00000000000000020000000000000000000000000000000000000000000000000000000000000000000000007000320000000000000000000000010000001c5c00000000000000010000000000000000000000000000001800000000000000000000000000000000000000000000020400000000000000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec00000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000002100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000100022000000000000000000000000100000004800000000000000400000000000000000000000000000000000000000000000000000000000000000000000002000220000000000000000000000001000000072000000000000002000000000000000000000000000000000000000000000000000000000000000000000000030002200000000000000000000000020000000c300000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000220000000000000000000000003c000001840000000000000008000000000000000000000000000000000000000000000000000000000000000000000000500022000000000000000000000000800000035b0000000000000004000000000000000000000000000000000000000000000000000000000000000000000000600022000000000000000000000001000000095d000000000000000200000000000000000000000000000000000000000000000000000000000000000000000070002200000000000000000000000200000028140000000000000001000000000000000000000000000000100000000000000000000000000000000000000000000002040000000000000000000000500013e2da000000000000000a000000000013e2da0000000000b1b8a80000000000ad9bc000000000000003c000000000000000480000000000000000000000000000000000000000000d4000000000000000110000000000000000000000000000000003000000000000002000000000000000480000000000000000000000000000000000000000000e4e000000000003c011000000000000000000000000000000000300000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000100000009000000000000001000000000000000000000000000000000000000000000000000000000000000000000000010f012000000000000000000000000010000000900000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000100012000000000000000000000000010000005100000000000000080000000000000000000000000000000000000000000000000000000000000000000000002078120000000000000000000000000100000046000000000000007800000000000000000000000000000000000000000000000000000000000000000000000020001200000000000000000000000020000000460000000000000040000000000000000000000000000000000000000000000000000000000000000000000000300012000000000000000000000000100000006e000000000000002000000000000000000000000000000000000000000000000000000000000000000000000040001200000000000000000000000020000000b8000000000000001000000000000000000000000000000000000000000000000000000000000000000000000050001200000000000000000000000036000001800000000000000008000000000000000000000000000000000000000000000000000000000000000000000000600012000000000000000000000000800000034d0000000000000004000000000000000000000000000000000000000000000000000000000000000000000000700012000000000000000000000001000000090f0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000800012000000000000000000000002000000257f00000000000000010000000000000000000000000000001000000000000000000000000000000000000000000000020400000000000000000000005a000f7534000000000000000e00000000000f75340000000000b61de80000000000b0ef60000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000000100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000100002000000000000000000000000100000004800000000000000400000000000000000000000000000000000000000000000000000000000000000000000002000020000000000000000000000001000000073000000000000002000000000000000000000000000000000000000000000000000000000000000000000000030000200000000000000000000000020000000c900000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000020000000000000000000000004000000183000000000000000800000000000000000000000000000000000000000000000000000000000000000000000050000200000000000000000000000080000003560000000000000004000000000000000000000000000000000000000000000000000000000000000000000000600002000000000000000000000001000000093a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000070000200000000000000000000000200000026df0000000000000001000000000000000000000000000000100000000000000000000000000000000000000000000002040000000000000000000000480014c954000000000000000a000000000014c9540000000000b157880000000000ad3320

def booksNat : Nat := 0x13800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b1b8c000ac1bc00000000000000008000000000000010000000000000000000000002000000bd000000000000000000000000000000000000000000000220000b198c000a04bc0000000010000003f000000000000008000000000000000000000020000000d8000000000000000000000000000000000000000001000220000b098c000998bc0000000100000004800000000000000400000000000000000000002000000156000000000000000000000000000000000000000002000220000b018c0009433c0000000100000007200000000000000200000000000000000000004000000249000000000000000000000000000000000000000003000220000af98c0008fa1c000000020000000c30000000000000010000000000000000000000780000048c000000000000000100000000000000000000000004000220000af20c0008b15c00000003c0000018400000000000000080000000000000000000010000000a11000000000000000000000000000000000000000005000220000aea0c000860d40000000800000035b00000000000000040000000000000000000020000001c17000000000000000000000000000000000000000006000220000ae20c0007f0780000001000000095d0000000000000002000000000000000000004000000783c000000000000000000000000000000000000000007000220000ada0c000700000000002000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b1b8a80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b61e0000afe1600000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b61e0000afd860000000000000000300000000000001e0000000000000000000000020000001b000000000000000000000000000000000000000000000120000b5e20000acae6000000001000000090000000000000010000000000000000000000020000001b0000000000000000000000000000000000000000010f0120000b5e00000ac9360000000010000000900000000000000f000000000000000000000002000000f3000000000000000000000000000000000000000001000120000b5c200009e56600000000100000051000000000000000800000000000000000000002000000d2000000000000000000000000000000000000000002078120000b5c100009ded600000000100000046000000000000007800000000000000000000040000000d2000000000000000000000000000000000000000002000120000b3e1000097c66000000020000000460000000000000040000000000000000000000200000014a000000000000000000000000000000000000000003000120000b3610000929e60000000100000006e00000000000000200000000000000000000004000000228000000000000000000000000000000000000000004000120000b2e100008e4e6000000020000000b800000000000000100000000000000000000006c00000480000000000000000340000000000000000000000005000120000b275000089ce600000003600000180000000000000000800000000000000000000100000009e7000000000000000000000000000000000000000006000120000b1f5000084dae0000000800000034d00000000000000040000000000000000000020000001b2d000000000000000000000000000000000000000007000120000b17500007e0fa0000001000000090f0000000000000002000000000000000000004000000707d000000000000000000000000000000000000000008000120000b0f50000700000000002000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b61de80000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000b157a000abb3200000000000000008000000000000010000000000000000000000002000000bd000000000000000000000000000000000000000000000020000b137a0009fe320000000010000003f000000000000008000000000000000000000020000000d8000000000000000000000000000000000000000001000020000b037a000992320000000100000004800000000000000400000000000000000000002000000159000000000000000000000000000000000000000002000020000afb7a00093bf2000000010000000730000000000000020000000000000000000000400000025b000000000000000000000000000000000000000003000020000af37a0008f092000000020000000c900000000000000100000000000000000000008000000489000000000000000000000000000000000000000004000020000aeb7a0008a8020000000400000018300000000000000080000000000000000000010000000a02000000000000000000000000000000000000000005000020000ae37a000857f20000000800000035600000000000000040000000000000000000020000001bae000000000000000000000000000000000000000006000020000adb7a0007e93a0000001000000093a0000000000000002000000000000000000004000000749d000000000000000000000000000000000000000007000020000ad37a00070000000000200000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000b157880000000000ad3320

def bW0 (j : Nat) : Word := bW0L.getD j 0
def bDs (j : Nat) : Word := bDsL.getD j 0
def bN (j : Nat) : Word := bNL.getD j 0
def bRecA (j : Nat) : Nat := 0xff2970 + bRecOff.getD j 0
def bHdrOff (l : Nat) : Nat := [0, 672, 1600, 2272].getD l 0
def bHdrA (l : Nat) : Nat := 0xff2970 + bHdrOff l
def bStart (l : Nat) : Nat := bStarts.getD l 0

def bReset (l : Nat) : BS := ⟨0x700000#64, bBaseL.getD l 0, 1#64, bCntL.getD l 0, bCL.getD l 0⟩

def bLast (j : Nat) : Bool := j == 9 || j == 23 || j == 33 || j == 46

def bNextL (j : Nat) : Nat := if j = 9 then 1 else if j = 23 then 2 else 3

def bSt : Nat → BS
  | 0 => bReset 0
  | j + 1 => if bLast j then bReset (bNextL j) else bStep (bSt j) (bW0 j) (bDs j) (bN j)

theorem bcnt_ok : ∀ j < 47, ((bStep (bSt j) (bW0 j) (bDs j) (bN j)).cnt = 0#64) = (bLast j = true) := by
  decide +kernel
theorem brec_next : ∀ j < 47, bLast j = false → bRecA (j + 1) = bRecA j + 64 := by decide +kernel
theorem brec_hdr : ∀ j < 46, bLast j = true → bRecA j + 64 = bHdrA (bNextL j) ∧
    bRecA (j + 1) = bHdrA (bNextL j) + 32 ∧ bNextL j < 4 ∧ bStart (bNextL j) = j + 1 := by decide +kernel
theorem brec_end : bRecA 46 + 64 = 0xff35b0 := by decide
theorem bmono : ∀ i < 47, ∀ j < 47, i < j → bRecA i + 64 ≤ bRecA j := by decide +kernel
theorem bhdr_after : ∀ i < 47, ∀ l < 4, i < bStart l → bRecA i + 64 ≤ bHdrA l := by decide +kernel
theorem brec_range : ∀ j < 47, 0xff2970 + 32 ≤ bRecA j ∧ bRecA j + 64 ≤ 0xff35b0 ∧ bRecA j % 8 = 0 := by
  decide +kernel
theorem bhdr_range : ∀ l < 4, 0xff2970 ≤ bHdrA l ∧ bHdrA l + 80 ≤ 0xff35b0 ∧ bHdrA l % 8 = 0 := by decide +kernel

theorem bstart0 : bRecA 0 = bHdrA 0 + 32 ∧ bStart 0 = 0 := by decide


theorem binit_run {im : Image} (hc : CodeAt im 0x5ac4#64 bInitCode) (s : MachineState) (hpc : s.pc = 0x5ac4#64) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x5acc#64 ∧ t.getReg .x5 = W (bHdrA 0) ∧
      RegsPreserved [.x5] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have st := symRun_sound bInitBlock hc s hpc (by simp only [bInitBlock.res, Result.obligs, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem blayer_run {im : Image} (hc : CodeAt im 0x5acc#64 bLayerCode) (s : MachineState) (hpc : s.pc = 0x5acc#64)
    {h : Nat} (hh : h + 80 ≤ 2 ^ 24) (h8 : h % 8 = 0) (h5 : s.getReg .x5 = W h) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x5988#64 ∧ t.getReg .x5 = W (h + 32) ∧
      regsBS t = ⟨0x700000#64, s.getMem (W h), 1#64, s.getMem (W (h + 24)), s.getMem (W (h + 72))⟩ ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x28, .x29] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have v (k : Nat) (hk : k + 8 ≤ 80) (hk8 : k % 8 = 0) : accessValid (W (h + k)) 8 = true := by
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have e24 : W h + 24#64 = W (h + 24) := bv_ofNat_add h 24
  have e32 : W h + 32#64 = W (h + 32) := bv_ofNat_add h 32
  have e72 : W (h + 32) + 40#64 = W (h + 72) := by rw [bv_ofNat_add]
  have e72' : W h + 72#64 = W (h + 72) := bv_ofNat_add h 72
  have st := symRun_sound bLayerBlock hc s hpc (by
    simp only [bLayerBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h5, e24, e32,
      e72, e72']
    first
    | exact ⟨v 72 (by omega) rfl, v 24 (by omega) rfl, v 0 (by omega) rfl⟩
    | exact ⟨v 0 (by omega) rfl, v 24 (by omega) rfl, v 72 (by omega) rfl⟩
    | (simp only [BitVec.add_zero]; exact ⟨v 72 (by omega) rfl, v 24 (by omega) rfl, by simpa using v 0 (by omega) rfl⟩))
  refine ⟨_, st, rfl, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_getReg, bLayerBlock.res, RegFile.get, E.eval, BinOp.eval, h5, e32]
  · simp only [regsBS, Result.toState_getReg, bLayerBlock.res, RegFile.get, E.eval, BinOp.eval, h5, e24, e32, e72, e72']
    all_goals first | rfl | simp

theorem bchk_run {im : Image} (hc : CodeAt im 0x266c#64 bChkCode) (s : MachineState) (hpc : s.pc = 0x266c#64) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if s.getReg .x5 = W 0xff35b0 then 0x267c#64 else 0x2678#64) ∧
      RegsPreserved [.x16] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have st := symRun_sound bChkBlock hc s hpc (by simp only [bChkBlock.res, Result.obligs, Oblig.all])
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, bChkBlock.res, E.eval, CmpOp.eval, BinOp.eval]
  by_cases h : s.getReg .x5 = W 0xff35b0
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [show ¬ s.getReg .x5 = 0xff35b0#64 from h]

/-- Yukon R-h2: the two one-word jumps (0x5abc to the end check, 0x6a2c back to the layer header). -/
theorem btoe_run {im : Image} (hc : CodeAt im 0x5ac0#64 bToECode) (s : MachineState) (hpc : s.pc = 0x5ac0#64) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x266c#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound bToEBlock hc s hpc trivial, rfl, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),
    SymState.memEq_of_nil rfl s _⟩

theorem bback_run {im : Image} (hc : CodeAt im 0x2678#64 bBackCode) (s : MachineState) (hpc : s.pc = 0x2678#64) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x5acc#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound bBackBlock hc s hpc trivial, rfl, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),
    SymState.memEq_of_nil rfl s _⟩

theorem W_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) : W x ≠ W y := fun e => h (W_inj hx hy e)

theorem bgen_loop {im : Image} (h1 : CodeAt im 0x5988#64 bR1) (h2 : CodeAt im 0x5aa8#64 bR2)
    (h3 : CodeAt im 0x266c#64 bEnd) :
    ∀ n i (s : MachineState), i + n = 47 → 0 < n → s.pc = 0x5988#64 →
      s.getReg .x5 = W (bRecA i) → regsBS s = bSt i →
      (∀ j, i ≤ j → j < 47 → s.getMem (W (bRecA j)) = bW0 j ∧ s.getMem (W (bRecA j + 48)) = bDs j ∧
        s.getMem (W (bRecA j + 56)) = bN j) →
      (∀ l < 4, i < bStart l → s.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
        s.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ s.getMem (W (bHdrA l + 72)) = bCL.getD l 0) →
      ∃ t k c, Steps im s k c t ∧ k ≤ 48 * n ∧ c ≤ 153 * n ∧ t.pc = 0x267c#64 ∧
        t.getReg .x11 = s.getReg .x11 ∧
        (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 3, q ≠ W (bRecA j + bCellOff c)) → t.getMem q = s.getMem q) ∧
        (∀ j c, i ≤ j → j < 47 → c < 3 →
          t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j)).getD c 0) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro i s hin _ hpc h5 hg hrows hhdr
    have hi : i < 47 := by omega
    obtain ⟨ra1, ra2, ra8⟩ := brec_range i hi
    have hcB : CodeAt im 0x5aa8#64 bRecBCode := CodeAt.sub h2 0 6 (by decide)
    obtain ⟨u, cu, su, hcu, upc, u5, ug, upres, ucell, uframe⟩ :=
      brec_run h1 hcB s hpc (a := bRecA i) (by omega) ra8 h5
    obtain ⟨r0, r48, r56⟩ := hrows i (le_refl _) hi
    rw [r0, r48, r56, hg] at upc ug
    rw [r0, r48, hg] at ucell
    simp only [bcnt_ok i hi] at upc
    have u11 : u.getReg .x11 = s.getReg .x11 := upres .x11 (by decide)
    have notc : ∀ q : Word, (∀ c < 3, q ≠ W (bRecA i + bCellOff c)) → u.getMem q = s.getMem q := by
      intro q hq
      exact uframe q (hq 0 (by decide)) (hq 1 (by decide)) (hq 2 (by decide))
    have far (x : Nat) (hx1 : bRecA i + 64 ≤ x) (hx2 : x < 2 ^ 64) : u.getMem (W x) = s.getMem (W x) := by
      apply notc; intro c hc
      apply W_ne (by omega) (by unfold bCellOff; interval_cases c <;> simp <;> omega)
      unfold bCellOff; interval_cases c <;> simp <;> omega
    have rows' : ∀ j, i + 1 ≤ j → j < 47 → u.getMem (W (bRecA j)) = bW0 j ∧
        u.getMem (W (bRecA j + 48)) = bDs j ∧ u.getMem (W (bRecA j + 56)) = bN j := by
      intro j h1 h2
      have m := bmono i hi j h2 (by omega)
      have rj := brec_range j h2
      rw [far _ (by omega) (by omega), far _ (by omega) (by omega), far _ (by omega) (by omega)]
      exact hrows j (by omega) h2
    have hdrs' : ∀ l < 4, i + 1 < bStart l + 1 → i < bStart l → u.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
        u.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ u.getMem (W (bHdrA l + 72)) = bCL.getD l 0 := by
      intro l hl _ hil
      have m := bhdr_after i hi l hl hil
      have hr := bhdr_range l hl
      rw [far _ (by omega) (by omega), far _ (by omega) (by omega), far _ (by omega) (by omega)]
      exact hhdr l hl hil
    have finish : ∀ (v : MachineState) (kv cv : Nat), Steps im s kv cv v → kv ≤ 48 → cv ≤ 153 →
        i + 1 < 47 → v.pc = 0x5988#64 → v.getReg .x5 = W (bRecA (i + 1)) → regsBS v = bSt (i + 1) →
        v.getReg .x11 = s.getReg .x11 → (∀ q, v.getMem q = u.getMem q) →
        (∀ l < 4, i + 1 < bStart l → i < bStart l) →
        ∃ t k c, Steps im s k c t ∧ k ≤ 48 * (n + 1) ∧ c ≤ 153 * (n + 1) ∧ t.pc = 0x267c#64 ∧
          t.getReg .x11 = s.getReg .x11 ∧
          (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 3, q ≠ W (bRecA j + bCellOff c)) → t.getMem q = s.getMem q) ∧
          (∀ j c, i ≤ j → j < 47 → c < 3 →
            t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j)).getD c 0) := by
      intro v kv cv sv hkv hcv hlt vpc v5 vg v11 vm hstart
      obtain ⟨t, k, c, st, hk, hc', tpc, t11, tfr, tcl⟩ := ih (i + 1) v (by omega) (by omega) vpc v5 vg
        (fun j h1 h2 => by rw [vm, vm, vm]; exact rows' j h1 h2)
        (fun l hl h => by rw [vm, vm, vm]; exact hdrs' l hl (by omega) (hstart l hl h))
      refine ⟨t, kv + k, cv + c, sv.trans st, by omega, by omega, tpc, t11.trans v11, ?_, ?_⟩
      · intro q hq
        rw [tfr q (fun j h1 h2 c hc => hq j (by omega) h2 c hc), vm]
        exact notc q (hq i (le_refl _) hi)
      · intro j c hj1 hj2 hc
        by_cases hj : j = i
        · subst hj
          have hne : ∀ j', j + 1 ≤ j' → j' < 47 → ∀ c' < 3, W (bRecA j + bCellOff c) ≠ W (bRecA j' + bCellOff c') := by
            intro j' h1 h2 c' hc'
            have m := bmono j hi j' h2 (by omega)
            have rj := brec_range j' h2
            apply W_ne (by unfold bCellOff; interval_cases c <;> simp <;> omega)
              (by unfold bCellOff; interval_cases c' <;> simp <;> omega)
            unfold bCellOff; interval_cases c <;> interval_cases c' <;> simp <;> omega
          rw [tfr _ hne, vm]
          exact ucell c hc
        · exact tcl j c (by omega) hj2 hc
    cases hL : bLast i
    ·
      simp only [hL, Bool.false_eq_true, if_false] at upc
      have hlt : i + 1 < 47 := by
        by_contra h; have : i = 46 := by omega
        subst this; exact absurd hL (by decide)
      have ug' : regsBS u = bSt (i + 1) := by rw [ug]; show _ = if bLast i then _ else _; rw [hL]; rfl
      rw [show bRecA i + 64 = bRecA (i + 1) from (brec_next i hi hL).symm] at u5
      exact finish u 36 cu su (by omega) (by omega) hlt upc u5 ug' u11 (fun _ => rfl)
        (fun l hl h => by omega)
    · simp only [hL, if_true] at upc
      obtain ⟨e, se, epc, ereg, emem⟩ := btoe_run (CodeAt.sub h2 6 1 (by decide)) u upc
      have hcC : CodeAt im 0x266c#64 bChkCode := CodeAt.sub h3 0 3 (by decide)
      obtain ⟨w, sw, wpc, wpres, wm⟩ := bchk_run hcC e epc
      have wpres : RegsPreserved [.x16] u w := fun r h => (wpres r h).trans (ereg r)
      have wm : ∀ q, w.getMem q = u.getMem q := fun q => (wm q).trans (emem q)
      have sw := se.trans sw
      rw [ereg .x5] at wpc
      have w5 : w.getReg .x5 = W (bRecA i + 64) := (wpres .x5 (by decide)).trans u5
      have w11 : w.getReg .x11 = s.getReg .x11 := (wpres .x11 (by decide)).trans u11
      by_cases hend : i = 46
      · subst hend
        rw [u5, if_pos (by rw [brec_end])] at wpc
        refine ⟨w, 36 + (1 + 3), cu + (1 + 3), su.trans sw, by omega, by omega, wpc, w11, ?_, ?_⟩
        · intro q hq
          rw [wm]; exact notc q (hq 46 (le_refl _) (by decide))
        · intro j c hj1 hj2 hc
          rw [show j = 46 by omega, wm]
          exact ucell c hc
      · obtain ⟨eh, enext, lt4, estart⟩ := brec_hdr i (by omega) hL
        have hr := bhdr_range _ lt4
        have hne : W (bRecA i + 64) ≠ W 0xff35b0 := by
          apply W_ne (by omega) (by decide)
          rw [eh]; have := bhdr_after i hi _ lt4 (by omega); omega
        rw [u5, if_neg hne] at wpc
        have hcL : CodeAt im 0x5acc#64 bLayerCode := CodeAt.sub h2 9 7 (by decide)
        obtain ⟨y, sy, ypc, yreg, ymem⟩ := bback_run (CodeAt.sub h3 3 1 (by decide)) w wpc
        rw [eh] at w5
        obtain ⟨x, sx, xpc, x5, xg, xpres, xm⟩ := blayer_run hcL y ypc (by omega) hr.2.2 ((yreg .x5).trans w5)
        have xpres : RegsPreserved [.x5, .x6, .x7, .x12, .x28, .x29] w x := fun r h => (xpres r h).trans (yreg r)
        have xm : ∀ q, x.getMem q = w.getMem q := fun q => (xm q).trans (ymem q)
        have sx := sy.trans sx
        obtain ⟨hb0, hb24, hb72⟩ := hdrs' (bNextL i) lt4 (by omega) (by omega)
        rw [ymem, ymem, ymem, wm, wm, wm] at xg
        rw [hb0, hb24, hb72] at xg
        have xg' : regsBS x = bSt (i + 1) := by
          rw [xg]; show _ = if bLast i then _ else _; rw [hL]; rfl
        rw [← enext] at x5
        exact finish x _ _ ((su.trans sw).trans sx) (by omega) (by omega) (by omega) xpc x5 xg'
          ((xpres .x11 (by decide)).trans w11) (fun q => (xm q).trans (wm q))
          (fun l hl h => by
            by_cases e : l = bNextL i
            · subst e; omega
            · omega)


theorem bout_ok : ∀ j < 47, ∀ c < 3, (bOuts (bSt j) (bW0 j) (bDs j)).getD c 0 =
    W ((booksNat >>> (8 * (bRecOff.getD j 0 + bCellOff c))) % 2 ^ 64) := by decide +kernel
theorem bsp_rec : ∀ j < 47, W ((booksSparseNat >>> (8 * bRecOff.getD j 0)) % 2 ^ 64) = bW0 j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 48))) % 2 ^ 64) = bDs j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 56))) % 2 ^ 64) = bN j := by decide +kernel
theorem bsp_hdr : ∀ l < 4, W ((booksSparseNat >>> (8 * bHdrOff l)) % 2 ^ 64) = bBaseL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 24))) % 2 ^ 64) = bCntL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 72))) % 2 ^ 64) = bCL.getD l 0 := by decide +kernel

def bInCell (i : Nat) : Bool :=
  (List.range 47).any fun j => (List.range 3).any fun c => 8 * (i / 8) == bRecOff.getD j 0 + bCellOff c

theorem bagree : ∀ i < 3136, bInCell i = false → byteOf booksSparseNat i = byteOf booksNat i := by decide +kernel
theorem bnat_lt : booksNat < 2 ^ (8 * 3136) := by decide +kernel
theorem bcell_lt : ∀ j < 47, ∀ c < 3, bRecOff.getD j 0 + bCellOff c + 8 ≤ 3136 := by decide +kernel

theorem bextractByte_W (M o b : Nat) (hb : b < 8) :
    extractByte (W ((M >>> (8 * o)) % 2 ^ 64)) b = BitVec.ofNat 8 (byteOf M (o + b)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [extractByte_getLsbD, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, testBit_byteOf,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show 8 * o + (b * 8 + k) = 8 * (o + b) + k by omega]
  simp [hk, show b * 8 + k < 64 by omega]

theorem bword_of_bytes {s : MachineState} {B n M : Nat} (hb : BytesAt s B n M) (hB : B % 8 = 0) (o : Nat)
    (ho : o % 8 = 0) (hon : o + 8 ≤ n) (hBn : B + n < 2 ^ 64) :
    s.getMem (W (B + o)) = W ((M >>> (8 * o)) % 2 ^ 64) := by
  apply word_ext; intro j hj
  have h1 := getByte_of_word s hB (o + j) (by omega)
  rw [show 8 * ((o + j) / 8) = o by omega, show (o + j) % 8 = j by omega] at h1
  rw [← h1, hb (o + j) (by omega), bextractByte_W M o j hj]

theorem bbyteOf_mod (M k i : Nat) (hi : i < k) : byteOf (M % 2 ^ (8 * k)) i = byteOf M i := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_byteOf, testBit_byteOf, Nat.testBit_mod_two_pow]
  by_cases hb : b < 8
  · simp [hb, show 8 * i + b < 8 * k by omega]
  · simp [hb]

theorem bshift_mod (M K o : Nat) (h : o + 8 ≤ K) :
    (M >>> (8 * o)) % 2 ^ 64 = ((M % 2 ^ (8 * K)) >>> (8 * o)) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases hb : b < 64
  · simp [hb, show 8 * o + b < 8 * K by omega]
  · simp [hb]

theorem blow_byte (X B : Nat) (hB : B < 2 ^ (8 * 3136)) (i : Nat) (hi : i < 3136) :
    byteOf ((X >>> (8 * 3136)) <<< (8 * 3136) + B) i = byteOf B i := by
  rw [← bbyteOf_mod _ 3136 i hi, Nat.shiftLeft_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB]

theorem bhigh_byte (X B : Nat) (hB : B < 2 ^ (8 * 3136)) (i : Nat) (hi : 3136 ≤ i) :
    byteOf ((X >>> (8 * 3136)) <<< (8 * 3136) + B) i = byteOf X i := by
  have e : ((X >>> (8 * 3136)) <<< (8 * 3136) + B) >>> (8 * 3136) = X >>> (8 * 3136) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hB, Nat.zero_add]
  rw [show i = 3136 + (i - 3136) by omega, ← byteOf_shiftRight, e, byteOf_shiftRight]

private theorem bJump {im : Image} {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d))) (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp]
  exact Steps.step hf hs (Steps.refl _)

theorem bgen_run {im : Image} (h1 : CodeAt im 0x5988#64 bR1) (h2 : CodeAt im 0x5aa8#64 bR2)
    (h3 : CodeAt im 0x266c#64 bEnd) (s : MachineState) (hpc : s.pc = 0x5ac4#64)
    {M : Nat} (hb : BytesAt s 0xff2970 54928 M) (hlo : M % 2 ^ (8 * 3136) = booksSparseNat) :
    ∃ t k c, Steps im s k c t ∧ k ≤ 2266 ∧ c ≤ 7201 ∧ t.pc = 0x51ac#64 ∧ t.getReg .x11 = s.getReg .x11 ∧
      BytesAt t 0xff2970 54928 ((M >>> (8 * 3136)) <<< (8 * 3136) + booksNat) ∧
      MemEqOutside [(0xff2970, 0xff35b0)] s t := by
  have memw (o : Nat) (ho : o % 8 = 0) (h8 : o + 8 ≤ 3136) :
      s.getMem (W (0xff2970 + o)) = W ((booksSparseNat >>> (8 * o)) % 2 ^ 64) := by
    rw [bword_of_bytes hb (by decide) o ho (by omega) (by decide), bshift_mod M 3136 o h8, hlo]
  obtain ⟨u0, s0, u0pc, u05, u0pres, u0m⟩ := binit_run (CodeAt.sub h2 7 2 (by decide)) s hpc
  have hr0 := bhdr_range 0 (by decide)
  obtain ⟨u1, s1, u1pc, u15, u1g, u1pres, u1m⟩ :=
    blayer_run (CodeAt.sub h2 9 7 (by decide)) u0 u0pc (h := bHdrA 0) (by omega) hr0.2.2 u05
  obtain ⟨hb0, hb24, hb72⟩ := bsp_hdr 0 (by decide)
  have g0 : regsBS u1 = bSt 0 := by
    rw [u1g, u0m, u0m, u0m]
    show _ = bReset 0
    simp only [bReset]
    rw [show bHdrA 0 + 24 = 0xff2970 + (bHdrOff 0 + 24) by rfl,
      show bHdrA 0 + 72 = 0xff2970 + (bHdrOff 0 + 72) by rfl, show bHdrA 0 = 0xff2970 + bHdrOff 0 from rfl,
      memw _ (by decide) (by decide),
      memw _ (by decide) (by decide), memw _ (by decide) (by decide), hb0, hb24, hb72]
  rw [show bHdrA 0 + 32 = bRecA 0 from rfl] at u15
  have rows : ∀ j, 0 ≤ j → j < 47 → u1.getMem (W (bRecA j)) = bW0 j ∧ u1.getMem (W (bRecA j + 48)) = bDs j ∧
      u1.getMem (W (bRecA j + 56)) = bN j := by
    intro j _ hj
    have r2 : bRecOff.getD j 0 + 64 ≤ 3136 := by have := (brec_range j hj).2.1; unfold bRecA at this; omega
    have r8 : bRecOff.getD j 0 % 8 = 0 := by have := (brec_range j hj).2.2; unfold bRecA at this; omega
    obtain ⟨a, b, c⟩ := bsp_rec j hj
    rw [u1m, u0m, u1m, u0m, u1m, u0m, show bRecA j = 0xff2970 + bRecOff.getD j 0 from rfl,
      show 0xff2970 + bRecOff.getD j 0 + 48 = 0xff2970 + (bRecOff.getD j 0 + 48) by omega,
      show 0xff2970 + bRecOff.getD j 0 + 56 = 0xff2970 + (bRecOff.getD j 0 + 56) by omega,
      memw _ (by omega) (by omega), memw _ (by omega) (by omega), memw _ (by omega) (by omega)]
    exact ⟨a, b, c⟩
  have hdrs : ∀ l < 4, 0 < bStart l → u1.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
      u1.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ u1.getMem (W (bHdrA l + 72)) = bCL.getD l 0 := by
    intro l hl _
    have hr := bhdr_range l hl
    obtain ⟨a, b, c⟩ := bsp_hdr l hl
    have ho : bHdrOff l + 80 ≤ 3136 := by unfold bHdrA at hr; omega
    rw [u1m, u0m, u1m, u0m, u1m, u0m, show bHdrA l = 0xff2970 + bHdrOff l from rfl,
      show 0xff2970 + bHdrOff l + 24 = 0xff2970 + (bHdrOff l + 24) by omega,
      show 0xff2970 + bHdrOff l + 72 = 0xff2970 + (bHdrOff l + 72) by omega,
      memw _ (by unfold bHdrA at hr; omega) (by omega), memw _ (by unfold bHdrA at hr; omega) (by omega),
      memw _ (by unfold bHdrA at hr; omega) (by omega)]
    exact ⟨a, b, c⟩
  obtain ⟨u2, k, c, s2, hk, hc2, u2pc, u211, u2fr, u2cl⟩ :=
    bgen_loop h1 h2 h3 47 0 u1 rfl (by decide) u1pc u15 g0 rows hdrs
  have hf : fetch im u2 = some (.base (.JAL .x0 11056#21)) := by
    rw [CodeAt.fetch_at h3 4 bExit rfl u2 (u2pc.trans (by decide))]; rfl
  have sj := bJump hf (p := 0x51ac#64) (by rw [u2pc]; rfl)
  have notcell : ∀ q : Word, (q.toNat < 0xff2970 + 40 ∨ 0xff35b0 ≤ q.toNat ∨
      (∀ j < 47, ∀ c < 3, q ≠ W (bRecA j + bCellOff c))) → (u2.setPC 0x51ac#64).getMem q = s.getMem q := by
    intro q hq
    rw [MachineState.getMem_setPC, u2fr q, u1m, u0m]
    intro j _ hj c hc
    rcases hq with hq | hq | hq
    · intro e; rw [e] at hq
      have := (brec_range j hj).1
      have := (brec_range j hj).2.1
      rw [bv_ofNat_toNat_of_lt (by unfold bCellOff; interval_cases c <;> simp <;> omega)] at hq
      unfold bCellOff at hq; interval_cases c <;> simp at hq <;> omega
    · intro e; rw [e] at hq
      have := (brec_range j hj).1
      have := (brec_range j hj).2.1
      rw [bv_ofNat_toNat_of_lt (by unfold bCellOff; interval_cases c <;> simp <;> omega)] at hq
      unfold bCellOff at hq; interval_cases c <;> simp at hq <;> omega
    · exact hq j hj c hc
  refine ⟨u2.setPC 0x51ac#64, 2 + 7 + k + 1, 2 + 7 + c + 1, ((s0.trans s1).trans s2).trans sj, by omega,
    by omega, rfl, ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, u211, u1pres .x11 (by decide), u0pres .x11 (by decide)]
  · intro i hi
    rw [getByte_of_word _ (by decide) i (by omega)]
    by_cases hlow : i < 3136
    · rw [blow_byte M booksNat bnat_lt i hlow]
      cases hin : bInCell i
      ·
        have hne : ∀ j < 47, ∀ c < 3, W (0xff2970 + 8 * (i / 8)) ≠ W (bRecA j + bCellOff c) := by
          intro j hj c hc
          have hcl := bcell_lt j hj c hc
          apply W_ne (by omega) (by unfold bRecA; omega)
          intro e
          unfold bInCell at hin
          simp only [List.any_eq_false, List.any_eq_true, List.mem_range, beq_iff_eq, not_exists, not_and] at hin
          exact hin j hj c hc (by unfold bRecA at e; omega)
        rw [notcell _ (.inr (.inr hne)), ← getByte_of_word _ (by decide) i (by omega), hb i hi,
          ← bbyteOf_mod M 3136 i hlow, hlo, bagree i hlow hin]
      · unfold bInCell at hin
        simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hin
        obtain ⟨j, hj, c, hc, e⟩ := hin
        have hcl := bcell_lt j hj c hc
        rw [show 0xff2970 + 8 * (i / 8) = bRecA j + bCellOff c by unfold bRecA; omega, MachineState.getMem_setPC,
          u2cl j c (Nat.zero_le _) hj hc, bout_ok j hj c hc, bextractByte_W _ _ _ (by omega)]
        congr 2; omega
    · rw [bhigh_byte M booksNat bnat_lt i (by omega)]
      rw [notcell _ (.inr (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))),
        ← getByte_of_word _ (by decide) i (by omega), hb i hi]
  · intro q hq
    have h1 := hq _ (List.mem_singleton.mpr rfl)
    exact notcell q (by simp only at h1; omega)

end BGen

end ShrincsGolfCandidate.S2769.Machine.Lz
