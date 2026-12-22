-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, M3: heavy kernel checks split into ranges; proof-only; ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, RN: the signer's guard-word copy of `CODE_hout_node_c1` (0x23e4) goes; its caller uses ownerCode's copy at 0x6144; the freed words hold the books generator's start and most of its layer header (`bH`), the rest stays at the image end (`bT`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): `bL` splits into `bH` (0x23e4) and `bT` (0x6990).
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the generator writes record word 2 (head), header words 1 (clearEnd) and 2 (mTop); pieces `bR1` (0x5988), `bP` (0x3ebc), `bR2` (0x5aa8), `bEnd` (0x266c), `bL` (0x6990); `booksSparseNat` stores Hd0 in header word 1.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): the generator runs from `bR1` (0x5988), `bR2` (0x5aa8) and `bEnd` (0x6a20); the record body is two blocks (`brec_virt`); `BGap`.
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
        t.getReg .x2 = s.getReg .x2 ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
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
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', hxb, hxout⟩
        · rename_i hmore
          split at hrun
          · rename_i hlt
            rw [if_neg (by omega)] at hxpc
            obtain ⟨t, k2, hk2, st4, htpc, ht2, htb, htout⟩ :=
              ih M' r' (w + L) Mf x (by omega) hr'n hrun hxpc (hx10.trans (hv10.trans hu10))
                hx11 hx12 hxb
            exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
              ht2.trans hx2', htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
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
every record, layer by layer (`bSt`), and returns to `0x4ed0`. -/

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

abbrev bInitCode : List (BitVec 32) := bgenCode.take 2

/-! Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd; our generator: Yukon R-b0, R-h2): the generator also writes each
record's word 2 (head: the stored word, or `Hd + (lo - P) << 16` where it is stored as 0, after `P <<= d` and
`Hd -= d << 28` with `d = [lo >= 2P]`), each header's word 1 (`clearEnd = b - 24` at the layer's end; stored as the
layer's head start `Hd0`) and word 2 (`mTop`, row 0's cap).  It runs from five places:
`bR1` (30 words at 0x5648, prepare words 221..250): record words 0..28 and `j 0x40ec`;
`bP` (10 words at 0x40ec, the signer's `orderTail` pad): the P/Hd update and the head value, `j 0x4c58`;
`bR2` (16 words at 0x4c58, prepare words 293..308): the head select/store, record words 29..34 (the loop branch),
the clearEnd store and `j 0x266c`;
`bEnd` (5 words at 0x266c, the twins free words): the end check, `j 0x23ec` and the exit;
`bH` (12 words at 0x23e4, the freed copy of `CODE_hout_node_c1` in the guard words; Yukon RN): the start
(entered from the F-row generator) and the layer header's first nine words, `j 0x28b0`;
`bT` (5 words at 0x28b0, the image end): the rest of the layer header. -/
abbrev bLayerACode : List (BitVec 32) := [0x0002b383#32, 0x0182be03#32, 0x00700337#32, 0x00100613#32,
  0x0082bf83#32, 0x00100f13#32, 0x00028493#32, 0x02028293#32, 0x0282be83#32, 0x4a00006f#32]
abbrev bLayerBCode : List (BitVec 32) := [0x0002b683#32, 0x02069693#32, 0x0206d693#32, 0xfed2b823#32, 0x5890206f#32]
abbrev bRecACode : List (BitVec 32) := (bgenCode.drop 8).take 29 ++ [0xa31fe06f#32]
abbrev bPCode : List (BitVec 32) := [0x001f1693#32, 0x00d636b3#32, 0x0016c693#32, 0x00df1f33#32, 0x01c69693#32,
  0x40df8fb3#32, 0x41e606b3#32, 0x01069693#32, 0x01f686b3#32, 0x3490006f#32]
abbrev bRecBCode : List (BitVec 32) := [0x0102b803#32, 0x00183413#32, 0x028686b3#32, 0x010686b3#32, 0x00d2b823#32] ++
  ((bgenCode.drop 37).take 5 ++ [0x1c0e14e3#32])
abbrev bTailCode : List (BitVec 32) := [0xfe838813#32, 0x0104b423#32, 0x9e1fd06f#32]
abbrev bChkCode : List (BitVec 32) := (bgenCode.drop 43).take 2 ++ [0x01028463#32]
abbrev bBackCode : List (BitVec 32) := [0xd75ff06f#32]
def bExit : BitVec 32 := 0x0550206f#32

/-- The last fourteen instructions of the book record run in the space
released by the signer's shared bucket loop. -/
def bR1 : List (BitVec 32) := [0xff0fd06f#32]
def bR1Mid : List (BitVec 32) := [0x0002b683#32, 0x0206d713#32, 0x02069693#32, 0x0206d693#32, 0x02039813#32, 0x00680833#32, 0x0102b423#32, 0x40e00833#32,
  0x02e87833#32, 0x0302b023#32, 0x0302b783#32, 0x00f037b3#32, 0x03000813#32, 0x00f85833#32, 0x00263793#32, 0xfff78793#32,
  0x5410006f#32]
def bR1End : List (BitVec 32) := (bRecACode.drop 16).take 13 ++ [0x5000006f#32]
def bP : List (BitVec 32) := bPCode
def bR2 : List (BitVec 32) := bRecBCode ++ bTailCode
def bEnd : List (BitVec 32) := bChkCode ++ (bBackCode ++ [bExit])
def bH : List (BitVec 32) := bInitCode ++ bLayerACode
def bT : List (BitVec 32) := bLayerBCode

/-- Yukon RT: the route-table decoder (20 words, at the signer image end after `bT`). -/
def rtCode : List (BitVec 32) := [0x09050693#32, 0x02200e93#32, 0xffe00293#32, 0x00054303#32, 0x00150513#32, 0x01e37393#32, 0x00d383b3#32, 0x0003d383#32, 0x00c39393#32, 0x00535313#32, 0x00530333#32, 0x01a3131b#32, 0x00736333#32, 0x0065b023#32, 0x00858593#32, 0x00128293#32, 0xfdd296e3#32, 0x00858593#32, 0xfcc590e3#32, 0x00010067#32]

/-- Yukon RT: the signer image end: the layer header's last words `bT`, then the route-table decoder. -/
def bLR : List (BitVec 32) := bT ++ rtCode

/-- Yukon R-h2: the signer gap holds `bR1` at gap word 304 (0x5648) and `bR2` at gap word 378 (0x4c58). -/
def BGap (g : List (BitVec 32)) : Prop := (g.drop 304).take 1 = bR1

shrincs_block bInitBlock := symRun {} bInitCode 0x23e4#64 2
shrincs_block bLayerABlock := symRun {} bLayerACode 0x23ec#64 10
shrincs_block bLayerBBlock := symRun {} bLayerBCode 0x28b0#64 5
shrincs_block bRecABlock := symRun {} bRecACode 0x5648#64 30
shrincs_block bRecHop := symRun {} bR1 0x5648#64 1
shrincs_block bRecFirst := symRun {} bR1Mid 0x2e38#64 17
shrincs_block bPBlock := symRun {} bPCode 0x40ec#64 10
shrincs_block bRecBBlock := symRun {} bRecBCode 0x4c58#64 11
shrincs_block bTailBlock := symRun {} bTailCode 0x4c84#64 3
shrincs_block bChkBlock := symRun {} bChkCode 0x266c#64 3
shrincs_block bBackBlock := symRun {} bBackCode 0x2678#64 1

structure BS where
  e : Word
  b : Word
  lo : Word
  cnt : Word
  c : Word
  p : Word
  hd : Word

def regsBS (s : MachineState) : BS :=
  ⟨s.getReg .x6, s.getReg .x7, s.getReg .x12, s.getReg .x28, s.getReg .x29, s.getReg .x30, s.getReg .x31⟩

def bMd (w0 : Word) : Word := BinOp.eval .srl w0 32#64
def bCap (w0 : Word) : Word := BinOp.eval .srl (BinOp.eval .sll w0 32#64) 32#64
def bEs (g : BS) (w0 ds : Word) : Word :=
  BinOp.eval .mul (bCap w0) (BinOp.eval .and (BinOp.eval .srl 48#64 (BinOp.eval .sltu 0#64 ds))
    (BinOp.eval .add (BinOp.eval .sltu g.lo 2#64) 18446744073709551615#64))
def bBs (g : BS) (w0 : Word) : Word :=
  BinOp.eval .mul (bMd w0) (BinOp.eval .sub 32#64 (BinOp.eval .mul (BinOp.eval .sltu g.lo 2#64) g.c))
/-- Yukon R-b1: `d = [lo >= 2P]`, the new `P` and `Hd`, and the head value. -/
def bD (g : BS) : Word := BinOp.eval .xor (BinOp.eval .sltu g.lo (BinOp.eval .sll g.p 1#64)) 1#64
def bPn (g : BS) : Word := BinOp.eval .sll g.p (bD g)
def bHn (g : BS) : Word := BinOp.eval .sub g.hd (BinOp.eval .sll (bD g) 28#64)
def bHv (g : BS) : Word := BinOp.eval .add (BinOp.eval .sll (BinOp.eval .sub g.lo (bPn g)) 16#64) (bHn g)

def bOuts (g : BS) (w0 ds w2 : Word) : List Word :=
  [BinOp.eval .add (BinOp.eval .sll g.b 32#64) g.e,
   BinOp.eval .remu (BinOp.eval .sub 0#64 (bMd w0)) (bMd w0),
   BinOp.eval .add (BinOp.eval .sll (bBs g w0) 32#64) (bEs g w0 ds),
   BinOp.eval .add (BinOp.eval .mul (bHv g) (BinOp.eval .sltu w2 1#64)) w2]

def bStep (g : BS) (w0 ds n : Word) : BS :=
  ⟨BinOp.eval .add g.e (BinOp.eval .mul (bEs g w0 ds) n), BinOp.eval .add g.b (BinOp.eval .mul (bBs g w0) n),
   BinOp.eval .add g.lo n, BinOp.eval .add g.cnt 18446744073709551615#64, g.c, bPn g, bHn g⟩

theorem regsBS_mk {t : MachineState} {g : BS} (h6 : t.getReg .x6 = g.e) (h7 : t.getReg .x7 = g.b)
    (h12 : t.getReg .x12 = g.lo) (h28 : t.getReg .x28 = g.cnt) (h29 : t.getReg .x29 = g.c)
    (h30 : t.getReg .x30 = g.p) (h31 : t.getReg .x31 = g.hd) : regsBS t = g := by
  cases g; simp only [regsBS] at *; rw [h6, h7, h12, h28, h29, h30, h31]

theorem breca_obl (s : MachineState) {a : Nat} (ha2 : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0) (h5 : s.getReg .x5 = W a) :
    bRecABlock.res.obligs s := by
  have v (k : Nat) (hk : k < 64) (hk8 : k % 8 = 0) : accessValid (s.getReg .x5 + BitVec.ofNat 64 k) 8 = true := by
    rw [h5, bv_ofNat_add a k]
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  simp only [bRecABlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  exact ⟨v 56 (by omega) rfl, v 40 (by omega) rfl, v 48 (by omega) rfl, v 32 (by omega) rfl, v 8 (by omega) rfl,
    v 0 (by omega) rfl⟩

/-- Yukon R-b1: the four record cells (words 1, 4, 5 and the head word 2). -/
def bCellOff (c : Nat) : Nat := [8, 32, 40, 16].getD c 0

theorem bne_cell {s : MachineState} {a : Nat} (h5 : s.getReg .x5 = W a) (ha : a + 64 < 2 ^ 64) {q : Word}
    {k : Nat} (hk : k < 64) (hq : q ≠ W (a + k)) : q ≠ s.getReg .x5 + BitVec.ofNat 64 k := by
  rw [h5, bv_ofNat_add a k]; exact hq

theorem brd_rec (s : MachineState) (off : Word) (v : E)
    (h : readMem {} ⟨some (.reg .x5), off⟩ bRecABlock.res.st.mem = some (v, [])) :
    (bRecABlock.res.toState s).getMem (s.getReg .x5 + off) = v.eval s :=
  Result.toState_getMem_of_read bRecABlock.res s h trivial

theorem brd_recB (s : MachineState) (off : Word) (v : E)
    (h : readMem {} ⟨some (.reg .x5), off⟩ bRecBBlock.res.st.mem = some (v, [])) :
    (bRecBBlock.res.toState s).getMem (s.getReg .x5 + off) = v.eval s :=
  Result.toState_getMem_of_read bRecBBlock.res s h trivial

theorem bW_ne_off {a k₁ k₂ : Nat} (ha : a + 64 < 2 ^ 64) (h1 : k₁ < 64) (h2 : k₂ < 64) (hk : k₁ ≠ k₂) :
    W (a + k₁) ≠ W (a + k₂) := fun e => hk (by have := W_inj (by omega) (by omega) e; omega)

set_option maxRecDepth 100000 in
/-- Yukon R-b1: the record body runs as `bRecACode` at 0x5648 (words 1, 4, 5), `bPCode` at 0x40ec (P, Hd and the
head value) and `bRecBCode` at 0x4c58 (the head store, the rest of the record and the loop branch). -/
theorem brec_run {im : Image} (hcA : CodeAt im 0x5648#64 bR1) (hcM : CodeAt im 0x2e38#64 bR1Mid) (hcE : CodeAt im 0x3bb8#64 bR1End) (hcP : CodeAt im 0x40ec#64 bPCode)
    (hcB : CodeAt im 0x4c58#64 bRecBCode) (s : MachineState) (hpc : s.pc = 0x5648#64)
    {a : Nat} (ha2 : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0) (h5 : s.getReg .x5 = W a) :
    ∃ t cy, Steps im s 53 cy t ∧ cy ≤ 170 ∧
      t.pc = (if (bStep (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).cnt = 0#64
        then 0x4c84#64 else 0x5648#64) ∧
      t.getReg .x5 = W (a + 64) ∧
      regsBS t = bStep (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56))) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x12, .x13, .x14, .x15, .x16, .x28, .x30, .x31] s t ∧
      (∀ c < 4, t.getMem (W (a + bCellOff c)) =
        (bOuts (regsBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 16)))).getD c 0) ∧
      (∀ q : Word, q ≠ W (a + 8) → q ≠ W (a + 32) → q ≠ W (a + 40) → q ≠ W (a + 16) → t.getMem q = s.getMem q) := by
  have e0 : s.getReg .x5 = W a := h5
  have e16 : W a + 16#64 = W (a + 16) := bv_ofNat_add a 16
  have e48 : W a + 48#64 = W (a + 48) := bv_ofNat_add a 48
  have e56 : W a + 56#64 = W (a + 56) := bv_ofNat_add a 56
  have obligations := breca_obl s ha2 ha8 h5
  have hop := symRun_sound bRecHop hcA s hpc trivial
  have ready : bRecFirst.res.obligs s := by
    simp only [Result.obligs,bRecFirst.res,Oblig.all] at *
    simp only [bRecABlock.res,Oblig.all] at obligations
    tauto
  have first := (symRunAux_sound {} im s bR1Mid 0x2e38 17 bRecHop.res.st bRecFirst.res
    (by rfl) hcM ((Oblig.all_iff s _).mp ready)).1
  let last : Result := { bRecABlock.res with steps := 14, cycles := 26 }
  have rest := (symRunAux_sound {} im s bR1End 0x3bb8 14 bRecFirst.res.st last
    (by rfl) hcE ((Oblig.all_iff s _).mp obligations)).1
  have stA : Steps im s 32 (bRecABlock.res.cycles+2) (bRecABlock.res.toState s) :=
    (hop.trans first).trans rest
  let u := bRecABlock.res.toState s
  have stP := symRun_sound bPBlock hcP u rfl (by simp only [bPBlock.res, Result.obligs, Oblig.all])
  let w := bPBlock.res.toState u
  have w5 : w.getReg .x5 = W a := by
    simp only [w, u, Result.toState_getReg, bPBlock.res, bRecABlock.res, RegFile.get, E.eval, e0]
  have stB := symRun_sound bRecBBlock hcB w rfl (by
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    simp only [bRecBBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, w5, e16]
    first
      | (apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega)
      | (refine ⟨?_, ?_⟩ <;> (apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega)))
  let t := bRecBBlock.res.toState w
  have mA : ∀ q : Word, q ≠ W (a + 8) → q ≠ W (a + 32) → q ≠ W (a + 40) → u.getMem q = s.getMem q := by
    intro q h8 h32 h40
    apply Result.toState_getMem_frame
    simp only [bRecABlock.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact bne_cell h5 (by omega) (by decide) h40
    · exact bne_cell h5 (by omega) (by decide) h32
    · exact bne_cell h5 (by omega) (by decide) h8
  have mP : ∀ q, w.getMem q = u.getMem q := SymState.memEq_of_nil rfl u _
  have mB : ∀ q : Word, q ≠ W (a + 16) → t.getMem q = w.getMem q := by
    intro q h16
    apply Result.toState_getMem_frame
    simp only [bRecBBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    simpa only [Addr.eval, E.eval, w5, e16] using h16
  have w16 : w.getMem (W (a + 16)) = s.getMem (W (a + 16)) := by
    rw [mP, mA _ (bW_ne_off (by omega) (by decide) (by decide) (by decide))
      (bW_ne_off (by omega) (by decide) (by decide) (by decide))
      (bW_ne_off (by omega) (by decide) (by decide) (by decide))]
  have rA : RegsPreserved [.x5, .x6, .x7, .x8, .x12, .x13, .x14, .x15, .x16, .x28, .x30, .x31] s u :=
    SymState.regsPreserved rfl s _
  have rP : RegsPreserved [.x5, .x6, .x7, .x8, .x12, .x13, .x14, .x15, .x16, .x28, .x30, .x31] u w :=
    SymState.regsPreserved rfl u _
  have rB : RegsPreserved [.x5, .x6, .x7, .x8, .x12, .x13, .x14, .x15, .x16, .x28, .x30, .x31] w t :=
    SymState.regsPreserved rfl w _
  refine ⟨t, _, (stA.trans stP).trans stB, by decide, ?_, ?_, ?_, fun r h => (rB r h).trans ((rP r h).trans (rA r h)),
    ?_, ?_⟩
  · simp only [t, w, u, Result.toState_pc, Result.toState_getReg, bRecBBlock.res, bPBlock.res, bRecABlock.res,
      RegFile.get, E.eval, CmpOp.eval, BinOp.eval, bStep, regsBS]
    by_cases h : s.getReg Reg.x28 + 18446744073709551615#64 = 0#64 <;> simp [h]
  · simp only [t, Result.toState_getReg, bRecBBlock.res, RegFile.get, E.eval, BinOp.eval, w5]
    exact bv_ofNat_add a 64
  · apply regsBS_mk <;>
      simp only [t, w, u, Result.toState_getReg, bRecBBlock.res, bPBlock.res, bRecABlock.res, RegFile.get, E.eval,
        BinOp.eval, e0, e48, e56, bStep, bEs, bBs, bCap, bMd, bPn, bHn, bD, regsBS]
    all_goals rfl
  · intro c hc
    match c, hc with
    | 0, _ =>
      rw [show bCellOff 0 = 8 from rfl, mB _ (bW_ne_off (by omega) (by decide) (by decide) (by decide)), mP]
      rw [show W (a + 8) = s.getReg .x5 + BitVec.ofNat 64 8 by rw [h5]; exact (bv_ofNat_add a 8).symm]
      refine (brd_rec s _ _ rfl).trans ?_
      simp only [E.eval, BinOp.eval, e0, e48, e56, bOuts, bEs, bBs, bCap, bMd, regsBS, List.getD_cons_zero]
    | 1, _ =>
      rw [show bCellOff 1 = 32 from rfl, mB _ (bW_ne_off (by omega) (by decide) (by decide) (by decide)), mP]
      rw [show W (a + 32) = s.getReg .x5 + BitVec.ofNat 64 32 by rw [h5]; exact (bv_ofNat_add a 32).symm]
      refine (brd_rec s _ _ rfl).trans ?_
      simp only [E.eval, BinOp.eval, e0, e48, e56, bOuts, bEs, bBs, bCap, bMd, regsBS, List.getD_cons_zero,
        List.getD_cons_succ]
    | 2, _ =>
      rw [show bCellOff 2 = 40 from rfl, mB _ (bW_ne_off (by omega) (by decide) (by decide) (by decide)), mP]
      rw [show W (a + 40) = s.getReg .x5 + BitVec.ofNat 64 40 by rw [h5]; exact (bv_ofNat_add a 40).symm]
      refine (brd_rec s _ _ rfl).trans ?_
      simp only [E.eval, BinOp.eval, e0, e48, e56, bOuts, bEs, bBs, bCap, bMd, regsBS, List.getD_cons_zero,
        List.getD_cons_succ]
      all_goals rfl
    | 3, _ =>
      rw [show bCellOff 3 = 16 from rfl, show W (a + 16) = w.getReg .x5 + 16#64 by rw [w5, e16]]
      refine (brd_recB w _ _ rfl).trans ?_
      simp only [E.eval, BinOp.eval, Addr.eval, w5, e16, w16]
      simp only [w, u, Result.toState_getReg, bPBlock.res, bRecABlock.res, RegFile.get, E.eval, BinOp.eval,
        bOuts, bHv, bPn, bHn, bD, regsBS, List.getD_cons_zero, List.getD_cons_succ]
      all_goals rfl
  · intro q h8 h32 h40 h16
    rw [mB q h16, mP, mA q h8 h32 h40]

def bRecOff : List Nat := [32,96,160,224,288,352,416,480,544,608,704,768,832,896,960,1024,1088,1152,1216,1280,1344,1408,1472,1536,1632,1696,1760,1824,1888,1952,2016,2080,2144,2208,2304,2368,2432,2496,2560,2624,2688,2752,2816,2880,2944,3008,3072]
def bW0L : List Word := [0x480014c954#64,0x200000026df#64,0x1000000093a#64,0x8000000356#64,0x4000000183#64,0x20000000c9#64,0x1000000073#64,0x1000000048#64,0x10000003f#64,0x8#64,0x5a000f7534#64,0x2000000257f#64,0x1000000090f#64,0x800000034d#64,0x3600000180#64,0x20000000b8#64,0x100000006e#64,0x2000000046#64,0x100000046#64,0x100000051#64,0x100000009#64,0x100000009#64,0x3#64,0x3#64,0x500013e2da#64,0x20000002814#64,0x1000000095d#64,0x800000035b#64,0x3c00000184#64,0x20000000c3#64,0x1000000072#64,0x1000000048#64,0x10000003f#64,0x8#64,0x8000000000001#64,0x10000001c5c#64,0x80000005dd#64,0x2400000222#64,0x20000000da#64,0x10000000a0#64,0x2000000079#64,0x100000079#64,0x10000008c#64,0x10000000d#64,0x10000000d#64,0x5#64,0x5#64]
def bDsL : List Word := [0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x48#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x48#64,0x48#64]
def bNL : List Word := [0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x40#64,0x80#64,0x100#64,0x200#64,0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x40#64,0x78#64,0x8#64,0xf0#64,0x10#64,0x1e0#64,0x20#64,0x3c0#64,0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x40#64,0x80#64,0x100#64,0x200#64,0x1#64,0x2#64,0x4#64,0x8#64,0x10#64,0x20#64,0x27#64,0x19#64,0x4e#64,0x32#64,0x9c#64,0x64#64,0x138#64]
def bBaseL : List Word := [0xad3320#64,0xb0ef60#64,0xad9bc0#64,0x98ec00#64]
def bCntL : List Word := [0xa#64,0xe#64,0xa#64,0xd#64]
def bCL : List Word := [0x10#64,0x10#64,0x10#64,0x18#64]
def bStarts : List Nat := [0,10,24,34]
def bW2L : List Word := [0x204#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x100#64, 0x204#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x3c01100#64, 0x1100#64, 0x204#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x2100#64, 0x204#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x1383100#64, 0x3100#64]
def bHd0L : List Word := [0x80000200#64, 0x90001200#64, 0x80002200#64, 0x80003200#64]
def booksSparseNat : Nat := 0x13800000000000000480000000000000000000000000000000000000000000d4000000000000000310000000000000000000000000000000005000000000000006400000000000000480000000000000000000000000000000000000000000d97c0000000000138310000000000000000000000000000000005000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d0000000000000032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008c0000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000007900000000000000270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000a0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000da00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000222000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000005dd00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001c5c00000000000000010000000000000000000000000000001800000000000000000000000000000000000000000000020400000000000000000008000000000001000000000000000d00000000000000000000000080003200000000000098ec00000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000002100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004800000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000072000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000c300000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000001840000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000035b0000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000095d000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000028140000000000000001000000000000000000000000000000100000000000000000000000000000000000000000000002040000000000000000000000500013e2da000000000000000a000000000000000000000000800022000000000000ad9bc000000000000003c000000000000000480000000000000000000000000000000000000000000d4000000000000000110000000000000000000000000000000003000000000000002000000000000000480000000000000000000000000000000000000000000e4e000000000003c011000000000000000000000000000000000300000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000090000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000900000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000005100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000046000000000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000460000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000006e000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000b8000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036000001800000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000034d0000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000090f0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000257f00000000000000010000000000000000000000000000001000000000000000000000000000000000000000000000020400000000000000000000005a000f7534000000000000000e000000000000000000000000900012000000000000b0ef60000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000000100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004800000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000073000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000c900000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000183000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000003560000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000093a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000026df0000000000000001000000000000000000000000000000100000000000000000000000000000000000000000000002040000000000000000000000480014c954000000000000000a000000000000000000000000800002000000000000ad3320

def booksNat : Nat := 0x13800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b1b8c000ac1bc00000000000000008000000000000010000000000000000000000002000000bd000000000000000000000000000000000000000000000220000b198c000a04bc0000000010000003f000000000000008000000000000000000000020000000d8000000000000000000000000000000000000000001000220000b098c000998bc0000000100000004800000000000000400000000000000000000002000000156000000000000000000000000000000000000000002000220000b018c0009433c0000000100000007200000000000000200000000000000000000004000000249000000000000000000000000000000000000000003000220000af98c0008fa1c000000020000000c30000000000000010000000000000000000000780000048c000000000000000100000000000000000000000004000220000af20c0008b15c00000003c0000018400000000000000080000000000000000000010000000a11000000000000000000000000000000000000000005000220000aea0c000860d40000000800000035b00000000000000040000000000000000000020000001c17000000000000000000000000000000000000000006000220000ae20c0007f0780000001000000095d0000000000000002000000000000000000004000000783c000000000000000000000000000000000000000007000220000ada0c000700000000002000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b1b8a80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b61e0000afe1600000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b61e0000afd860000000000000000300000000000001e0000000000000000000000020000001b000000000000000000000000000000000000000000000120000b5e20000acae6000000001000000090000000000000010000000000000000000000020000001b0000000000000000000000000000000000000000010f0120000b5e00000ac9360000000010000000900000000000000f000000000000000000000002000000f3000000000000000000000000000000000000000001000120000b5c200009e56600000000100000051000000000000000800000000000000000000002000000d2000000000000000000000000000000000000000002078120000b5c100009ded600000000100000046000000000000007800000000000000000000040000000d2000000000000000000000000000000000000000002000120000b3e1000097c66000000020000000460000000000000040000000000000000000000200000014a000000000000000000000000000000000000000003000120000b3610000929e60000000100000006e00000000000000200000000000000000000004000000228000000000000000000000000000000000000000004000120000b2e100008e4e6000000020000000b800000000000000100000000000000000000006c00000480000000000000000340000000000000000000000005000120000b275000089ce600000003600000180000000000000000800000000000000000000100000009e7000000000000000000000000000000000000000006000120000b1f5000084dae0000000800000034d00000000000000040000000000000000000020000001b2d000000000000000000000000000000000000000007000120000b17500007e0fa0000001000000090f0000000000000002000000000000000000004000000707d000000000000000000000000000000000000000008000120000b0f50000700000000002000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b61de80000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000b157a000abb3200000000000000008000000000000010000000000000000000000002000000bd000000000000000000000000000000000000000000000020000b137a0009fe320000000010000003f000000000000008000000000000000000000020000000d8000000000000000000000000000000000000000001000020000b037a000992320000000100000004800000000000000400000000000000000000002000000159000000000000000000000000000000000000000002000020000afb7a00093bf2000000010000000730000000000000020000000000000000000000400000025b000000000000000000000000000000000000000003000020000af37a0008f092000000020000000c900000000000000100000000000000000000008000000489000000000000000000000000000000000000000004000020000aeb7a0008a8020000000400000018300000000000000080000000000000000000010000000a02000000000000000000000000000000000000000005000020000ae37a000857f20000000800000035600000000000000040000000000000000000020000001bae000000000000000000000000000000000000000006000020000adb7a0007e93a0000001000000093a0000000000000002000000000000000000004000000749d000000000000000000000000000000000000000007000020000ad37a00070000000000200000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000b157880000000000ad3320

def bW0 (j : Nat) : Word := bW0L.getD j 0
def bDs (j : Nat) : Word := bDsL.getD j 0
def bN (j : Nat) : Word := bNL.getD j 0
/-- Yukon R-b1: the stored word 2 (head) of each record (row 0 and tip rows; 0 elsewhere). -/
def bW2 (j : Nat) : Word := bW2L.getD j 0
def bRecA (j : Nat) : Nat := 0xff2970 + bRecOff.getD j 0
def bHdrOff (l : Nat) : Nat := [0, 672, 1600, 2272].getD l 0
def bHdrA (l : Nat) : Nat := 0xff2970 + bHdrOff l
def bStart (l : Nat) : Nat := bStarts.getD l 0

def bReset (l : Nat) : BS := ⟨0x700000#64, bBaseL.getD l 0, 1#64, bCntL.getD l 0, bCL.getD l 0, 1#64, bHd0L.getD l 0⟩

def bLast (j : Nat) : Bool := j == 9 || j == 23 || j == 33 || j == 46

def bNextL (j : Nat) : Nat := if j = 9 then 1 else if j = 23 then 2 else 3

/-- Yukon R-b1: the layer of record `j`. -/
def bLay (j : Nat) : Nat := if j < 10 then 0 else if j < 24 then 1 else if j < 34 then 2 else 3

def bSt : Nat → BS
  | 0 => bReset 0
  | j + 1 => if bLast j then bReset (bNextL j) else bStep (bSt j) (bW0 j) (bDs j) (bN j)

/-- Yukon R-b1: header word 1 (`clearEnd`) written after the last record `j` of a layer. -/
def bClr (j : Nat) : Word := BinOp.eval .add (bStep (bSt j) (bW0 j) (bDs j) (bN j)).b 18446744073709551592#64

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
/-- Yukon R-b1: layers of records. -/
theorem blay_next : ∀ j < 46, bLast j = false → bLay (j + 1) = bLay j := by decide +kernel
theorem blay_hdr : ∀ j < 46, bLast j = true → bLay (j + 1) = bNextL j := by decide +kernel
theorem blay_lt : ∀ j < 47, bLay j < 4 ∧ bStart (bLay j) ≤ j ∧ bHdrA (bLay j) + 32 ≤ bRecA j := by decide +kernel
theorem blay_start : ∀ j < 47, ∀ l < 4, bLay j < l → j < bStart l := by decide +kernel
theorem blay_lt_next : ∀ j < 46, bLast j = true → bLay j < bNextL j := by decide +kernel
theorem blay_succ : ∀ j < 46, bLast j = true → bNextL j = bLay j + 1 := by decide +kernel
theorem bhdr_before : ∀ j < 47, ∀ l < 4, l ≤ bLay j → bHdrA l + 32 ≤ bRecA j := by decide +kernel
theorem bhdr_mono : ∀ l < 4, ∀ m < 4, l < m → bHdrA l + 80 ≤ bHdrA m := by decide +kernel

theorem binit_run {im : Image} (hc : CodeAt im 0x23e4#64 bInitCode) (s : MachineState) (hpc : s.pc = 0x23e4#64) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x23ec#64 ∧ t.getReg .x5 = W (bHdrA 0) ∧
      RegsPreserved [.x5] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have st := symRun_sound bInitBlock hc s hpc (by simp only [bInitBlock.res, Result.obligs, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- Yukon R-b1: the layer header also loads `Hd0` (header word 1) and `P = 1`, keeps the header in x9 and writes
`mTop` (row 0's cap) to header word 2. -/
theorem blayer_run {im : Image} (hcA : CodeAt im 0x23ec#64 bLayerACode) (hcB : CodeAt im 0x28b0#64 bLayerBCode)
    (s : MachineState) (hpc : s.pc = 0x23ec#64)
    {h : Nat} (hh : h + 80 ≤ 2 ^ 24) (h8 : h % 8 = 0) (h5 : s.getReg .x5 = W h) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = 0x5648#64 ∧ t.getReg .x5 = W (h + 32) ∧ t.getReg .x9 = W h ∧
      regsBS t = ⟨0x700000#64, s.getMem (W h), 1#64, s.getMem (W (h + 24)), s.getMem (W (h + 72)), 1#64,
        s.getMem (W (h + 8))⟩ ∧
      RegsPreserved [.x5, .x6, .x7, .x9, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
      ∀ q, t.getMem q = if q = W (h + 16) then bCap (s.getMem (W (h + 32))) else s.getMem q := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have v (k : Nat) (hk : k + 8 ≤ 80) (hk8 : k % 8 = 0) : accessValid (W (h + k)) 8 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have v0 : accessValid (W h) 8 = true := by simpa using v 0 (by omega) rfl
  have v8 := v 8 (by omega) rfl
  have v16 := v 16 (by omega) rfl
  have v24 := v 24 (by omega) rfl
  have v32 := v 32 (by omega) rfl
  have v72 := v 72 (by omega) rfl
  have e8 : W h + 8#64 = W (h + 8) := bv_ofNat_add h 8
  have e24 : W h + 24#64 = W (h + 24) := bv_ofNat_add h 24
  have e32 : W h + 32#64 = W (h + 32) := bv_ofNat_add h 32
  have e72' : W h + 72#64 = W (h + 72) := bv_ofNat_add h 72
  have e72 : W (h + 32) + 40#64 = W (h + 72) := by rw [bv_ofNat_add]
  have e16 : W (h + 32) + 18446744073709551600#64 = W (h + 16) := by
    show BitVec.ofNat 64 (h + 32) + 18446744073709551600#64 = BitVec.ofNat 64 (h + 16)
    rw [show h + 32 = (h + 16) + 16 by omega, ← bv_ofNat_add (h + 16) 16, BitVec.add_assoc,
      show (16#64 : BitVec 64) + 18446744073709551600#64 = 0#64 by decide, BitVec.add_zero]
  have e00 : W (h + 32) + 0#64 = W (h + 32) := BitVec.add_zero _
  have stA := symRun_sound bLayerABlock hcA s hpc (by
    simp only [bLayerABlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h5, e8,
      e24, e32, e72', e72, e00, BitVec.add_zero, v0, v8, v24, v32, v72, and_self])
  let u := bLayerABlock.res.toState s
  have u5 : u.getReg .x5 = W (h + 32) := by
    simp only [u, Result.toState_getReg, bLayerABlock.res, RegFile.get, E.eval, BinOp.eval, h5, e32]
  have um : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have stB := symRun_sound bLayerBBlock hcB u rfl (by
    simp only [bLayerBBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u5, e16,
      e00, BitVec.add_zero, v16, v32, and_self])
  have rA : RegsPreserved [.x5, .x6, .x7, .x9, .x12, .x13, .x28, .x29, .x30, .x31] s u :=
    SymState.regsPreserved rfl s _
  have rB : RegsPreserved [.x5, .x6, .x7, .x9, .x12, .x13, .x28, .x29, .x30, .x31] u
      (bLayerBBlock.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, stA.trans stB, rfl, ?_, ?_, ?_, fun r hr => (rB r hr).trans (rA r hr), ?_⟩
  · simp only [Result.toState_getReg, bLayerBBlock.res, RegFile.get, E.eval, u5]
  · simp only [Result.toState_getReg, bLayerBBlock.res, RegFile.get, E.eval, u, bLayerABlock.res, BinOp.eval,
      h5, BitVec.add_zero]
  · simp only [regsBS, Result.toState_getReg, bLayerBBlock.res, bLayerABlock.res, RegFile.get, E.eval, u,
      BinOp.eval, h5, e8, e24, e32, e72, e72', BitVec.add_zero]
    all_goals first | rfl | simp
  · intro q
    rw [Result.toState_getMem]
    simp only [bLayerBBlock.res, memEval, Addr.eval, E.eval, BinOp.eval, u5, e16, e00, BitVec.add_zero, bCap, um]
    all_goals first | rfl | (split_ifs <;> rfl) | skip

/-- Yukon R-b1: after a layer's last record, `clearEnd = b - 24` into header word 1 (header in x9), then `j E`. -/
theorem btail_run {im : Image} (hc : CodeAt im 0x4c84#64 bTailCode) (s : MachineState) (hpc : s.pc = 0x4c84#64)
    {h : Nat} (hh : h + 80 ≤ 2 ^ 24) (h8 : h % 8 = 0) (h9 : s.getReg .x9 = W h) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x266c#64 ∧ RegsPreserved [.x16] s t ∧
      ∀ q, t.getMem q = if q = W (h + 8) then BinOp.eval .add (s.getReg .x7) 18446744073709551592#64
        else s.getMem q := by
  have e8 : W h + 8#64 = W (h + 8) := bv_ofNat_add h 8
  have st := symRun_sound bTailBlock hc s hpc (by
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    simp only [bTailBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, e8]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega)
  refine ⟨_, st, rfl, SymState.regsPreserved rfl s _, ?_⟩
  intro q
  rw [Result.toState_getMem]
  simp only [bTailBlock.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, e8]

theorem bchk_run {im : Image} (hc : CodeAt im 0x266c#64 bChkCode) (s : MachineState) (hpc : s.pc = 0x266c#64) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if s.getReg .x5 = W 0xff35b0 then 0x267c#64 else 0x2678#64) ∧
      RegsPreserved [.x16] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have st := symRun_sound bChkBlock hc s hpc (by simp only [bChkBlock.res, Result.obligs, Oblig.all])
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, bChkBlock.res, E.eval, CmpOp.eval, BinOp.eval]
  by_cases h : s.getReg .x5 = W 0xff35b0
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [show ¬ s.getReg .x5 = 0xff35b0#64 from h]

theorem bback_run {im : Image} (hc : CodeAt im 0x2678#64 bBackCode) (s : MachineState) (hpc : s.pc = 0x2678#64) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x23ec#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound bBackBlock hc s hpc trivial, rfl, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),
    SymState.memEq_of_nil rfl s _⟩

theorem W_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) : W x ≠ W y := fun e => h (W_inj hx hy e)

theorem brec_hdr_ne' {j l off k : Nat} (hj : j < 47) (hl : l < 4) (hoff : off < 64) (hk : k < 32) :
    W (bRecA j + off) ≠ W (bHdrA l + k) := by
  have rj := brec_range j hj
  have rl := bhdr_range l hl
  apply W_ne (by omega) (by omega)
  by_cases h : l ≤ bLay j
  · have := bhdr_before j hj l hl h; omega
  · have := bhdr_after j hj l hl (blay_start j hj l hl (by omega)); omega

theorem bcell_hdr_ne {j l c k : Nat} (hj : j < 47) (hl : l < 4) (hc : c < 4) (hk : k = 8 ∨ k = 16) :
    W (bRecA j + bCellOff c) ≠ W (bHdrA l + k) :=
  brec_hdr_ne' hj hl (by unfold bCellOff; interval_cases c <;> simp) (by omega)

theorem bhdr_ne' {l m o₁ o₂ : Nat} (hl : l < 4) (hm : m < 4) (hlm : l ≠ m) (h1 : o₁ < 80) (h2 : o₂ < 80) :
    W (bHdrA l + o₁) ≠ W (bHdrA m + o₂) := by
  have rl := bhdr_range l hl
  have rm := bhdr_range m hm
  apply W_ne (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne hlm with h | h
  · have := bhdr_mono l hl m hm h; omega
  · have := bhdr_mono m hm l hl h; omega

theorem bhdr_ne {l m : Nat} (hl : l < 4) (hm : m < 4) {k₁ k₂ : Nat} (h1 : k₁ = 8 ∨ k₁ = 16) (h2 : k₂ = 8 ∨ k₂ = 16)
    (hne : l ≠ m ∨ k₁ ≠ k₂) : W (bHdrA l + k₁) ≠ W (bHdrA m + k₂) := by
  have rl := bhdr_range l hl
  have rm := bhdr_range m hm
  apply W_ne (by omega) (by omega)
  rcases Nat.lt_trichotomy l m with h | h | h
  · have := bhdr_mono l hl m hm h; omega
  · subst h; rcases hne with h | h
    · exact absurd rfl h
    · omega
  · have := bhdr_mono m hm l hl h; omega

theorem bcell_ne {j j' c c' : Nat} (hj : j < 47) (hj' : j' < 47) (hc : c < 4) (hc' : c' < 4) (h : j < j') :
    W (bRecA j + bCellOff c) ≠ W (bRecA j' + bCellOff c') := by
  have m := bmono j hj j' hj' h
  have rj := brec_range j' hj'
  apply W_ne (by unfold bCellOff; interval_cases c <;> simp <;> omega)
    (by unfold bCellOff; interval_cases c' <;> simp <;> omega)
  unfold bCellOff; interval_cases c <;> interval_cases c' <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem bgen_loop {im : Image} (h1 : CodeAt im 0x5648#64 bR1) (hM : CodeAt im 0x2e38#64 bR1Mid) (hE : CodeAt im 0x3bb8#64 bR1End) (hP : CodeAt im 0x40ec#64 bP)
    (h2 : CodeAt im 0x4c58#64 bR2) (h3 : CodeAt im 0x266c#64 bEnd) (hH : CodeAt im 0x23e4#64 bH)
    (hT : CodeAt im 0x28b0#64 bT) :
    ∀ n i (s : MachineState), i + n = 47 → 0 < n → s.pc = 0x5648#64 →
      s.getReg .x5 = W (bRecA i) → regsBS s = bSt i → s.getReg .x9 = W (bHdrA (bLay i)) →
      (∀ j, i ≤ j → j < 47 → s.getMem (W (bRecA j)) = bW0 j ∧ s.getMem (W (bRecA j + 48)) = bDs j ∧
        s.getMem (W (bRecA j + 56)) = bN j ∧ s.getMem (W (bRecA j + 16)) = bW2 j) →
      (∀ l < 4, i < bStart l → s.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
        s.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ s.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
        s.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0) →
      ∃ t k c, Steps im s k c t ∧ k ≤ 75 * n ∧ c ≤ 199 * n ∧ t.pc = 0x267c#64 ∧
        t.getReg .x11 = s.getReg .x11 ∧
        (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) →
          (∀ l < 4, bLay i ≤ l → q ≠ W (bHdrA l + 8)) → (∀ l < 4, bLay i < l → q ≠ W (bHdrA l + 16)) →
          t.getMem q = s.getMem q) ∧
        (∀ j c, i ≤ j → j < 47 → c < 4 →
          t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0) ∧
        (∀ j, i ≤ j → j < 47 → bLast j = true → t.getMem (W (bHdrA (bLay j) + 8)) = bClr j) ∧
        (∀ l < 4, bLay i < l → t.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro i s hin _ hpc h5 hg h9 hrows hhdr
    have hi : i < 47 := by omega
    obtain ⟨ra1, ra2, ra8⟩ := brec_range i hi
    obtain ⟨li4, lstart, lhdr⟩ := blay_lt i hi
    have hcB : CodeAt im 0x4c58#64 bRecBCode := CodeAt.sub h2 0 11 (by decide)
    obtain ⟨u, cu, su, hcu, upc, u5, ug, upres, ucell, uframe⟩ :=
      brec_run h1 hM hE hP hcB s hpc (a := bRecA i) (by omega) ra8 h5
    obtain ⟨r0, r48, r56, r16⟩ := hrows i (le_refl _) hi
    rw [r0, r48, r56, hg] at upc ug
    rw [r0, r48, r16, hg] at ucell
    simp only [bcnt_ok i hi] at upc
    have u11 : u.getReg .x11 = s.getReg .x11 := upres .x11 (by decide)
    have u9 : u.getReg .x9 = s.getReg .x9 := upres .x9 (by decide)
    have notc : ∀ q : Word, (∀ c < 4, q ≠ W (bRecA i + bCellOff c)) → u.getMem q = s.getMem q := by
      intro q hq
      exact uframe q (hq 0 (by decide)) (hq 1 (by decide)) (hq 2 (by decide)) (hq 3 (by decide))
    have far (x : Nat) (hx : x + 8 ≤ bRecA i ∨ bRecA i + 64 ≤ x) (hx2 : x + 8 < 2 ^ 64) :
        u.getMem (W x) = s.getMem (W x) := by
      apply notc; intro c hc
      apply W_ne (by omega) (by unfold bCellOff; interval_cases c <;> simp <;> omega)
      unfold bCellOff; interval_cases c <;> simp <;> omega
    have finish : ∀ (v : MachineState) (kv cv : Nat), Steps im s kv cv v → kv ≤ 75 → cv ≤ 199 →
        i + 1 < 47 → v.pc = 0x5648#64 → v.getReg .x5 = W (bRecA (i + 1)) → regsBS v = bSt (i + 1) →
        v.getReg .x9 = W (bHdrA (bLay (i + 1))) → v.getReg .x11 = s.getReg .x11 →
        bLay i ≤ bLay (i + 1) → (bLast i = false → bLay (i + 1) = bLay i) →
        (∀ q : Word, q ≠ W (bHdrA (bLay i) + 8) → (∀ l < 4, bLay i < l → q ≠ W (bHdrA l + 16)) →
          v.getMem q = u.getMem q) →
        (bLast i = true → v.getMem (W (bHdrA (bLay i) + 8)) = bClr i) →
        (∀ l < 4, bLay i < l → l ≤ bLay (i + 1) → v.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) →
        (∀ j, i + 1 ≤ j → j < 47 → v.getMem (W (bRecA j)) = bW0 j ∧ v.getMem (W (bRecA j + 48)) = bDs j ∧
          v.getMem (W (bRecA j + 56)) = bN j ∧ v.getMem (W (bRecA j + 16)) = bW2 j) →
        (∀ l < 4, i + 1 < bStart l → v.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
          v.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ v.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
          v.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0) →
        ∃ t k c, Steps im s k c t ∧ k ≤ 75 * (n + 1) ∧ c ≤ 199 * (n + 1) ∧ t.pc = 0x267c#64 ∧
          t.getReg .x11 = s.getReg .x11 ∧
          (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) →
            (∀ l < 4, bLay i ≤ l → q ≠ W (bHdrA l + 8)) → (∀ l < 4, bLay i < l → q ≠ W (bHdrA l + 16)) →
            t.getMem q = s.getMem q) ∧
          (∀ j c, i ≤ j → j < 47 → c < 4 →
            t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0) ∧
          (∀ j, i ≤ j → j < 47 → bLast j = true → t.getMem (W (bHdrA (bLay j) + 8)) = bClr j) ∧
          (∀ l < 4, bLay i < l → t.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) := by
      intro v kv cv sv hkv hcv hlt vpc v5 vg v9 v11 hle hsame vmem v8 v16 vrows vhdrs
      obtain ⟨t, k, c, st, hk, hc', tpc, t11, tfr, tcl, th8, th16⟩ :=
        ih (i + 1) v (by omega) (by omega) vpc v5 vg v9 vrows vhdrs
      have keep (q : Word) (hq1 : ∀ j, i + 1 ≤ j → j < 47 → ∀ c < 4, q ≠ W (bRecA j + bCellOff c))
          (hq2 : ∀ l < 4, bLay (i + 1) ≤ l → q ≠ W (bHdrA l + 8))
          (hq3 : ∀ l < 4, bLay (i + 1) < l → q ≠ W (bHdrA l + 16)) : t.getMem q = v.getMem q :=
        tfr q hq1 hq2 hq3
      refine ⟨t, kv + k, cv + c, sv.trans st, by omega, by omega, tpc, t11.trans v11, ?_, ?_, ?_, ?_⟩
      · intro q hq1 hq2 hq3
        rw [keep q (fun j h1 h2 c hc => hq1 j (by omega) h2 c hc) (fun l hl h => hq2 l hl (by omega))
          (fun l hl h => hq3 l hl (by omega)),
          vmem q (hq2 _ li4 (le_refl _)) hq3]
        exact notc q (hq1 i (le_refl _) hi)
      · intro j c hj1 hj2 hc
        by_cases hj : j = i
        · subst hj
          rw [keep _ (fun j' h1 h2 c' hc' => bcell_ne hi h2 hc hc' (by omega))
            (fun l hl _ => bcell_hdr_ne hi hl hc (.inl rfl)) (fun l hl _ => bcell_hdr_ne hi hl hc (.inr rfl)),
            vmem _ (bcell_hdr_ne hi li4 hc (.inl rfl)) (fun l hl _ => bcell_hdr_ne hi hl hc (.inr rfl))]
          exact ucell c hc
        · exact tcl j c (by omega) hj2 hc
      · intro j hj1 hj2 hlast
        by_cases hj : j = i
        · subst hj
          have hlt' : bLay j < bLay (j + 1) := by
            rw [blay_hdr j (by omega) hlast]; exact blay_lt_next j (by omega) hlast
          rw [keep _ (fun j' h1 h2 c' hc' => (bcell_hdr_ne h2 li4 hc' (.inl rfl)).symm)
            (fun l hl h => bhdr_ne li4 hl (.inl rfl) (.inl rfl) (.inl (by omega)))
            (fun l hl _ => bhdr_ne li4 hl (.inl rfl) (.inr rfl) (.inr (by decide)))]
          exact v8 hlast
        · exact th8 j (by omega) hj2 hlast
      · intro l hl hlt'
        by_cases hle' : l ≤ bLay (i + 1)
        · rw [keep _ (fun j' h1 h2 c' hc' => (bcell_hdr_ne h2 hl hc' (.inr rfl)).symm)
            (fun m hm _ => bhdr_ne hl hm (.inr rfl) (.inl rfl) (.inr (by decide)))
            (fun m hm h => bhdr_ne hl hm (.inr rfl) (.inr rfl) (.inl (by omega)))]
          exact v16 l hl hlt' hle'
        · exact th16 l hl (by omega)
    cases hLst : bLast i
    · simp only [hLst, Bool.false_eq_true, if_false] at upc
      have hlt : i + 1 < 47 := by
        by_contra h; have : i = 46 := by omega
        subst this; exact absurd hLst (by decide)
      have ug' : regsBS u = bSt (i + 1) := by rw [ug]; show _ = if bLast i then _ else _; rw [hLst]; rfl
      rw [show bRecA i + 64 = bRecA (i + 1) from (brec_next i hi hLst).symm] at u5
      have lay := blay_next i (by omega) hLst
      refine finish u 53 cu su (by omega) (by omega) hlt upc u5 ug' (by rw [u9, h9, lay]) u11 (by omega)
        (fun _ => lay) (fun _ _ _ => rfl) (fun h => absurd h (by simp [hLst])) (fun l hl h1 h2 => by omega) ?_ ?_
      · intro j h1 h2
        have m := bmono i hi j h2 (by omega)
        have rj := brec_range j h2
        rw [far _ (by omega) (by omega), far _ (by omega) (by omega), far _ (by omega) (by omega),
          far _ (by omega) (by omega)]
        exact hrows j (by omega) h2
      · intro l hl hil
        have m := bhdr_after i hi l hl (by omega)
        have hr := bhdr_range l hl
        rw [far _ (by omega) (by omega), far _ (by omega) (by omega), far _ (by omega) (by omega),
          far _ (by omega) (by omega)]
        exact hhdr l hl (by omega)
    · simp only [hLst, if_true] at upc
      have hr0 := bhdr_range (bLay i) li4
      obtain ⟨e, se, epc, eregs, emem⟩ := btail_run (CodeAt.sub h2 11 3 (by decide)) u upc (h := bHdrA (bLay i))
        (by omega) hr0.2.2 (u9.trans h9)
      have e7 : u.getReg .x7 = (bStep (bSt i) (bW0 i) (bDs i) (bN i)).b := by
        have := congrArg BS.b ug; simpa [regsBS] using this
      have eclr : BinOp.eval .add (u.getReg .x7) 18446744073709551592#64 = bClr i := by rw [e7]; rfl
      rw [eclr] at emem
      obtain ⟨w, sw, wpc, wpres, wm⟩ := bchk_run (CodeAt.sub h3 0 3 (by decide)) e epc
      have w5 : w.getReg .x5 = W (bRecA i + 64) := (wpres .x5 (by decide)).trans ((eregs .x5 (by decide)).trans u5)
      have w11 : w.getReg .x11 = s.getReg .x11 := (wpres .x11 (by decide)).trans ((eregs .x11 (by decide)).trans u11)
      rw [(eregs .x5 (by decide)).trans u5] at wpc
      have wmem : ∀ q, w.getMem q = if q = W (bHdrA (bLay i) + 8) then bClr i else u.getMem q := fun q =>
        (wm q).trans (emem q)
      by_cases hend : i = 46
      · subst hend
        rw [if_pos (by rw [brec_end])] at wpc
        refine ⟨w, 53 + (3 + 3), cu + (3 + 3), (su.trans se).trans sw, by omega, by omega, wpc, w11, ?_, ?_, ?_, ?_⟩
        · intro q hq1 hq2 _
          rw [wmem, if_neg (hq2 _ li4 (le_refl _))]
          exact notc q (hq1 46 (le_refl _) (by decide))
        · intro j c hj1 hj2 hc
          rw [show j = 46 by omega, wmem, if_neg (bcell_hdr_ne (by decide) li4 hc (.inl rfl))]
          exact ucell c hc
        · intro j hj1 hj2 _
          rw [show j = 46 by omega, wmem, if_pos rfl]
        · intro l hl h; have : bLay 46 = 3 := by decide
          omega
      · obtain ⟨eh, enext, lt4, estart⟩ := brec_hdr i (by omega) hLst
        have hr := bhdr_range _ lt4
        have hne : W (bRecA i + 64) ≠ W 0xff35b0 := by
          apply W_ne (by omega) (by decide)
          rw [eh]; have := bhdr_after i hi _ lt4 (by omega); omega
        rw [if_neg hne] at wpc
        obtain ⟨y, sy, ypc, yreg, ymem⟩ := bback_run (CodeAt.sub h3 3 1 (by decide)) w wpc
        rw [eh] at w5
        obtain ⟨x, sx, xpc, x5, x9, xg, xpres, xm⟩ :=
          blayer_run (CodeAt.sub hH 2 10 (by decide)) hT y ypc (by omega) hr.2.2 ((yreg .x5).trans w5)
        have lay := blay_hdr i (by omega) hLst
        have hlt : i + 1 < 47 := by omega
        have hlay : bLay i < bNextL i := blay_lt_next i (by omega) hLst
        have hC := bhdr_range (bLay i) li4
        have hNe : bLay i ≠ bNextL i := by omega
        have c816 : W (bHdrA (bLay i) + 8) ≠ W (bHdrA (bNextL i) + 16) :=
          bhdr_ne' li4 lt4 hNe (by decide) (by decide)
        have xmu : ∀ q, q ≠ W (bHdrA (bNextL i) + 16) → q ≠ W (bHdrA (bLay i) + 8) → x.getMem q = u.getMem q := by
          intro q h16 h8
          rw [xm, if_neg h16, ymem, wmem, if_neg h8]
        have x8 : x.getMem (W (bHdrA (bLay i) + 8)) = bClr i := by
          rw [xm, if_neg c816, ymem, wmem, if_pos rfl]
        have x16 : x.getMem (W (bHdrA (bNextL i) + 16)) = bCap (bW0 (i + 1)) := by
          rw [xm, if_pos rfl, ymem, wmem, if_neg (bhdr_ne' lt4 li4 (Ne.symm hNe) (by decide) (by decide)),
            ← enext, far _ (by omega) (by omega)]
          exact congrArg bCap (hrows (i + 1) (by omega) hlt).1
        have uhdr (o : Nat) (ho : o < 80) (l : Nat) (hl : l < 4) (hil : i < bStart l) :
            u.getMem (W (bHdrA l + o)) = s.getMem (W (bHdrA l + o)) := by
          have := bhdr_after i hi l hl hil
          have := bhdr_range l hl
          exact far _ (by omega) (by omega)
        have xg' : regsBS x = bSt (i + 1) := by
          rw [xg]
          obtain ⟨hb0, hb24, hb72, hb8⟩ := hhdr (bNextL i) lt4 (by omega)
          have yhdr (o : Nat) (ho : o < 80) : y.getMem (W (bHdrA (bNextL i) + o)) =
              s.getMem (W (bHdrA (bNextL i) + o)) := by
            rw [ymem, wmem, if_neg (bhdr_ne' lt4 li4 (Ne.symm hNe) ho (by decide)),
              uhdr o ho _ lt4 (by omega)]
          rw [show W (bHdrA (bNextL i)) = W (bHdrA (bNextL i) + 0) by rfl, yhdr 0 (by decide), yhdr 24 (by decide),
            yhdr 72 (by decide), yhdr 8 (by decide)]
          rw [show bHdrA (bNextL i) + 0 = bHdrA (bNextL i) from rfl, hb0, hb24, hb72, hb8]
          show _ = if bLast i then _ else _
          rw [hLst]; rfl
        rw [← enext] at x5
        refine finish x _ _ ((((su.trans se).trans sw).trans sy).trans sx) (by omega) (by omega) hlt xpc x5 xg'
          (by rw [x9, lay]) ((xpres .x11 (by decide)).trans ((yreg .x11).trans w11)) (by omega)
          (fun h => absurd hLst (by simp [h])) ?_ (fun _ => x8) ?_ ?_ ?_
        · intro q h8 h16
          exact xmu q (h16 _ lt4 hlay) h8
        · intro l hl h1 h2
          have hs := blay_succ i (by omega) hLst
          rw [show l = bNextL i by omega, estart]
          exact x16
        · intro j h1 h2
          have m := bmono i hi j h2 (by omega)
          have rj := brec_range j h2
          have nh (o : Nat) (ho : o < 64) : W (bRecA j + o) ≠ W (bHdrA (bNextL i) + 16) ∧
              W (bRecA j + o) ≠ W (bHdrA (bLay i) + 8) :=
            ⟨brec_hdr_ne' h2 lt4 ho (by decide), brec_hdr_ne' h2 li4 ho (by decide)⟩
          rw [show W (bRecA j) = W (bRecA j + 0) by rfl, xmu _ (nh 0 (by decide)).1 (nh 0 (by decide)).2,
            xmu _ (nh 48 (by decide)).1 (nh 48 (by decide)).2, xmu _ (nh 56 (by decide)).1 (nh 56 (by decide)).2,
            xmu _ (nh 16 (by decide)).1 (nh 16 (by decide)).2,
            far _ (by omega) (by omega), far _ (by omega) (by omega), far _ (by omega) (by omega),
            far _ (by omega) (by omega)]
          exact hrows j (by omega) h2
        · intro l hl hil
          have hlN : l ≠ bNextL i := by intro e; subst e; omega
          have hlC : l ≠ bLay i := by intro e; subst e; omega
          have nh (o : Nat) (ho : o < 80) : W (bHdrA l + o) ≠ W (bHdrA (bNextL i) + 16) ∧
              W (bHdrA l + o) ≠ W (bHdrA (bLay i) + 8) :=
            ⟨bhdr_ne' hl lt4 hlN ho (by decide), bhdr_ne' hl li4 hlC ho (by decide)⟩
          rw [show W (bHdrA l) = W (bHdrA l + 0) by rfl, xmu _ (nh 0 (by decide)).1 (nh 0 (by decide)).2,
            xmu _ (nh 24 (by decide)).1 (nh 24 (by decide)).2, xmu _ (nh 72 (by decide)).1 (nh 72 (by decide)).2,
            xmu _ (nh 8 (by decide)).1 (nh 8 (by decide)).2,
            uhdr 0 (by decide) l hl (by omega), uhdr 24 (by decide) l hl (by omega),
            uhdr 72 (by decide) l hl (by omega), uhdr 8 (by decide) l hl (by omega)]
          exact hhdr l hl (by omega)

theorem bout_ok : ∀ j < 47, ∀ c < 4, (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0 =
    W ((booksNat >>> (8 * (bRecOff.getD j 0 + bCellOff c))) % 2 ^ 64) := by decide +kernel
/-- Yukon R-b1: header words 1 (clearEnd) and 2 (mTop) as generated. -/
theorem bclr_ok : ∀ j < 47, bLast j = true →
    bClr j = W ((booksNat >>> (8 * (bHdrOff (bLay j) + 8))) % 2 ^ 64) := by decide +kernel
theorem bmtop_ok : ∀ l < 4, bCap (bW0 (bStart l)) = W ((booksNat >>> (8 * (bHdrOff l + 16))) % 2 ^ 64) := by
  decide +kernel
theorem bsp_rec : ∀ j < 47, W ((booksSparseNat >>> (8 * bRecOff.getD j 0)) % 2 ^ 64) = bW0 j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 48))) % 2 ^ 64) = bDs j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 56))) % 2 ^ 64) = bN j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 16))) % 2 ^ 64) = bW2 j := by decide +kernel
theorem bsp_hdr : ∀ l < 4, W ((booksSparseNat >>> (8 * bHdrOff l)) % 2 ^ 64) = bBaseL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 24))) % 2 ^ 64) = bCntL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 72))) % 2 ^ 64) = bCL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 8))) % 2 ^ 64) = bHd0L.getD l 0 := by decide +kernel

def bLastOf (l : Nat) : Nat := [9, 23, 33, 46].getD l 0
theorem blastof : ∀ l < 4, bLastOf l < 47 ∧ bLast (bLastOf l) = true ∧ bLay (bLastOf l) = l := by decide +kernel

def bInCell (i : Nat) : Bool :=
  (List.range 47).any (fun j => (List.range 4).any fun c => 8 * (i / 8) == bRecOff.getD j 0 + bCellOff c) ||
  (List.range 4).any (fun l => 8 * (i / 8) == bHdrOff l + 8 || 8 * (i / 8) == bHdrOff l + 16)

private theorem bagreeT0 : ∀ i < 196, bInCell (196 * 0 + i) = false →
    byteOf booksSparseNat (196 * 0 + i) = byteOf booksNat (196 * 0 + i) := by decide +kernel
private theorem bagreeT1 : ∀ i < 196, bInCell (196 * 1 + i) = false →
    byteOf booksSparseNat (196 * 1 + i) = byteOf booksNat (196 * 1 + i) := by decide +kernel
private theorem bagreeT2 : ∀ i < 196, bInCell (196 * 2 + i) = false →
    byteOf booksSparseNat (196 * 2 + i) = byteOf booksNat (196 * 2 + i) := by decide +kernel
private theorem bagreeT3 : ∀ i < 196, bInCell (196 * 3 + i) = false →
    byteOf booksSparseNat (196 * 3 + i) = byteOf booksNat (196 * 3 + i) := by decide +kernel
private theorem bagreeT4 : ∀ i < 196, bInCell (196 * 4 + i) = false →
    byteOf booksSparseNat (196 * 4 + i) = byteOf booksNat (196 * 4 + i) := by decide +kernel
private theorem bagreeT5 : ∀ i < 196, bInCell (196 * 5 + i) = false →
    byteOf booksSparseNat (196 * 5 + i) = byteOf booksNat (196 * 5 + i) := by decide +kernel
private theorem bagreeT6 : ∀ i < 196, bInCell (196 * 6 + i) = false →
    byteOf booksSparseNat (196 * 6 + i) = byteOf booksNat (196 * 6 + i) := by decide +kernel
private theorem bagreeT7 : ∀ i < 196, bInCell (196 * 7 + i) = false →
    byteOf booksSparseNat (196 * 7 + i) = byteOf booksNat (196 * 7 + i) := by decide +kernel
private theorem bagreeT8 : ∀ i < 196, bInCell (196 * 8 + i) = false →
    byteOf booksSparseNat (196 * 8 + i) = byteOf booksNat (196 * 8 + i) := by decide +kernel
private theorem bagreeT9 : ∀ i < 196, bInCell (196 * 9 + i) = false →
    byteOf booksSparseNat (196 * 9 + i) = byteOf booksNat (196 * 9 + i) := by decide +kernel
private theorem bagreeT10 : ∀ i < 196, bInCell (196 * 10 + i) = false →
    byteOf booksSparseNat (196 * 10 + i) = byteOf booksNat (196 * 10 + i) := by decide +kernel
private theorem bagreeT11 : ∀ i < 196, bInCell (196 * 11 + i) = false →
    byteOf booksSparseNat (196 * 11 + i) = byteOf booksNat (196 * 11 + i) := by decide +kernel
private theorem bagreeT12 : ∀ i < 196, bInCell (196 * 12 + i) = false →
    byteOf booksSparseNat (196 * 12 + i) = byteOf booksNat (196 * 12 + i) := by decide +kernel
private theorem bagreeT13 : ∀ i < 196, bInCell (196 * 13 + i) = false →
    byteOf booksSparseNat (196 * 13 + i) = byteOf booksNat (196 * 13 + i) := by decide +kernel
private theorem bagreeT14 : ∀ i < 196, bInCell (196 * 14 + i) = false →
    byteOf booksSparseNat (196 * 14 + i) = byteOf booksNat (196 * 14 + i) := by decide +kernel
private theorem bagreeT15 : ∀ i < 196, bInCell (196 * 15 + i) = false →
    byteOf booksSparseNat (196 * 15 + i) = byteOf booksNat (196 * 15 + i) := by decide +kernel
theorem bagree : ∀ i < 3136, bInCell i = false → byteOf booksSparseNat i = byteOf booksNat i := by
  intro i hi h
  obtain ⟨k, r, hk, hr, rfl⟩ : ∃ k r, k < 16 ∧ r < 196 ∧ i = 196 * k + r :=
    ⟨i / 196, i % 196, by omega, Nat.mod_lt _ (by decide), (Nat.div_add_mod i 196).symm⟩
  match k, hk with
  | 0, _ => exact bagreeT0 r hr h
  | 1, _ => exact bagreeT1 r hr h
  | 2, _ => exact bagreeT2 r hr h
  | 3, _ => exact bagreeT3 r hr h
  | 4, _ => exact bagreeT4 r hr h
  | 5, _ => exact bagreeT5 r hr h
  | 6, _ => exact bagreeT6 r hr h
  | 7, _ => exact bagreeT7 r hr h
  | 8, _ => exact bagreeT8 r hr h
  | 9, _ => exact bagreeT9 r hr h
  | 10, _ => exact bagreeT10 r hr h
  | 11, _ => exact bagreeT11 r hr h
  | 12, _ => exact bagreeT12 r hr h
  | 13, _ => exact bagreeT13 r hr h
  | 14, _ => exact bagreeT14 r hr h
  | 15, _ => exact bagreeT15 r hr h
  | k + 16, hk => omega
theorem bnat_lt : booksNat < 2 ^ (8 * 3136) := by decide +kernel
theorem bcell_lt : ∀ j < 47, ∀ c < 4, bRecOff.getD j 0 + bCellOff c + 8 ≤ 3136 := by decide +kernel
theorem bhcell_lt : ∀ l < 4, bHdrOff l + 24 ≤ 3136 := by decide +kernel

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

set_option maxHeartbeats 4000000 in
theorem bgen_run {im : Image} (h1 : CodeAt im 0x5648#64 bR1) (hM : CodeAt im 0x2e38#64 bR1Mid) (hE : CodeAt im 0x3bb8#64 bR1End) (hP : CodeAt im 0x40ec#64 bP)
    (h2 : CodeAt im 0x4c58#64 bR2) (h3 : CodeAt im 0x266c#64 bEnd) (hH : CodeAt im 0x23e4#64 bH)
    (hT : CodeAt im 0x28b0#64 bT)
    (s : MachineState) (hpc : s.pc = 0x23e4#64)
    {M : Nat} (hb : BytesAt s 0xff2970 54928 M) (hlo : M % 2 ^ (8 * 3136) = booksSparseNat) :
    ∃ t k c, Steps im s k c t ∧ k ≤ 3543 ∧ c ≤ 9417 ∧ t.pc = 0x4ed0#64 ∧ t.getReg .x11 = s.getReg .x11 ∧
      BytesAt t 0xff2970 54928 ((M >>> (8 * 3136)) <<< (8 * 3136) + booksNat) ∧
      MemEqOutside [(0xff2970, 0xff35b0)] s t := by
  have memw (o : Nat) (ho : o % 8 = 0) (h8 : o + 8 ≤ 3136) :
      s.getMem (W (0xff2970 + o)) = W ((booksSparseNat >>> (8 * o)) % 2 ^ 64) := by
    rw [bword_of_bytes hb (by decide) o ho (by omega) (by decide), bshift_mod M 3136 o h8, hlo]
  obtain ⟨u0, s0, u0pc, u05, u0pres, u0m⟩ := binit_run (CodeAt.sub hH 0 2 (by decide)) s hpc
  have hr0 := bhdr_range 0 (by decide)
  obtain ⟨u1, s1, u1pc, u15, u19, u1g, u1pres, u1m⟩ :=
    blayer_run (CodeAt.sub hH 2 10 (by decide)) hT u0 u0pc (h := bHdrA 0) (by omega) hr0.2.2 u05
  have recw (j : Nat) (hj : j < 47) (o : Nat) (ho : o < 64) (ho8 : o % 8 = 0) :
      u1.getMem (W (bRecA j + o)) = s.getMem (W (bRecA j + o)) := by
    rw [u1m, if_neg (brec_hdr_ne' hj (by decide : 0 < 4) ho (by decide)), u0m]
  have hdrw (l : Nat) (hl : l < 4) (o : Nat) (ho : o < 80) (hne : l ≠ 0 ∨ o ≠ 16) :
      u1.getMem (W (bHdrA l + o)) = s.getMem (W (bHdrA l + o)) := by
    rw [u1m, if_neg, u0m]
    rcases hne with h | h
    · exact bhdr_ne' hl (by decide) h ho (by decide)
    · intro e
      have rl := bhdr_range l hl
      have := W_inj (by omega) (by omega) e
      have : l = 0 := by
        by_contra hl0
        have := bhdr_mono 0 (by decide) l hl (by omega)
        omega
      subst this; omega
  have sprec (j : Nat) (hj : j < 47) (o : Nat) (h8 : o % 8 = 0) (ho : o + 8 ≤ 64) :
      s.getMem (W (bRecA j + o)) = W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + o))) % 2 ^ 64) := by
    have r2 : bRecOff.getD j 0 + 64 ≤ 3136 := by have := (brec_range j hj).2.1; unfold bRecA at this; omega
    have r8 : bRecOff.getD j 0 % 8 = 0 := by have := (brec_range j hj).2.2; unfold bRecA at this; omega
    rw [show bRecA j + o = 0xff2970 + (bRecOff.getD j 0 + o) by unfold bRecA; omega, memw _ (by omega) (by omega)]
  have sphdr (l : Nat) (hl : l < 4) (o : Nat) (h8 : o % 8 = 0) (ho : o + 8 ≤ 80) :
      s.getMem (W (bHdrA l + o)) = W ((booksSparseNat >>> (8 * (bHdrOff l + o))) % 2 ^ 64) := by
    have hr := bhdr_range l hl
    have ho' : bHdrOff l + 80 ≤ 3136 := by unfold bHdrA at hr; omega
    have h8' : bHdrOff l % 8 = 0 := by unfold bHdrA at hr; omega
    rw [show bHdrA l + o = 0xff2970 + (bHdrOff l + o) by unfold bHdrA; omega, memw _ (by omega) (by omega)]
  obtain ⟨hb0, hb24, hb72, hb8⟩ := bsp_hdr 0 (by decide)
  have g0 : regsBS u1 = bSt 0 := by
    rw [u1g, u0m, u0m, u0m, u0m]
    show _ = bReset 0
    simp only [bReset]
    rw [show W (bHdrA 0) = W (bHdrA 0 + 0) by rfl, sphdr 0 (by decide) 0 (by decide) (by decide),
      sphdr 0 (by decide) 24 (by decide) (by decide), sphdr 0 (by decide) 72 (by decide) (by decide),
      sphdr 0 (by decide) 8 (by decide) (by decide)]
    rw [show bHdrOff 0 + 0 = bHdrOff 0 from rfl, hb0, hb24, hb72, hb8]
  rw [show bHdrA 0 + 32 = bRecA 0 from rfl] at u15
  have rows : ∀ j, 0 ≤ j → j < 47 → u1.getMem (W (bRecA j)) = bW0 j ∧ u1.getMem (W (bRecA j + 48)) = bDs j ∧
      u1.getMem (W (bRecA j + 56)) = bN j ∧ u1.getMem (W (bRecA j + 16)) = bW2 j := by
    intro j _ hj
    obtain ⟨a, b, c, d⟩ := bsp_rec j hj
    rw [show W (bRecA j) = W (bRecA j + 0) by rfl, recw j hj 0 (by decide) (by decide),
      recw j hj 48 (by decide) (by decide), recw j hj 56 (by decide) (by decide), recw j hj 16 (by decide) (by decide),
      sprec j hj 0 (by decide) (by decide), sprec j hj 48 (by decide) (by decide),
      sprec j hj 56 (by decide) (by decide), sprec j hj 16 (by decide) (by decide)]
    exact ⟨by simpa using a, b, c, d⟩
  have hdrs : ∀ l < 4, 0 < bStart l → u1.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
      u1.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ u1.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
      u1.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0 := by
    intro l hl _
    obtain ⟨a, b, c, d⟩ := bsp_hdr l hl
    rw [show W (bHdrA l) = W (bHdrA l + 0) by rfl, hdrw l hl 0 (by decide) (.inr (by decide)),
      hdrw l hl 24 (by decide) (.inr (by decide)), hdrw l hl 72 (by decide) (.inr (by decide)),
      hdrw l hl 8 (by decide) (.inr (by decide)),
      sphdr l hl 0 (by decide) (by decide), sphdr l hl 24 (by decide) (by decide),
      sphdr l hl 72 (by decide) (by decide), sphdr l hl 8 (by decide) (by decide)]
    exact ⟨by simpa using a, b, c, d⟩
  obtain ⟨u2, k, c, s2, hk, hc2, u2pc, u211, u2fr, u2cl, u2h8, u2h16⟩ :=
    bgen_loop h1 hM hE hP h2 h3 hH hT 47 0 u1 rfl (by decide) u1pc u15 g0 u19 rows hdrs
  have hf : fetch im u2 = some (.base (.JAL .x0 10324#21)) := by
    rw [CodeAt.fetch_at h3 4 bExit rfl u2 (u2pc.trans (by decide))]; rfl
  have sj := bJump hf (p := 0x4ed0#64) (by rw [u2pc]; rfl)
  have h016 : u2.getMem (W (bHdrA 0 + 16)) = bCap (bW0 (bStart 0)) := by
    rw [show bStart 0 = 0 from rfl, u2fr _ (fun j _ hj c hc => (bcell_hdr_ne hj (by decide) hc (.inr rfl)).symm)
      (fun l hl _ => bhdr_ne (by decide) hl (.inr rfl) (.inl rfl) (.inr (by decide))) (fun l hl h => by
        exact bhdr_ne' (by decide : 0 < 4) hl (by have : bLay 0 = 0 := rfl; omega) (by decide) (by decide)),
      u1m, if_pos rfl, u0m, show bHdrA 0 + 32 = bRecA 0 + 0 from rfl, sprec 0 (by decide) 0 (by decide) (by decide)]
    exact congrArg bCap (by simpa using (bsp_rec 0 (by decide)).1)
  have notcell : ∀ q : Word, (q.toNat < 0xff2970 ∨ 0xff35b0 ≤ q.toNat ∨
      ((∀ j < 47, ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) ∧
        (∀ l < 4, q ≠ W (bHdrA l + 8)) ∧ (∀ l < 4, q ≠ W (bHdrA l + 16)))) →
      (u2.setPC 0x4ed0#64).getMem q = s.getMem q := by
    intro q hq
    have side : (∀ j < 47, ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) ∧
        (∀ l < 4, q ≠ W (bHdrA l + 8)) ∧ (∀ l < 4, q ≠ W (bHdrA l + 16)) := by
      rcases hq with hq | hq | hq
      · refine ⟨fun j hj c hc e => ?_, fun l hl e => ?_, fun l hl e => ?_⟩ <;> rw [e] at hq
        · have := (brec_range j hj).1
          have := (brec_range j hj).2.1
          rw [bv_ofNat_toNat_of_lt (by unfold bCellOff; interval_cases c <;> simp <;> omega)] at hq
          unfold bCellOff at hq; interval_cases c <;> simp at hq <;> omega
        · have := bhdr_range l hl; rw [bv_ofNat_toNat_of_lt (by omega)] at hq; omega
        · have := bhdr_range l hl; rw [bv_ofNat_toNat_of_lt (by omega)] at hq; omega
      · refine ⟨fun j hj c hc e => ?_, fun l hl e => ?_, fun l hl e => ?_⟩ <;> rw [e] at hq
        · have := (brec_range j hj).2.1
          rw [bv_ofNat_toNat_of_lt (by unfold bCellOff; interval_cases c <;> simp <;> omega)] at hq
          unfold bCellOff at hq; interval_cases c <;> simp at hq <;> omega
        · have := bhdr_range l hl; rw [bv_ofNat_toNat_of_lt (by omega)] at hq; omega
        · have := bhdr_range l hl; rw [bv_ofNat_toNat_of_lt (by omega)] at hq; omega
      · exact hq
    obtain ⟨hc, h8, h16⟩ := side
    rw [MachineState.getMem_setPC, u2fr q (fun j _ hj c hc' => hc j hj c hc') (fun l hl _ => h8 l hl)
      (fun l hl _ => h16 l hl), u1m, if_neg (h16 0 (by decide)), u0m]
  refine ⟨u2.setPC 0x4ed0#64, 2 + 15 + k + 1, 2 + 15 + c + 1, ((s0.trans s1).trans s2).trans sj, by omega,
    by omega, rfl, ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, u211, u1pres .x11 (by decide), u0pres .x11 (by decide)]
  · intro i hi
    rw [getByte_of_word _ (by decide) i (by omega)]
    by_cases hlow : i < 3136
    · rw [blow_byte M booksNat bnat_lt i hlow]
      cases hin : bInCell i
      · have hne : (∀ j < 47, ∀ c < 4, W (0xff2970 + 8 * (i / 8)) ≠ W (bRecA j + bCellOff c)) ∧
            (∀ l < 4, W (0xff2970 + 8 * (i / 8)) ≠ W (bHdrA l + 8)) ∧
            (∀ l < 4, W (0xff2970 + 8 * (i / 8)) ≠ W (bHdrA l + 16)) := by
          unfold bInCell at hin
          simp only [Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, List.mem_range, beq_iff_eq,
            Bool.or_eq_true, not_exists, not_and, not_or] at hin
          obtain ⟨hr, hh⟩ := hin
          refine ⟨fun j hj c hc => ?_, fun l hl => ?_, fun l hl => ?_⟩
          · have hcl := bcell_lt j hj c hc
            apply W_ne (by omega) (by unfold bRecA; omega)
            intro e; exact hr j hj c hc (by unfold bRecA at e; omega)
          · have := bhcell_lt l hl
            apply W_ne (by omega) (by unfold bHdrA; omega)
            intro e; exact (hh l hl).1 (by unfold bHdrA at e; omega)
          · have := bhcell_lt l hl
            apply W_ne (by omega) (by unfold bHdrA; omega)
            intro e; exact (hh l hl).2 (by unfold bHdrA at e; omega)
        rw [notcell _ (.inr (.inr hne)), ← getByte_of_word _ (by decide) i (by omega), hb i hi,
          ← bbyteOf_mod M 3136 i hlow, hlo, bagree i hlow hin]
      · unfold bInCell at hin
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hin
        rcases hin with ⟨j, hj, c, hc, e⟩ | ⟨l, hl, e | e⟩
        · have hcl := bcell_lt j hj c hc
          rw [show 0xff2970 + 8 * (i / 8) = bRecA j + bCellOff c by unfold bRecA; omega, MachineState.getMem_setPC,
            u2cl j c (Nat.zero_le _) hj hc, bout_ok j hj c hc, bextractByte_W _ _ _ (by omega)]
          congr 2; omega
        · have := bhcell_lt l hl
          obtain ⟨jl, ll, lay⟩ := blastof l hl
          rw [show 0xff2970 + 8 * (i / 8) = bHdrA (bLay (bLastOf l)) + 8 by rw [lay]; unfold bHdrA; omega,
            MachineState.getMem_setPC, u2h8 _ (Nat.zero_le _) jl ll, bclr_ok _ jl ll, lay,
            bextractByte_W _ _ _ (by omega)]
          congr 2; omega
        · have := bhcell_lt l hl
          rw [show 0xff2970 + 8 * (i / 8) = bHdrA l + 16 by unfold bHdrA; omega, MachineState.getMem_setPC]
          by_cases hl0 : l = 0
          · subst hl0
            rw [h016, bmtop_ok 0 (by decide), bextractByte_W _ _ _ (by omega)]
            congr 2; omega
          · rw [u2h16 l hl (by show 0 < l; omega), bmtop_ok l hl, bextractByte_W _ _ _ (by omega)]
            congr 2; omega
    · rw [bhigh_byte M booksNat bnat_lt i (by omega)]
      rw [notcell _ (.inr (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))),
        ← getByte_of_word _ (by decide) i (by omega), hb i hi]
  · intro q hq
    have h1 := hq _ (List.mem_singleton.mpr rfl)
    exact notcell q (by simp only at h1; omega)

end BGen

end ShrincsGolfCandidate.S2769.Machine.Lz
