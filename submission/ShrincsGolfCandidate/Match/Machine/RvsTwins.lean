-- Modified 2026-12-21 (Yukon, S4a: the four layer drivers share one NTT front and one scatter routine (132 -> 81 words); the image's last 38 words (twins tail, walk enter/return block, twins words 0..20) move into the freed words at 0x3888, the twins check's three far branches through jumps at 0x3920; signer 21996 -> 21844 bytes; ours): twins words 0..20 at 0x38cc, tail at 0x3888, words 13/19 and tail word 1 branch to the jumps at 0x3920 (`btrA/B/C`, +1 step on those paths); `bgback` re-encoded.
-- Modified 2026-12-21 (Yukon, MA: the prepare's three syndrome mul-add-reduce copies become one 59-word body (prepare words 250..291, 404..421) called from three sites (196..219); the twins check's words 20.. move into the freed words at 0x57f8 (prepare words 308..368); idea: Yukon signer R&D idea 3, extends P-r3; ported onto prasincs' submission 4c6cac16): `twinsMoved` at 0x57f8, `pcT` maps words 20.. there; `twinsCode` is 21 words (word 20 jumps, `pcJ`); `step_uindex` takes the jump (6 -> 7 steps); the tail's beq/jal re-encoded.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): twins words 80..89 run as hops through `twinsHoleA` (0x5abc), `twinsHoleB` (0x2914) and `twinsHoleC` (0x1ec0); `twinsCode` is 81 words; the guard select takes 38 steps.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): the twins check's last three words run at 0x6238 (`bgfin`, `bgdesc`, `Code.tail`); `twinsCode` is 91 words; `bgback` jumps to 0x6238.
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): the inlined pick runs at 0x2680 (`pickHole`, `bghop`, `bgback`); `twinsCode` is 94 words; the guard select takes 35 steps.
-- Modified 2026-12-18 (Yukon, R-a: one CODE_sort, the calls go to the selector's copy at 0x3560; idea: iwantaname21, submission b2b61243): the twins check calls the selector's `CODE_sort` at 0x3560.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): `TwinsSpec` no longer carries the unused `pickCode` fact (its words at 0x2414 hold packer code).
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Tighten the window after the twins routine and relink the out-of-line blocks. Close the unused search, retry and grid reservations. Share the exhaustion jump and link the refill exit directly to the route entry.
import ShrincsGolfCandidate.Match.Machine.SignTop

/-! # F twin check and selection (`RvsTwins.lean`)

Traverses the two subtrees below the F root (`i = 2, 3`) in heap DFS order,
using `CODE_sort` at `0x3500` (Yukon R-a: the selector's copy) for upper levels (`h ≥ 3`, 128-bit Merkle nodes)
and an exact 129-bit pairwise twin check + inlined `Guard.pickCode` for guard
levels (`h ≤ 2`, list length `≤ 32`), writing the selected tree into `0x60000`
and saved guard openings into `0x70000`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1 nodeHiBit)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- Yukon MA: the twins check's words 0..19 and, at word 20 (`pcJ`), the jump to 0x57f8, where words 20.. run
(`twinsMoved`, prepareCode words 308..368). -/
private def twinsFront : List (BitVec 32) := [
  0x00040937#32, 0x000609b7#32, 0x0589bc23#32, 0x0799bc23#32, 0x00200413#32, 0x00641493#32,
  0x012484b3#32, 0x00541a13#32, 0x013a0a33#32, 0x0184ec83#32, 0x0084ea83#32, 0x0284bb03#32,
  0x00300293#32, 0x025b6263#32, 0x000a8693#32, 0x00eda537#32, 0x00ef25b7#32, 0x00000893#32,
  0xbedff0ef#32, 0x00089863#32, 0x6dd0106f#32]

/-- Yukon MA: the twins check's words 20..80 at 0x57f8 (prepareCode words 308..368; word 80 is the hop). -/
def twinsMoved : List (BitVec 32) := (FtsSignP.prepareCode.drop 308).take 61

/-- Yukon R-w1 (idea: Yukon K5; hole: unit W's twins free words): the inlined `Guard.pickCode` moves into the twins
free words at 0x2680 (`pickHole`); word 90 jumps there.  Yukon T1 (idea: Sikloon-btc, submission dc66725b): the pick's
last word jumps to the tail (`twinsEnd`, Yukon S4a: at 0x3888). -/
private def twinsTail : List (BitVec 32) := [
  0x006a3c23#32, 0x08080a63#32, 0x7a90106f#32]

/-- Yukon R-w2+: word 80 jumps to word 80's new place, `twinsHoleA` at 0x57f0 (then 0x2914, 0x1ec0, 0x2680).
Yukon MA: word 80 sits at 0x58e8 (`twinsMoved` word 60). -/
def twinsHop : List (BitVec 32) := [0xf09ff06f#32]
def pickHole : List (BitVec 32) := (Sr.UO.Retry.Twins.code.drop 29).take 20

def twinsCode : List (BitVec 32) := twinsFront

theorem twins_fits : twinsCode.length ≤ 21 := by decide

namespace RvsTwinsImpl

private abbrev W := BitVec.ofNat 64
private abbrev pcT (k : Nat) : Word :=
  if k < 20 then 0x38cc#64 + BitVec.ofNat 64 (4 * k) else 0x57f8#64 + BitVec.ofNat 64 (4 * (k - 20))
/-- Yukon MA: word 20's old slot, the jump to the moved words. -/
private abbrev pcJ : Word := 0x38cc#64 + BitVec.ofNat 64 (4 * 20)
private abbrev pcE (k : Nat) : Word := 0x3888#64 + BitVec.ofNat 64 (4 * k)
private abbrev cutF (i n : Nat) := (twinsFront.drop i).take n
private abbrev cutM (i n : Nat) := (twinsMoved.drop (i - 20)).take n
private abbrev cutT (i n : Nat) := (twinsTail.drop i).take n
private abbrev pcB (k : Nat) : Word := 0x2914#64 + BitVec.ofNat 64 (4 * k)
private abbrev cutB (i n : Nat) := (twinsHoleB.drop i).take n

shrincs_block binit    := symRun { noAlias := true } (cutF 0 5)  (pcT 0)  5
shrincs_block bvisitA  := symRun { noAlias := true } (cutF 5 4)  (pcT 5)  4
shrincs_block bvisitB  := symRun { noAlias := true } (cutF 9 5)  (pcT 9)  5
shrincs_block busort   := symRun { noAlias := true } (cutF 14 5) (pcT 14) 5
shrincs_block butest   := symRun { noAlias := true } (cutF 19 1) (pcT 19) 1
shrincs_block bujump   := symRun {} (cutF 20 1) pcJ 1
shrincs_block buindex  := symRun { noAlias := true } (cutM 20 6) (pcT 20) 6
shrincs_block buvalue  := symRun { noAlias := true } (cutM 26 6) (pcT 26) 6
shrincs_block buwrite  := symRun { noAlias := true } (cutM 32 4) (pcT 32) 4
shrincs_block bdescend := symRun { noAlias := true } (cutM 36 3) (pcT 36) 3
shrincs_block brefs    := symRun { noAlias := true } (cutM 39 3) (pcT 39) 3
shrincs_block bdone    := symRun { noAlias := true } (cutM 42 2) (pcT 42) 2
shrincs_block bparity  := symRun { noAlias := true } (cutM 44 2) (pcT 44) 2
shrincs_block bright   := symRun { noAlias := true } (cutM 46 2) (pcT 46) 2
shrincs_block bup      := symRun { noAlias := true } (cutM 48 2) (pcT 48) 2
shrincs_block bwin     := symRun { noAlias := true } (cutM 50 1) (pcT 50) 1
shrincs_block bfail    := symRun { noAlias := true } (cutM 51 1) (pcT 51) 1
shrincs_block bgsetup  := symRun { noAlias := true } (cutM 52 8) (pcT 52) 8
shrincs_block bouterT  := symRun { noAlias := true } (cutM 60 1) (pcT 60) 1
shrincs_block bouterB  := symRun { noAlias := true } (cutM 61 5) (pcT 61) 5
shrincs_block binnerT  := symRun { noAlias := true } (cutM 66 1) (pcT 66) 1
shrincs_block bcmp0    := symRun { noAlias := true } (cutM 67 2) (pcT 67) 2
shrincs_block bcmp1    := symRun { noAlias := true } (cutM 69 2) (pcT 69) 2
shrincs_block bcmp2    := symRun { noAlias := true } (cutM 71 2) (pcT 71) 2
shrincs_block binext   := symRun { noAlias := true } (cutM 73 3) (pcT 73) 3
shrincs_block bonext   := symRun { noAlias := true } (cutM 76 3) (pcT 76) 3
shrincs_block bgindex  := symRun { noAlias := true } (cutM 79 1) (pcT 79) 1
shrincs_block bgholeA  := symRun {} twinsHoleA 0x57f0#64 2
shrincs_block bgidx    := symRun {} (cutB 0 4) (pcB 0) 4
shrincs_block bgrefs   := symRun { noAlias := true } (cutB 4 3) (pcB 4) 3
shrincs_block bgholeC  := symRun {} twinsHoleC 0x1ec0#64 4
shrincs_block bgfin    := symRun { noAlias := true } (cutT 0 2)  (pcE 0) 2
shrincs_block bgdesc   := symRun { noAlias := true } (cutT 2 1)  (pcE 2) 1
shrincs_block bghop    := symRun {} twinsHop (pcT 80) 1
shrincs_block bgback   := symRun {} [0x1bc0106f#32] 0x26cc#64 1
shrincs_block btrA     := symRun {} (twinsTramps.take 1) 0x3920#64 1
shrincs_block btrB     := symRun {} ((twinsTramps.drop 1).take 1) 0x3924#64 1
shrincs_block btrC     := symRun {} ((twinsTramps.drop 2).take 1) 0x3928#64 1

private structure Code (im : Image) : Prop where
  front : CodeAt im 0x38cc twinsFront
  moved : CodeAt im 0x57f8 twinsMoved
  hop   : CodeAt im (pcT 80) twinsHop
  pick  : CodeAt im 0x2680 Guard.pickCode
  back  : CodeAt im 0x26cc [0x1bc0106f#32]
  tail  : CodeAt im 0x3888 twinsTail
  tramps : CodeAt im 0x3920 twinsTramps
  sort  : CodeAt im 0x3500 CODE_sort
  holeA : CodeAt im 0x57f0 twinsHoleA
  holeB : CodeAt im 0x2914 twinsHoleB
  holeC : CodeAt im 0x1ec0 twinsHoleC

private theorem code_of {im : Image} (hc : CodeAt im 0x38cc twinsCode)
    (hm : CodeAt im 0x57f8 ((FtsSignP.prepareCode.drop 308).take 61)) (hp : CodeAt im 0x2680 pickHole)
    (hs : CodeAt im 0x3500 CODE_sort) (ht : CodeAt im 0x3888 twinsEnd) (htr : CodeAt im 0x3920 twinsTramps)
    (ha : CodeAt im 0x57f0 twinsHoleA)
    (hb : CodeAt im 0x2914 twinsHoleB) (hcc : CodeAt im 0x1ec0 twinsHoleC) : Code im := by
  have hop : CodeAt im (pcT 80) twinsHop := by
    have e : twinsHop = (twinsMoved.drop 60).take 1 := by decide
    rw [e]; exact CodeAt.sub hm 60 1 (by decide)
  exact ⟨hc, hm, hop, CodeAt.sub hp 0 19 (by decide), CodeAt.sub hp 19 1 (by decide), ht, htr, hs, ha, hb, hcc⟩

private theorem Code.subF {im : Image} (hc : Code im) (i n : Nat) (h : i + n ≤ 21 ∧ i < 20) :
    CodeAt im (pcT i) (cutF i n) := by
  rw [show pcT i = 0x38cc#64 + BitVec.ofNat 64 (4 * i) from if_pos h.2]
  exact CodeAt.sub hc.front i n h.1

private theorem Code.subM {im : Image} (hc : Code im) (i n : Nat) (h : 20 ≤ i ∧ i + n ≤ 81) :
    CodeAt im (pcT i) (cutM i n) := by
  rw [show pcT i = 0x57f8#64 + BitVec.ofNat 64 (4 * (i - 20)) from if_neg (by omega)]
  have hl : twinsMoved.length = 61 := by decide
  exact CodeAt.sub hc.moved (i - 20) n (by rw [hl]; omega)

private theorem Code.subT {im : Image} (hc : Code im) (i n : Nat) (h : i + n ≤ 3) :
    CodeAt im (pcE i) (cutT i n) :=
  CodeAt.sub hc.tail i n h

private def cell (i : Nat) := 0x60000 + 32 * i
private def midCell (i : Nat) := 0x70000 + 32 * i
private def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i + 24)) = W (j + 1)

private structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000

private def Slot (s t : MachineState) (i : Nat) : Prop :=
  Eqr s t (cell i) (cell i + 32) ∧ Eqr s t (midCell i) (midCell i + 32)

private def Slab (u : Nat) (s t : MachineState) (i : Nat) : Prop :=
  Eqr s t ((plan u).entry i) ((plan u).entry i + 24 * (plan u).capacity i)

private structure Frame (u i : Nat) (s t : MachineState) : Prop where
  mem  : MemEqOutside twinWrites s t
  desc : Eqr s t 0x40000 0x50000
  aux  : Eqr s t 0xa40000 0xb40000
  heap : ∀ j, j < 1024 → ¬ Sub i j → Slot s t j
  slab : ∀ j, 2 ≤ j → j < 2 ^ (u + 4) → ¬ Sub i j → Slab u s t j

private def Other (u i : Nat) (s t : MachineState) : Prop :=
  ∀ j, 2 ≤ j → j < 2 ^ (u + 4) → i ≠ j → Slab u s t j

private structure Ready (u : Nat) (orig s : MachineState) (i j : Nat) : Prop extends At s i where
  pc   : s.pc = pcT 5
  idx  : Index s i j
  desc : Eqr orig s 0x40000 0x50000
  aux  : Eqr orig s 0xa40000 0xb40000
  slab : ∀ k, 2 ≤ k → k < 2 ^ (u + 4) → Sub i k → Slab u orig s k

private structure Written (s : MachineState) (i j h : Nat) (v m : Node) : Prop where
  node : NodeAt s (W (cell i)) v
  idx  : s.getMem (W (cell i + 24)) = W j
  mid  : h ≤ 2 → NodeAt s (W (midCell i)) m

private def Placed (s : MachineState) : VT → Nat → Nat → Prop
  | .low x n m, h, i => i < 1024 ∧ h = 0 ∧ Written s i n h x m
  | .up x l r m, h, i => i < 1024 ∧ (∃ j, Written s i j h x m) ∧
      Placed s l (h - 1) (2 * i) ∧ Placed s r (h - 1) (2 * i + 1)

private theorem extend_range {rs ss : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside rs s t) (inc : ∀ x ∈ rs, ∃ y ∈ ss, y.1 ≤ x.1 ∧ x.2 ≤ y.2) :
    MemEqOutside ss s t := by
  intro p out
  apply h
  intro x hx
  obtain ⟨y, hy, a, b⟩ := inc x hx
  have := out y hy
  omega

private theorem eqr_trans {s t u : MachineState} {a b : Nat}
    (h1 : Eqr s t a b) (h2 : Eqr t u a b) : Eqr s u a b :=
  fun p lo hi => (h2 p lo hi).trans (h1 p lo hi)

private theorem Slot.trans {s t u : MachineState} {i : Nat}
    (h1 : Slot s t i) (h2 : Slot t u i) : Slot s u i :=
  ⟨eqr_trans h1.1 h2.1, eqr_trans h1.2 h2.2⟩

private theorem Slot.index {s t : MachineState} {i j : Nat}
    (h : Slot s t i) (idx : Index s i j) : Index t i j :=
  (h.1 _ (by omega) (by omega)).trans idx

private theorem Written.move {s t : MachineState} {i j h : Nat} {v m : Node}
    (w : Written s i j h v m) (sl : Slot s t i) : Written t i j h v m := by
  obtain ⟨⟨l, r, hi⟩, ix, md⟩ := w
  have c8 : W (cell i) + 8#64 = W (cell i + 8) := ad8 _ 8
  have c16 : W (cell i) + 16#64 = W (cell i + 16) := ad8 _ 16
  have m8 : W (midCell i) + 8#64 = W (midCell i + 8) := ad8 _ 8
  have m16 : W (midCell i) + 16#64 = W (midCell i + 16) := ad8 _ 16
  refine ⟨⟨(sl.1 _ le_rfl (by omega)).trans l, ?_, ?_⟩,
    (sl.1 _ (by omega) (by omega)).trans ix, fun hh => ?_⟩
  · rw [c8]; rw [c8] at r; exact (sl.1 _ (by omega) (by omega)).trans r
  · rw [c16]; rw [c16] at hi; exact (sl.1 _ (by omega) (by omega)).trans hi
  · obtain ⟨ml, mr, mh⟩ := md hh
    refine ⟨(sl.2 _ le_rfl (by omega)).trans ml, ?_, ?_⟩
    · rw [m8]; rw [m8] at mr; exact (sl.2 _ (by omega) (by omega)).trans mr
    · rw [m16]; rw [m16] at mh; exact (sl.2 _ (by omega) (by omega)).trans mh

private theorem Placed.move {s t : MachineState} {x : VT} {h i : Nat}
    (a : Placed s x h i) (m : ∀ j, j < 1024 → Sub i j → Slot s t j) : Placed t x h i := by
  induction x generalizing h i with
  | low => exact ⟨a.1, a.2.1, a.2.2.move (m i a.1 (Sub.reflZ _))⟩
  | up _ _ _ _ hl hr =>
    obtain ⟨b, ⟨j, w⟩, l, r⟩ := a
    exact ⟨b, ⟨j, w.move (m i b (Sub.reflZ _))⟩,
      hl l fun k hk g => m k hk (g.upZ (e := 0) (by decide)),
      hr r fun k hk g => m k hk (g.upZ (e := 1) (by decide))⟩

private theorem Placed.output {s : MachineState} {x : VT} {h i : Nat}
    (a : Placed s x h i) : VTAt s 0x60000 x i ∧ MidAt s x h i := by
  have base (k : Nat) : (0x60000 : Word) + BitVec.ofNat 64 (32 * k) = W (cell k) := ad8 _ _
  induction x generalizing h i with
  | low v n m =>
    obtain ⟨_, rfl, w⟩ := a
    rw [VTAt, MidAt, base, show (0x60000 : Word) + BitVec.ofNat 64 (32 * i + 24) = W (cell i + 24) by
      unfold cell W; rw [Nat.add_assoc]; exact ad8 _ _]
    exact ⟨⟨w.node, w.idx⟩, w.mid (by decide)⟩
  | up v l r m hl hr =>
    obtain ⟨_, ⟨j, w⟩, pl, pr⟩ := a
    rw [VTAt, MidAt, base]
    exact ⟨⟨w.node, (hl pl).1, (hr pr).1⟩, ⟨w.mid, (hl pl).2, (hr pr).2⟩⟩

private theorem Frame.same {u i : Nat} {s t : MachineState} (m : ∀ p, t.getMem p = s.getMem p) :
    Frame u i s t :=
  ⟨fun p _ => m p, fun _ _ _ => m _, fun _ _ _ => m _,
    fun _ _ _ => ⟨fun _ _ _ => m _, fun _ _ _ => m _⟩, fun _ _ _ _ _ _ _ => m _⟩

private theorem Frame.trans {u i : Nat} {s t v : MachineState}
    (a : Frame u i s t) (b : Frame u i t v) : Frame u i s v :=
  ⟨a.mem.trans b.mem, eqr_trans a.desc b.desc, eqr_trans a.aux b.aux,
    fun j h g => (a.heap j h g).trans (b.heap j h g),
    fun j l h g => eqr_trans (a.slab j l h g) (b.slab j l h g)⟩

private theorem Frame.up {u i e : Nat} {s t : MachineState}
    (a : Frame u (2 * i + e) s t) (he : e < 2) : Frame u i s t :=
  ⟨a.mem, a.desc, a.aux,
    fun j h g => a.heap j h fun x => g (x.upZ he),
    fun j l h g => a.slab j l h fun x => g (x.upZ he)⟩

private theorem plan_room {u i : Nat} (hu : 4 ≤ u) (hv : u ≤ 6) (il : 2 ≤ i) (ih : i < 2 ^ (u + 4)) :
    (plan u).entry i % 8 = 0 ∧ 0x700000 ≤ (plan u).entry i ∧
    (plan u).entry i + 24 * (plan u).capacity i ≤ 0x9e0000 ∧
    (plan u).capacity i ≤ 10260 ∧ (u < i.log2 → (plan u).capacity i ≤ 32) := by
  obtain ⟨hd, hz, eq⟩ := Guard.Grid.index (by omega : 1 ≤ i) ih
  have nz : i.log2 ≠ 0 := by
    have := Nat.lt_log2_self (n := i)
    intro h0; rw [h0] at this; omega
  have r := Guard.Grid.room hu hv hd hz
  have sz := Guard.Grid.sizes hu hv hd
  have al := Guard.Grid.at_level u hz
  rw [eq] at al
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [al.1]; exact r.1
  · rw [al.1]; exact r.2.1
  · rw [al.1, al.2.2.1]; exact r.2.2.2.2.2.2.1 nz
  · rw [al.2.2.1]; exact sz.2.2.1 nz
  · intro h; rw [al.2.2.1]; exact sz.2.2.2.1 h

private theorem Frame.of_row {u i : Nat} {s t : MachineState}
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 2 ≤ i) (ih : i < 2 ^ (u + 4))
    (m : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
      ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s t) :
    Frame u i s t ∧ Other u i s t := by
  have bound := (Guard.Grid.width hu hv).1
  obtain ⟨_, lo, hi, _, _⟩ := plan_room hu hv il ih
  refine ⟨⟨extend_range m ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [twinWrites, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil,
      false_implies, implies_true, and_true, false_and, exists_false, or_false, cell, midCell]
    omega
  · intro p a b
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell, midCell]; omega
  · intro p a b
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell, midCell]; omega
  · intro j hj g
    have ne : i ≠ j := fun eq => g (eq ▸ Sub.reflZ _)
    constructor
    · intro p a b
      unfold cell at a b
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell, midCell]; omega
    · intro p a b
      unfold midCell at a b
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell, midCell]; omega
  all_goals
    intro j jl jh g p a b
    obtain ⟨_, jlo, jhi, _, _⟩ := plan_room hu hv jl jh
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cell, midCell]
    rcases lt_or_gt_of_ne ne with lt | gt
    · have sep := Route.entry_order (u := u) il lt
      omega
    · have sep := Route.entry_order (u := u) jl gt
      omega

private theorem Frame.addRefs {u i : Nat} {s t v : MachineState}
    (a : Frame u i s t) (other : Other u i s t)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 2 ≤ i) (ih : 2 * i + 1 < 2 ^ (u + 4))
    (m : MemEqOutside [(cell (2 * i) + 24, cell (2 * i) + 32), (cell (2 * i + 1) + 24, cell (2 * i + 1) + 32)] t v) :
    Frame u i s v ∧ Other u i s v := by
  have bound := (Guard.Grid.width hu hv).1
  refine ⟨a.trans ⟨extend_range m ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    refine ⟨(0x50000, 0x78000), by simp [twinWrites], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> unfold cell <;> dsimp <;> omega
  · intro p lo hi; apply m; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [cell]; omega
  · intro p lo hi; apply m; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [cell]; omega
  · intro j hj g
    have nl : j ≠ 2 * i := fun eq => g (eq.symm ▸ (Sub.reflZ (2 * i)).upZ (e := 0) (by decide))
    have nr : j ≠ 2 * i + 1 := fun eq => g (eq.symm ▸ (Sub.reflZ (2 * i + 1)).upZ (e := 1) (by decide))
    constructor
    · intro p lo hi
      unfold cell at lo hi
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell]; omega
    · intro p lo hi
      unfold midCell at lo hi
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell]; omega
  all_goals
    intro j jl jh g p lo hi
    try refine Eq.trans ?_ (other j jl jh g p lo hi)
    obtain ⟨_, jlo, jhi, _, _⟩ := plan_room hu hv jl jh
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]; omega

private theorem bv_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a).ult (W b) = true ↔ a < b := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, W, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

private theorem bv_geu_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(W a).ult (W b)) = true ↔ b ≤ a := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, bv_ult_iff ha hb]
  omega

private theorem saved_move_slab {s t : MachineState} {eb : Nat} {tip : Bool} {es : List PEnt}
    (h : Saved s eb tip es) (eq : Eqr s t eb (eb + 24 * es.length)) : Saved t eb tip es := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have len : (es.mapIdx (record tip)).length = es.length := by simp
    rw [len] at hk
    have e := h.1 k (by simpa using hk)
    refine ⟨⟨(eq _ (by omega) (by omega)).trans e.1.1,
      (eq _ (by omega) (by omega)).trans e.1.2.1, e.1.2.2⟩, ?_, e.2.2⟩
    unfold Sr.lw at *
    rw [eq _ (by omega) (by omega)]
    exact e.2.1
  · have len : (es.mapIdx (record tip)).length = es.length := by simp
    rw [len] at hk
    have e := h.2 k (by simpa using hk)
    unfold fld Sr.lw at *
    rw [eq _ (by omega) (by omega)]
    exact e

private theorem bank_move_slab {s t : MachineState} {eb i : Nat} {tip : Bool} {es : List PEnt}
    (h : Bank s eb i tip es) (hi : i < 1024) (hn : es.length ≤ 32)
    (eq : Eqr s t eb (eb + 24 * es.length)) (aux : Eqr s t 0xa40000 0xb40000) :
    Bank t eb i tip es := by
  refine ⟨saved_move_slab h.data (by simpa using eq), fun k hk => ?_⟩
  refine (h.aux k hk).keep hi (by omega) fun q lo hi' => ?_
  have eqq := aux q.toNat lo hi'
  rwa [BitVec.ofNat_toNat] at eqq

private theorem bank_of_mem_eq {s t : MachineState} {eb i : Nat} {tip : Bool} {es : List PEnt}
    (h : Bank s eb i tip es) (m : ∀ a, t.getMem a = s.getMem a) : Bank t eb i tip es := by
  refine ⟨saved_move_slab h.data (fun _ _ _ => m _), fun k hk => ?_⟩
  obtain ⟨b', m'⟩ := h.aux k hk
  exact ⟨(m _).trans b', ⟨(m _).trans m'.1, (m _).trans m'.2.1, (m _).trans m'.2.2⟩⟩

private theorem bv_shl1 (i : Nat) : W i <<< (1 : Nat) = W (2 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl

private theorem bv_shl5 (i : Nat) : W i <<< (5 : Nat) = W (32 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl

private theorem bv_shl6 (i : Nat) : W i <<< (6 : Nat) = W (64 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl

private theorem bv_shl10 (i : Nat) : W i <<< (10 : Nat) = W (1024 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl


private theorem step_init {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = 0x38cc)
    {x y : Nat} (xl : s.getReg .x24 = W (x + 1)) (xr : s.getReg .x25 = W (y + 1)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pcT 5 ∧ At t 2 ∧ Index t 2 x ∧ Index t 3 y ∧
      MemEqOutside [(0x60040, 0x60080)] s t := by
  have run := symRun_sound binit (hc.subF 0 5 (by decide)) s pc (by
    simp only [Result.obligs, binit.res, Oblig.all])
  refine ⟨_, run, rfl, ⟨rfl, rfl, rfl⟩, xl, xr, ?_⟩
  intro p hp
  have le : p.toNat < 0x60040 ∨ 0x60080 ≤ p.toNat := hp _ (List.mem_cons_self ..)
  have a : p ≠ 0x60058#64 := by rintro rfl; revert le; decide
  have b : p ≠ 0x60078#64 := by rintro rfl; revert le; decide
  simp only [Result.toState, SymState.toState_getMem, binit.res, memEval, Addr.eval, E.eval]
  change (if p = 0x60078#64 then _ else if p = 0x60058#64 then _ else _) = _
  rw [if_neg b, if_neg a]

private theorem step_visitA {im : Image} {s : MachineState} {i : Nat}
    (hc : Code im) (pc : s.pc = pcT 5) (a : At s i) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pcT 9 ∧ RegsPreserved [.x9, .x20] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x20 = W (cell i) := by
  refine ⟨_, symRun_sound bvisitA (hc.subF 5 4 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change (s.getReg .x8 <<< (6 : Nat)) + s.getReg .x18 = W (stateAddr i)
    rw [a.id, a.table, bv_shl6, BitVec.add_comm]; exact ad8 0x40000 (64 * i)
  · change (s.getReg .x8 <<< (5 : Nat)) + s.getReg .x19 = W (cell i)
    rw [a.id, a.heap, bv_shl5, BitVec.add_comm]; exact ad8 0x60000 (32 * i)

private theorem step_visitB {im : Image} {s : MachineState} {i eb n h : Nat}
    (hc : Code im) (pc : s.pc = pcT 9) (hi : i < 1024)
    (row : s.getReg .x9 = W (stateAddr i))
    (cnt : countAt s (stateAddr i) = n)
    (addr : (extractWord32 (s.getMem (W (stateAddr i + 8))) 0).toNat = eb)
    (ht : s.getMem (W (stateAddr i + 40)) = W h) (hh : h < 16) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if h ≤ 2 then 0x3924#64 else pcT 14) ∧
      RegsPreserved [.x5, .x21, .x22, .x25] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      t.getReg .x21 = W eb ∧ t.getReg .x22 = W h ∧ t.getReg .x25 = W n := by
  have run := symRun_sound bvisitB (hc.subF 9 5 (by decide)) s pc (by
    simp only [Result.obligs, bvisitB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, row, W, stateAddr,
      accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have hlt : (W h).ult 3#64 = true ↔ h ≤ 2 := by
    change (W h).ult (W 3) = true ↔ h ≤ 2
    rw [bv_ult_iff (by omega) (by decide)]
    omega
  refine ⟨_, run, ?_, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, bvisitB.res, E.eval, BinOp.eval, CmpOp.eval, row,
      show W (stateAddr i) + 40#64 = W (stateAddr i + 40) from ad8 _ 40, ht]
    by_cases hle : h ≤ 2
    · rw [if_pos (hlt.mpr hle), if_pos hle]
    · rw [if_neg (mt hlt.mp hle), if_neg hle]; rfl
  · simp only [Result.toState_getReg, bvisitB.res, RegFile.get, E.eval, BinOp.eval, row,
      show W (stateAddr i) + 8#64 = W (stateAddr i + 8) from ad8 _ 8]
    rw [← addr, W]; apply BitVec.eq_of_toNat_eq; simp [UnOp.eval, LoadKind.fromWord]
  · simp only [Result.toState_getReg, bvisitB.res, RegFile.get, E.eval, BinOp.eval, row,
      show W (stateAddr i) + 40#64 = W (stateAddr i + 40) from ad8 _ 40, ht]
  · simp only [Result.toState_getReg, bvisitB.res, RegFile.get, E.eval, BinOp.eval, row,
      show W (stateAddr i) + 24#64 = W (stateAddr i + 24) from ad8 _ 24]
    rw [← cnt, countAt, W]; apply BitVec.eq_of_toNat_eq; simp [UnOp.eval, LoadKind.fromWord]

private theorem step_visit {im : Image} {s : MachineState} {i eb n h : Nat}
    (hc : Code im) (pc : s.pc = pcT 5) (a : At s i) (hi : i < 1024)
    (cnt : countAt s (stateAddr i) = n)
    (addr : (extractWord32 (s.getMem (W (stateAddr i + 8))) 0).toNat = eb)
    (ht : s.getMem (W (stateAddr i + 40)) = W h) (hh : h < 16) :
    ∃ t, Steps im s (if h ≤ 2 then 10 else 9) (if h ≤ 2 then 10 else 9) t ∧
      t.pc = (if h ≤ 2 then pcT 52 else pcT 14) ∧
      At t i ∧ t.getReg .x9 = W (stateAddr i) ∧ t.getReg .x20 = W (cell i) ∧
      t.getReg .x21 = W eb ∧ t.getReg .x22 = W h ∧ t.getReg .x25 = W n ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u, r1, p1, g1, m1, r9, r20⟩ := step_visitA hc pc a
  obtain ⟨t, r2, p2, g2, m2, r21, r22, r25⟩ := step_visitB (eb := eb) (n := n) hc p1 hi r9
    (by unfold countAt; rw [m1]; exact cnt) (by rw [m1]; exact addr) (by rw [m1]; exact ht) hh
  have at' : At t i := ⟨(g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans a.id),
     (g2 .x18 (by decide)).trans ((g1 .x18 (by decide)).trans a.table),
     (g2 .x19 (by decide)).trans ((g1 .x19 (by decide)).trans a.heap)⟩
  by_cases hle : h ≤ 2
  · rw [if_pos hle] at p2
    have tr := symRun_sound btrB (CodeAt.sub hc.tramps 1 1 (by decide)) t p2 trivial
    have gt (r : Reg) : (btrB.res.toState t).getReg r = t.getReg r :=
      SymState.regsPreserved (clob := []) rfl t _ r (by simp)
    rw [if_pos hle, if_pos hle]
    exact ⟨_, (r1.trans r2).trans tr, rfl,
      ⟨(gt .x8).trans at'.id, (gt .x18).trans at'.table, (gt .x19).trans at'.heap⟩,
      (gt .x9).trans ((g2 .x9 (by decide)).trans r9), (gt .x20).trans ((g2 .x20 (by decide)).trans r20),
      (gt .x21).trans r21, (gt .x22).trans r22, (gt .x25).trans r25,
      fun p => (m2 p).trans (m1 p)⟩
  · rw [if_neg hle] at p2
    rw [if_neg hle, if_neg hle]
    exact ⟨t, r1.trans r2, p2, at',
      (g2 .x9 (by decide)).trans r9, (g2 .x20 (by decide)).trans r20, r21, r22, r25,
      fun p => (m2 p).trans (m1 p)⟩

private theorem step_usort {im : Image} {s : MachineState} {eb : Nat}
    (hc : Code im) (pc : s.pc = pcT 14) (r21 : s.getReg .x21 = W eb) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = 0x3500 ∧
      RegsPreserved [.x1, .x10, .x11, .x13, .x17] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      t.getReg .x1 = pcT 19 ∧ t.getReg .x10 = 0xeda000 ∧ t.getReg .x11 = 0xef2000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 := by
  refine ⟨_, symRun_sound busort (hc.subF 14 5 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Result.toState_getReg, busort.res, RegFile.get, E.eval, r21]

private theorem step_utest {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = pcT 19) :
    ∃ t, Steps im s (if s.getReg .x17 = 0 then 1 else 2) (if s.getReg .x17 = 0 then 1 else 2) t ∧
      t.pc = (if s.getReg .x17 = 0 then pcJ else pcT 51) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ p, t.getMem p = s.getMem p := by
  have run := symRun_sound butest (hc.subF 19 1 (by decide)) s pc trivial
  have g (r : Reg) : (butest.res.toState s).getReg r = s.getReg r :=
    SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have ppc : (butest.res.toState s).pc = (if s.getReg .x17 = 0 then pcJ else 0x3928#64) := by
    simp [Result.toState_pc, butest.res, E.eval, CmpOp.eval, pcT, pcJ]
  by_cases hz : s.getReg .x17 = 0
  · rw [if_pos hz] at ppc
    rw [if_pos hz, if_pos hz]
    exact ⟨_, run, ppc, g, fun _ => rfl⟩
  · rw [if_neg hz] at ppc
    have tr := symRun_sound btrC (CodeAt.sub hc.tramps 2 1 (by decide)) _ ppc trivial
    rw [if_neg hz, if_neg hz]
    exact ⟨_, run.trans tr, rfl,
      fun r => (SymState.regsPreserved (clob := []) rfl _ _ r (by simp)).trans (g r), fun _ => rfl⟩

private theorem step_fail {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = pcT 51) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x3000 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ p, t.getMem p = s.getMem p :=
  ⟨_, symRun_sound bfail (hc.subM 51 1 (by decide)) s pc trivial, rfl,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), fun _ => rfl⟩

private theorem step_uindex {im : Image} {s : MachineState} {i j eb : Nat}
    (hc : Code im) (pc0 : s.pc = pcJ) (hi : i < 1024)
    (p0 : s.getReg .x20 = W (cell i)) (b0 : s.getReg .x21 = W eb) (sel0 : Index s i j) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pcT 26 ∧ RegsPreserved [.x6, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = W j ∧ t.getReg .x7 = W (eb + 24 * j) := by
  have jmp := symRun_sound bujump (CodeAt.sub hc.front 20 1 (by decide)) s pc0 trivial
  let s1 := bujump.res.toState s
  have g0 (r : Reg) : s1.getReg r = s.getReg r := SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m0 (a : Word) : s1.getMem a = s.getMem a := rfl
  have p : s1.getReg .x20 = W (cell i) := (g0 .x20).trans p0
  have b : s1.getReg .x21 = W eb := (g0 .x21).trans b0
  have sel : Index s1 i j := by unfold Index; rw [m0]; exact sel0
  have run := symRun_sound buindex (hc.subM 20 6 (by decide)) s1 rfl (by
    simp only [Result.obligs, buindex.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, p, W,
      bv_ofNat_add (cell i) 24]
    exact ok (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  have read : s1.getMem (s1.getReg .x20 + 24#64) = W (j + 1) := by
    rw [p, W, bv_ofNat_add (cell i) 24]; exact sel
  have keep : RegsPreserved [.x6, .x7] s (buindex.res.toState s1) := fun r hr =>
    (SymState.regsPreserved rfl s1 _ r hr).trans (g0 r)
  refine ⟨_, jmp.trans run, rfl, keep, fun a => (rfl : _ = s1.getMem a).trans (m0 a), ?_, ?_⟩
  · change s1.getMem (s1.getReg .x20 + 24#64) + 18446744073709551615#64 = _
    rw [read]; exact ofN_dec
  · simp only [Result.toState_getReg, buindex.res, RegFile.get, E.eval, BinOp.eval, read, W, ofN_dec, b]
    change (W j <<< 1 + W (j + 1) + 18446744073709551615#64) <<< 3 + W eb = _
    rw [BitVec.add_assoc (W j <<< 1), ofN_dec, t24, BitVec.add_comm, bv_ofNat_add]

private theorem step_uvalue {im : Image} {s : MachineState} {j eb : Nat}
    (hc : Code im) (pc : s.pc = pcT 26)
    (ptr : s.getReg .x7 = W (eb + 24 * j)) (al : eb % 8 = 0) (bound : eb + 24 * (j + 1) ≤ MEMORY_BYTES)
    {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pcT 32 ∧ RegsPreserved [.x13, .x14, .x15, .x16] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = nodeLo0 e.v ∧ t.getReg .x14 = nodeLo1 e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have run := symRun_sound buvalue (hc.subM 26 6 (by decide)) s pc (by
    simp only [Result.obligs, buvalue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr, W,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨⟨lo, hi, _⟩, bits, bl, br⟩ := rec'
  unfold Sr.lw at bits
  refine ⟨_, run, rfl, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Result.toState_getReg, buvalue.res, RegFile.get, E.eval, BinOp.eval, ptr, W,
      bv_ofNat_add (eb + 24 * j) 8, bv_ofNat_add (eb + 24 * j) 16]
  · exact lo
  · exact hi
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval, LoadKind.fromWord, extractWord32, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega

private theorem step_uwrite {im : Image} {s : MachineState} {i j h : Nat}
    (hc : Code im) (pc : s.pc = pcT 32) (hi : i < 1024)
    (p : s.getReg .x20 = W (cell i)) (ix : s.getReg .x6 = W j) {v m : Node}
    (l : s.getReg .x13 = nodeLo0 v) (r : s.getReg .x14 = nodeLo1 v) (z : nodeHiBit v = 0)
    (hh : 3 ≤ h) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pcT 36 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(cell i, cell i + 32)] s t ∧ Written t i j h v m := by
  have run := symRun_sound buwrite (hc.subM 32 4 (by decide)) s pc (by
    simp only [Result.obligs, buwrite.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, p, W, cell,
      accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let t := buwrite.res.toState s
  have mem (q : Word) : t.getMem q =
      if q = W (cell i + 24) then W j else if q = W (cell i + 16) then 0
      else if q = W (cell i + 8) then nodeLo1 v else if q = W (cell i) then nodeLo0 v
      else s.getMem q := by
    simp only [t, Result.toState, SymState.toState_getMem, buwrite.res, memEval, Addr.eval, E.eval,
      p, ix, l, r, W, BitVec.add_zero, bv_ofNat_add (cell i) 8, bv_ofNat_add (cell i) 16, bv_ofNat_add (cell i) 24]
    rfl
  have ne (x y : Nat) (hxy : x ≠ y) (hx : x ≤ 24) (hy : y ≤ 24) :
      W (cell i + x) ≠ W (cell i + y) := by
    intro eq
    rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    unfold cell at eq; omega
  refine ⟨t, run, rfl, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), ?_,
    ⟨⟨?_, ?_, ?_⟩, by rw [mem, if_pos rfl], fun hle => by omega⟩⟩
  · intro q hq
    have hq' : q.toNat < cell i ∨ cell i + 32 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 24) : q ≠ W (cell i + x) := by
      intro eq; rw [eq, W, bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hq'; omega
    rw [mem, if_neg (miss 24 (by decide)), if_neg (miss 16 (by decide)), if_neg (miss 8 (by decide)),
      if_neg (show q ≠ W (cell i) from miss 0 (by decide))]
  · have ne0 (x : Nat) (hx : x ≠ 0) (hy : x ≤ 24) : W (cell i) ≠ W (cell i + x) :=
      ne 0 x (Ne.symm hx) (by decide) hy
    rw [mem, if_neg (ne0 24 (by decide) (by decide)), if_neg (ne0 16 (by decide) (by decide)),
      if_neg (ne0 8 (by decide) (by decide)), if_pos rfl]
  · rw [show W (cell i) + 8#64 = W (cell i + 8) from ad8 _ _, mem,
      if_neg (ne 8 24 (by decide) (by decide) (by decide)),
      if_neg (ne 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
  · rw [show W (cell i) + 16#64 = W (cell i + 16) from ad8 _ _, mem,
      if_neg (ne 16 24 (by decide) (by decide) (by decide)), if_pos rfl, z]; rfl

private theorem step_descend {im : Image} {s : MachineState} {i l r : Nat}
    (hc : Code im) (pc : s.pc = pcT 36) (a : At s i) (hi : i < 512)
    (x : s.getReg .x15 = W (l + 1)) (y : s.getReg .x16 = W (r + 1)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pcT 5 ∧ At t (2 * i) ∧
      MemEqOutside [(cell (2 * i) + 24, cell (2 * i) + 32), (cell (2 * i + 1) + 24, cell (2 * i + 1) + 32)] s t ∧
      Index t (2 * i) l ∧ Index t (2 * i + 1) r := by
  have pre := symRun_sound bdescend (hc.subM 36 3 (by decide)) s pc trivial
  let u := bdescend.res.toState s
  have addr : u.getReg .x7 = W (cell (2 * i)) := by
    change (s.getReg .x8 <<< (1 : Nat)) <<< (5 : Nat) + s.getReg .x19 = _
    rw [a.id, a.heap, bv_shl1, bv_shl5, BitVec.add_comm]; exact ad8 0x60000 (32 * (2 * i))
  have run := symRun_sound brefs (hc.subM 39 3 (by decide)) u rfl (by
    simp only [Result.obligs, brefs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, addr, W, cell,
      accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let t := brefs.res.toState u
  have mem (q : Word) : t.getMem q =
      if q = W (cell (2 * i + 1) + 24) then W (r + 1)
      else if q = W (cell (2 * i) + 24) then W (l + 1) else s.getMem q := by
    have eq : cell (2 * i + 1) + 24 = cell (2 * i) + 56 := by unfold cell; omega
    simp only [t, Result.toState, SymState.toState_getMem, brefs.res, memEval, Addr.eval, E.eval,
      addr, W, bv_ofNat_add (cell (2 * i)) 24, bv_ofNat_add (cell (2 * i)) 56, eq]
    unfold W at x y
    rw [← x, ← y]; rfl
  refine ⟨t, pre.trans run, rfl, ⟨?_, a.table, a.heap⟩, ?_, ?_, ?_⟩
  · change s.getReg .x8 <<< (1 : Nat) = _
    rw [a.id, bv_shl1]
  · intro p hp
    have miss (k : Nat) (hk : k = 2 * i ∨ k = 2 * i + 1) : p ≠ W (cell k + 24) := by
      have far : p.toNat < cell k + 24 ∨ cell k + 32 ≤ p.toNat :=
        hp (cell k + 24, cell k + 32) (by rcases hk with rfl | rfl <;> simp)
      rintro rfl
      rw [W, bv_ofNat_toNat_of_lt (by unfold cell; omega)] at far; omega
    rw [mem, if_neg (miss _ (Or.inr rfl)), if_neg (miss _ (Or.inl rfl))]
  · rw [Index, mem, if_neg, if_pos rfl]
    intro eq; simp only [W, ← BitVec.toNat_inj, BitVec.toNat_ofNat, cell] at eq; omega
  · rw [Index, mem, if_pos rfl]

private theorem step_back {im : Image} {s : MachineState} {i b : Nat}
    (hc : Code im) (pc : s.pc = pcT 42) (hb : b < 2)
    (lo : 1 ≤ i) (hi : i < 512) (a : At s (2 * i + b)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if b = 0 then pcT 5 else pcT 42) ∧
      At t (if b = 0 then 2 * i + 1 else i) ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_sound bdone (hc.subM 42 2 (by decide)) s pc trivial
  let u := bdone.res.toState s
  have ne : W (2 * i + b) ≠ 1#64 := by
    intro eq; rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat] at eq; change _ = 1 at eq; omega
  have pu : u.pc = pcT 44 := by
    simp [u, Result.toState_pc, bdone.res, E.eval, CmpOp.eval, a.id, ne, pcT]
  have q := symRun_sound bparity (hc.subM 44 2 (by decide)) u pu trivial
  let v := bparity.res.toState u
  have low : u.getReg .x8 &&& 1#64 = W b := by
    change s.getReg .x8 &&& 1#64 = W b
    rw [a.id, show 1#64 = BitVec.ofNat 64 (2 ^ 1 - 1) by rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]
    omega
  have pv : v.pc = if b = 0 then pcT 46 else pcT 48 := by
    simp only [v, Result.toState_pc, bparity.res, E.eval, CmpOp.eval, BinOp.eval, low, pcT]
    interval_cases b <;> decide
  interval_cases b
  · refine ⟨_, (p.trans q).trans (symRun_sound bright (hc.subM 46 2 (by decide)) v pv trivial),
      rfl, ⟨?_, a.table, a.heap⟩, fun _ => rfl⟩
    change s.getReg .x8 + 1#64 = W (2 * i + 1)
    rw [a.id]; exact ad8 _ _
  · refine ⟨_, (p.trans q).trans (symRun_sound bup (hc.subM 48 2 (by decide)) v pv trivial),
      rfl, ⟨?_, a.table, a.heap⟩, fun _ => rfl⟩
    change s.getReg .x8 >>> 1 = W i
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W, Nat.shiftRight_eq_div_pow]; omega

private theorem step_win {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = pcT 42)
    (a : At s 1) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2f58 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_sound bdone (hc.subM 42 2 (by decide)) s pc trivial
  have pu : (bdone.res.toState s).pc = pcT 50 := by
    simp only [Result.toState_pc, bdone.res, E.eval, CmpOp.eval, a.id, pcT]; decide
  exact ⟨_, p.trans (symRun_sound bwin (hc.subM 50 1 (by decide)) _ pu trivial), rfl, fun _ => rfl⟩


private theorem step_gsetup {im : Image} {s : MachineState} {i eb n : Nat}
    (hc : Code im) (pc : s.pc = pcT 52)
    (r8 : s.getReg .x8 = W i) (r21 : s.getReg .x21 = W eb) (r25 : s.getReg .x25 = W n) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pcT 60 ∧
      RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = W (eb + 24 * n) ∧ t.getReg .x11 = W (eb + 24 * 0) ∧
      t.getReg .x12 = W (Guard.slot i 0) := by
  refine ⟨_, symRun_sound bgsetup (hc.subM 52 8 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, bgsetup.res, RegFile.get, E.eval, BinOp.eval, r25, r21, W]
    change (W n <<< 1 + W n) <<< 3 + W eb = _
    rw [t24, BitVec.add_comm, bv_ofNat_add]
  · simp only [Result.toState_getReg, bgsetup.res, RegFile.get, E.eval, r21, Nat.mul_zero, Nat.add_zero]
  · simp only [Result.toState_getReg, bgsetup.res, RegFile.get, E.eval, BinOp.eval, r8]
    rw [show (10#64 : Word).toNat % 64 = 10 from rfl, bv_shl10, BitVec.add_comm,
      show Guard.slot i 0 = 0xa40000 + 1024 * i by unfold Guard.slot; omega]
    exact ad8 0xa40000 (1024 * i)

private theorem step_outerT {im : Image} {s : MachineState} {a b : Nat}
    (hc : Code im) (pc : s.pc = pcT 60) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (r11 : s.getReg .x11 = W a) (r10 : s.getReg .x10 = W b) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if b ≤ a then pcT 79 else pcT 61) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  refine ⟨_, symRun_sound bouterT (hc.subM 60 1 (by decide)) s pc trivial, ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), fun _ => rfl⟩
  simp only [Result.toState_pc, bouterT.res, E.eval, CmpOp.eval, r10, r11, pcT]
  by_cases hle : b ≤ a
  · rw [if_pos ((bv_geu_iff ha hb).mpr hle), if_pos hle]; rfl
  · rw [if_neg (mt (bv_geu_iff ha hb).mp hle), if_neg hle]; rfl

private theorem step_outerB {im : Image} {s : MachineState} {eb i p : Nat}
    (hc : Code im) (pc : s.pc = pcT 61) (hi : i < 1024) (hp : p < 32)
    (al : eb % 8 = 0) (ebHi : eb + 24 * (p + 1) ≤ 0x9e0000)
    (r11 : s.getReg .x11 = W (eb + 24 * p)) (r12 : s.getReg .x12 = W (Guard.slot i p)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pcT 66 ∧
      RegsPreserved [.x5, .x6, .x7, .x13, .x14] s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x5 = s.getMem (W (eb + 24 * p)) ∧
      t.getReg .x6 = s.getMem (W (eb + 24 * p + 8)) ∧
      t.getReg .x7 = s.getMem (W (Guard.slot i p + 24)) ∧
      t.getReg .x13 = W (eb + 24 * (p + 1)) ∧ t.getReg .x14 = W (Guard.slot i (p + 1)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have slR := Guard.slot_room hi hp
  refine ⟨_, symRun_sound bouterB (hc.subM 61 5 (by decide)) s pc (by
    simp only [Result.obligs, bouterB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r11, r12, W,
      BitVec.add_zero, accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega), rfl, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, bouterB.res, RegFile.get, E.eval, r11]
  · simp only [Result.toState_getReg, bouterB.res, RegFile.get, E.eval, BinOp.eval, r11,
      show W (eb + 24 * p) + 8#64 = W (eb + 24 * p + 8) from ad8 _ 8]
  · simp only [Result.toState_getReg, bouterB.res, RegFile.get, E.eval, BinOp.eval, r12,
      show W (Guard.slot i p) + 24#64 = W (Guard.slot i p + 24) from ad8 _ 24]
  · change s.getReg .x11 + 24#64 = _
    rw [r11, W, bv_ofNat_add]; congr 1
  · change s.getReg .x12 + 32#64 = _
    rw [r12, W, bv_ofNat_add]; exact congrArg W (by unfold Guard.slot; omega)

private theorem step_innerT {im : Image} {s : MachineState} {a b : Nat}
    (hc : Code im) (pc : s.pc = pcT 66) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (r13 : s.getReg .x13 = W a) (r10 : s.getReg .x10 = W b) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if b ≤ a then pcT 76 else pcT 67) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  refine ⟨_, symRun_sound binnerT (hc.subM 66 1 (by decide)) s pc trivial, ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), fun _ => rfl⟩
  simp only [Result.toState_pc, binnerT.res, E.eval, CmpOp.eval, r10, r13, pcT]
  by_cases hle : b ≤ a
  · rw [if_pos ((bv_geu_iff ha hb).mpr hle), if_pos hle]; rfl
  · rw [if_neg (mt (bv_geu_iff ha hb).mp hle), if_neg hle]; rfl

private theorem step_cmp0 {im : Image} {s : MachineState} {addr : Nat} {v5 : Word}
    (hc : Code im) (pc : s.pc = pcT 67) (al : addr % 8 = 0) (hi : addr + 8 ≤ MEMORY_BYTES)
    (r13 : s.getReg .x13 = W addr) (r5 : s.getReg .x5 = v5) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (W addr) = v5 then pcT 69 else pcT 73) ∧
      RegsPreserved [.x15] s t ∧ ∀ m, t.getMem m = s.getMem m := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨_, symRun_sound bcmp0 (hc.subM 67 2 (by decide)) s pc (by
    simp only [Result.obligs, bcmp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r13, W,
      BitVec.add_zero, accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega), ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, bcmp0.res, E.eval, CmpOp.eval, r13, r5, pcT]
  by_cases h : s.getMem (W addr) = v5
  · rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr h), if_pos h]; rfl
  · rw [if_pos (by rw [bne_iff_ne]; exact h), if_neg h]; rfl

private theorem step_cmp1 {im : Image} {s : MachineState} {addr : Nat} {v6 : Word}
    (hc : Code im) (pc : s.pc = pcT 69) (al : addr % 8 = 0) (hi : addr + 16 ≤ MEMORY_BYTES)
    (r13 : s.getReg .x13 = W addr) (r6 : s.getReg .x6 = v6) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (W (addr + 8)) = v6 then pcT 71 else pcT 73) ∧
      RegsPreserved [.x15] s t ∧ ∀ m, t.getMem m = s.getMem m := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨_, symRun_sound bcmp1 (hc.subM 69 2 (by decide)) s pc (by
    simp only [Result.obligs, bcmp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r13, W,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega), ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, bcmp1.res, E.eval, BinOp.eval, CmpOp.eval, r13, r6,
    show W addr + 8#64 = W (addr + 8) from ad8 _ 8, pcT]
  by_cases h : s.getMem (W (addr + 8)) = v6
  · rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr h), if_pos h]; rfl
  · rw [if_pos (by rw [bne_iff_ne]; exact h), if_neg h]; rfl

private theorem step_cmp2 {im : Image} {s : MachineState} {addr : Nat} {v7 : Word}
    (hc : Code im) (pc : s.pc = pcT 71) (al : addr % 8 = 0) (hi : addr + 32 ≤ MEMORY_BYTES)
    (r14 : s.getReg .x14 = W addr) (r7 : s.getReg .x7 = v7) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (W (addr + 24)) = v7 then pcT 51 else pcT 73) ∧
      RegsPreserved [.x15] s t ∧ ∀ m, t.getMem m = s.getMem m := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨_, symRun_sound bcmp2 (hc.subM 71 2 (by decide)) s pc (by
    simp only [Result.obligs, bcmp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r14, W,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega), ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, bcmp2.res, E.eval, BinOp.eval, CmpOp.eval, r14, r7,
    show W addr + 24#64 = W (addr + 24) from ad8 _ 24, pcT]
  by_cases h : s.getMem (W (addr + 24)) = v7
  · rw [if_pos (by rw [beq_iff_eq]; exact h), if_pos h]; rfl
  · rw [if_neg (by rw [beq_iff_eq]; exact h), if_neg h]; rfl

private theorem step_inext {im : Image} {s : MachineState} {eb i q : Nat}
    (hc : Code im) (pc : s.pc = pcT 73)
    (r13 : s.getReg .x13 = W (eb + 24 * q)) (r14 : s.getReg .x14 = W (Guard.slot i q)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pcT 66 ∧ RegsPreserved [.x13, .x14] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x13 = W (eb + 24 * (q + 1)) ∧ t.getReg .x14 = W (Guard.slot i (q + 1)) := by
  refine ⟨_, symRun_sound binext (hc.subM 73 3 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change s.getReg .x13 + 24#64 = _; rw [r13, W, bv_ofNat_add]; congr 1
  · change s.getReg .x14 + 32#64 = _; rw [r14, W, bv_ofNat_add]; exact congrArg W (by unfold Guard.slot; omega)

private theorem step_onext {im : Image} {s : MachineState} {eb i p : Nat}
    (hc : Code im) (pc : s.pc = pcT 76)
    (r11 : s.getReg .x11 = W (eb + 24 * p)) (r12 : s.getReg .x12 = W (Guard.slot i p)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pcT 60 ∧ RegsPreserved [.x11, .x12] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x11 = W (eb + 24 * (p + 1)) ∧ t.getReg .x12 = W (Guard.slot i (p + 1)) := by
  refine ⟨_, symRun_sound bonext (hc.subM 76 3 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change s.getReg .x11 + 24#64 = _; rw [r11, W, bv_ofNat_add]; congr 1
  · change s.getReg .x12 + 32#64 = _; rw [r12, W, bv_ofNat_add]; exact congrArg W (by unfold Guard.slot; omega)

/-- Yukon R-w2+: word 79 (`ld x6`), the hop, word 80 (`addi x6,x6,-1`) and its hop at 0x57f0, then words 81..84 at
0x2914. -/
private theorem step_gindex {im : Image} {s : MachineState} {i j eb : Nat}
    (hc : Code im) (pc : s.pc = pcT 79) (hi : i < 1024)
    (p20 : s.getReg .x20 = W (cell i)) (p21 : s.getReg .x21 = W eb) (idx : Index s i j) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pcB 4 ∧ RegsPreserved [.x6, .x28] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x6 = W j ∧ t.getReg .x28 = W (eb + 24 * j) := by
  have run1 := symRun_sound bgindex (hc.subM 79 1 (by decide)) s pc (by
    simp only [Result.obligs, bgindex.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, p20, W,
      bv_ofNat_add (cell i) 24]
    exact ok (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  have read : s.getMem (s.getReg .x20 + 24#64) = W (j + 1) := by
    rw [p20, W, bv_ofNat_add (cell i) 24]; exact idx
  let s1 := bgindex.res.toState s
  have g1 : RegsPreserved [.x6, .x28] s s1 := SymState.regsPreserved rfl s _
  have x6a : s1.getReg .x6 = W (j + 1) := by
    change s.getMem (s.getReg .x20 + 24#64) = _
    exact read
  have run2 := symRun_sound bghop hc.hop s1 rfl trivial
  let s2 := bghop.res.toState s1
  have g2 (r : Reg) : s2.getReg r = s1.getReg r := SymState.regsPreserved (clob := []) rfl s1 _ r (by simp)
  have run3 := symRun_sound bgholeA hc.holeA s2 rfl trivial
  let s3 := bgholeA.res.toState s2
  have g3 : RegsPreserved [.x6, .x28] s2 s3 := SymState.regsPreserved rfl s2 _
  have x6c : s3.getReg .x6 = W j := by
    change s2.getReg .x6 + 18446744073709551615#64 = _
    rw [g2, x6a]; exact ofN_dec
  have run4 := symRun_sound bgidx (CodeAt.sub hc.holeB 0 4 (by decide)) s3 rfl trivial
  let s4 := bgidx.res.toState s3
  have g4 : RegsPreserved [.x6, .x28] s3 s4 := SymState.regsPreserved rfl s3 _
  have g4' : RegsPreserved [.x28] s3 s4 := SymState.regsPreserved rfl s3 _
  have r21 : s3.getReg .x21 = W eb :=
    (g3 .x21 (by decide)).trans ((g2 .x21).trans ((g1 .x21 (by decide)).trans p21))
  refine ⟨s4, ((run1.trans run2).trans run3).trans run4, rfl,
    fun r h => (g4 r h).trans ((g3 r h).trans ((g2 r).trans (g1 r h))), fun _ => rfl,
    (g4' .x6 (by decide)).trans x6c, ?_⟩
  simp only [s4, Result.toState_getReg, bgidx.res, RegFile.get, E.eval, BinOp.eval, x6c, r21, W]
  change (W j <<< 1 + W j) <<< 3 + W eb = _
  rw [t24, BitVec.add_comm, bv_ofNat_add]

/-- Yukon R-w2+: words 85..86 and the hop at 0x2924, then words 87..89 and `j 0x2680` at 0x1ec0. -/
private theorem step_grefs {im : Image} {s : MachineState} {i j eb : Nat} {e : PEnt}
    (hc : Code im) (pc : s.pc = pcB 4) (al : eb % 8 = 0) (bound : eb + 24 * (j + 1) ≤ MEMORY_BYTES)
    (p20 : s.getReg .x20 = W (cell i)) (p28 : s.getReg .x28 = W (eb + 24 * j))
    (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x2680 ∧ RegsPreserved [.x10, .x15, .x16] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x10 = W (cell i) ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have run := symRun_sound bgrefs (CodeAt.sub hc.holeB 4 3 (by decide)) s pc (by
    simp only [Result.obligs, bgrefs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, p28, W,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let s1 := bgrefs.res.toState s
  have run2 := symRun_sound bgholeC hc.holeC s1 rfl trivial
  let t := bgholeC.res.toState s1
  have g1 : RegsPreserved [.x10, .x15, .x16] s s1 := SymState.regsPreserved rfl s _
  have g2 : RegsPreserved [.x10, .x15, .x16] s1 t := SymState.regsPreserved rfl s1 _
  have g2' : RegsPreserved [.x10, .x15] s1 t := SymState.regsPreserved rfl s1 _
  obtain ⟨_, bits, bl, br⟩ := rec'
  unfold Sr.lw at bits
  refine ⟨t, run.trans run2, rfl, fun r h => (g2 r h).trans (g1 r h), fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [t, Result.toState_getReg, bgholeC.res, RegFile.get, E.eval, g1 .x20 (by decide), p20]
  · simp only [t, Result.toState_getReg, bgholeC.res, RegFile.get, E.eval, BinOp.eval]
    simp only [s1, Result.toState_getReg, bgrefs.res, RegFile.get, E.eval, BinOp.eval, p28, W,
      bv_ofNat_add (eb + 24 * j) 16]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval, LoadKind.fromWord, extractWord32, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  · rw [g2' .x16 (by decide)]
    simp only [s1, Result.toState_getReg, bgrefs.res, RegFile.get, E.eval, BinOp.eval, p28, W,
      bv_ofNat_add (eb + 24 * j) 16]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval, LoadKind.fromWord, extractWord32, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega

private theorem step_gfin {im : Image} {s : MachineState} {i j ri : Nat}
    (hc : Code im) (pc : s.pc = pcE 0) (hi : i < 1024) (hri : ri < 2 ^ 16)
    (p20 : s.getReg .x20 = W (cell i)) (p6 : s.getReg .x6 = W j) (p16 : s.getReg .x16 = W ri) :
    ∃ t k, k ≤ 3 ∧ Steps im s k k t ∧ t.pc = (if ri = 0 then pcT 42 else pcT 36) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = if q = W (cell i + 24) then W j else s.getMem q := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have st4 := symRun_sound bgfin (hc.subT 0 2 (by decide)) s pc (by
    simp only [Result.obligs, bgfin.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, p20, W, cell,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let s4 := bgfin.res.toState s
  have gs4 (r : Reg) : s4.getReg r = s.getReg r :=
    SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have ms4 (q : Word) : s4.getMem q = if q = W (cell i + 24) then W j else s.getMem q := by
    simp only [s4, Result.toState, SymState.toState_getMem, bgfin.res, memEval, Addr.eval, E.eval,
      p20, p6, W, bv_ofNat_add (cell i) 24]
  have iff0 : (W ri == 0#64) = true ↔ ri = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, W, BitVec.toNat_ofNat, show (0#64 : Word).toNat = 0 from rfl]; omega
  by_cases hz : ri = 0
  · have ps4 : s4.pc = 0x3920 := by
      simp only [s4, Result.toState_pc, bgfin.res, E.eval, CmpOp.eval, p16, pcT, pcE]
      rw [if_pos (iff0.mpr hz)]; rfl
    have st5 := symRun_sound btrA (CodeAt.sub hc.tramps 0 1 (by decide)) s4 ps4 trivial
    exact ⟨_, 3, le_rfl, st4.trans st5, by rw [if_pos hz]; rfl,
      fun r => (SymState.regsPreserved (clob := []) rfl s4 _ r (by simp)).trans (gs4 r),
      fun q => ms4 q⟩
  · have ps4 : s4.pc = pcE 2 := by
      simp only [s4, Result.toState_pc, bgfin.res, E.eval, CmpOp.eval, p16, pcT, pcE]
      rw [if_neg (mt iff0.mp hz)]; rfl
    have st5 := symRun_sound bgdesc (hc.subT 2 1 (by decide)) s4 ps4 trivial
    let s5 := bgdesc.res.toState s4
    exact ⟨s5, 3, le_rfl, st4.trans st5, by rw [if_neg hz]; rfl,
      fun r => (SymState.regsPreserved (clob := []) rfl s4 _ r (by simp)).trans (gs4 r),
      fun q => ms4 q⟩


private theorem nodup_iff_pairs (es : List PEnt) :
    (es.map PEnt.v).Nodup ↔
      ∀ p < es.length, ∀ q < es.length, p < q → (es.getD p default).v ≠ (es.getD q default).v := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h p hp q hq lt eq
    have hp' : p < (es.map PEnt.v).length := by simpa using hp
    have hq' : q < (es.map PEnt.v).length := by simpa using hq
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at eq
    have eq' : (es.map PEnt.v)[p]'hp' = (es.map PEnt.v)[q]'hq' := by simpa using eq
    have hfin := congrArg Fin.val (@h ⟨p, hp'⟩ ⟨q, hq'⟩ eq')
    dsimp only at hfin
    omega
  · intro h ⟨p, hp⟩ ⟨q, hq⟩ eq
    apply Fin.ext
    simp only [List.length_map] at hp hq
    simp only [List.getElem_map] at eq
    have eq' : (es.getD p default).v = (es.getD q default).v := by
      rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]; exact eq
    rcases lt_trichotomy p q with lt | rfl | gt
    · exact absurd eq' (h p hp q hq lt)
    · rfl
    · exact absurd eq'.symm (h q hq p hp gt)

private theorem guard_inner_step {im : Image} {eb i : Nat} {es : List PEnt} {tip : Bool} {p q : Nat}
    {s : MachineState} (hc : Code im) (bank : Bank s eb i tip es)
    (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0) (ebHi : eb + 24 * es.length ≤ 0x9e0000)
    (hp : p < es.length) (hq : q < es.length)
    (pc : s.pc = pcT 66)
    (r10 : s.getReg .x10 = W (eb + 24 * es.length))
    (r13 : s.getReg .x13 = W (eb + 24 * q))
    (r14 : s.getReg .x14 = W (Guard.slot i q))
    (r5 : s.getReg .x5 = s.getMem (W (eb + 24 * p)))
    (r6 : s.getReg .x6 = s.getMem (W (eb + 24 * p + 8)))
    (r7 : s.getReg .x7 = s.getMem (W (Guard.slot i p + 24))) :
    ∃ t k, k ≤ 10 ∧ Steps im s k k t ∧
      RegsPreserved [.x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if (es.getD p default).v = (es.getD q default).v
      then t.pc = 0x3000
      else t.pc = pcT 66 ∧ t.getReg .x13 = W (eb + 24 * (q + 1)) ∧
        t.getReg .x14 = W (Guard.slot i (q + 1)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, stT, ps1, gs1, ms1⟩ := step_innerT hc pc (by omega) (by omega) r13 r10
  rw [if_neg (by omega)] at ps1
  have slR := Guard.slot_room hi (by omega : q < 32)
  have twEq := Guard.twin_iff (bank.entry hp) (bank.entry hq)
  have advance : ∀ {u : MachineState} {c0 : Nat},
      c0 ≤ 7 → Steps im s c0 c0 u → u.pc = pcT 73 →
      RegsPreserved [.x13, .x14, .x15] s u → (∀ a, u.getMem a = s.getMem a) →
      u.getReg .x13 = W (eb + 24 * q) → u.getReg .x14 = W (Guard.slot i q) →
      (es.getD p default).v ≠ (es.getD q default).v →
      ∃ t k, k ≤ 10 ∧ Steps im s k k t ∧
        RegsPreserved [.x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        if (es.getD p default).v = (es.getD q default).v
        then t.pc = 0x3000
        else t.pc = pcT 66 ∧ t.getReg .x13 = W (eb + 24 * (q + 1)) ∧
          t.getReg .x14 = W (Guard.slot i (q + 1)) := by
    intro u c0 hc0 ru pu gu mu ur13 ur14 hne
    obtain ⟨t, stN, pt, gt, mt, tr13, tr14⟩ := step_inext hc pu ur13 ur14
    refine ⟨t, c0 + 3, by omega, ru.trans stN, gu.trans gt (fun _ h => h) (by decide),
      fun a => (mt a).trans (mu a), ?_⟩
    rw [if_neg hne]
    exact ⟨pt, tr13, tr14⟩
  obtain ⟨s2, st0, ps2, g12, ms2⟩ :=
    step_cmp0 hc ps1 (by omega) (by omega) ((gs1 .x13).trans r13) ((gs1 .x5).trans r5)
  have gs2 : RegsPreserved [.x13, .x14, .x15] s s2 := fun r hr =>
    (g12 r (by intro h; exact hr (by simp at h; simp [h]))).trans (gs1 r)
  have ms02 : ∀ a, s2.getMem a = s.getMem a := fun a => (ms2 a).trans (ms1 a)
  have s2r13 : s2.getReg .x13 = W (eb + 24 * q) := (g12 .x13 (by decide)).trans ((gs1 .x13).trans r13)
  have s2r14 : s2.getReg .x14 = W (Guard.slot i q) := (g12 .x14 (by decide)).trans ((gs1 .x14).trans r14)
  rw [ms1] at ps2
  by_cases h0 : s.getMem (W (eb + 24 * q)) = s.getMem (W (eb + 24 * p))
  · rw [if_pos h0] at ps2
    obtain ⟨s3, st1, ps3, g23, ms3⟩ :=
      step_cmp1 hc ps2 (by omega) (by omega) s2r13 ((gs2 .x6 (by decide)).trans r6)
    have gs3 : RegsPreserved [.x13, .x14, .x15] s s3 := gs2.trans g23 (fun _ h => h) (by decide)
    have ms03 : ∀ a, s3.getMem a = s.getMem a := fun a => (ms3 a).trans (ms02 a)
    have s3r13 : s3.getReg .x13 = W (eb + 24 * q) := (g23 .x13 (by decide)).trans s2r13
    have s3r14 : s3.getReg .x14 = W (Guard.slot i q) := (g23 .x14 (by decide)).trans s2r14
    rw [ms02] at ps3
    by_cases h1 : s.getMem (W (eb + 24 * q + 8)) = s.getMem (W (eb + 24 * p + 8))
    · rw [if_pos h1] at ps3
      obtain ⟨s4, st2, ps4, g34, ms4⟩ :=
        step_cmp2 hc ps3 slR.1 (by omega) s3r14 ((gs3 .x7 (by decide)).trans r7)
      have gs4 : RegsPreserved [.x13, .x14, .x15] s s4 := gs3.trans g34 (fun _ h => h) (by decide)
      have ms04 : ∀ a, s4.getMem a = s.getMem a := fun a => (ms4 a).trans (ms03 a)
      rw [ms03] at ps4
      by_cases h2 : s.getMem (W (Guard.slot i q + 24)) = s.getMem (W (Guard.slot i p + 24))
      · rw [if_pos h2] at ps4
        obtain ⟨t, stF, pt, gf, mt⟩ := step_fail hc ps4
        refine ⟨t, 8, by decide, (((stT.trans st0).trans st1).trans st2).trans stF,
          fun r hr => (gf r).trans (gs4 r hr), fun a => (mt a).trans (ms04 a), ?_⟩
        rw [if_pos (twEq.mp ⟨h0.symm, h1.symm, h2.symm⟩)]
        exact pt
      · rw [if_neg h2] at ps4
        exact advance (by decide) (((stT.trans st0).trans st1).trans st2) ps4 gs4 ms04
          ((g34 .x13 (by decide)).trans s3r13) ((g34 .x14 (by decide)).trans s3r14)
          (fun eq => h2 (twEq.mpr eq).2.2.symm)
    · rw [if_neg h1] at ps3
      exact advance (by decide) ((stT.trans st0).trans st1) ps3 gs3 ms03 s3r13 s3r14
        (fun eq => h1 (twEq.mpr eq).2.1.symm)
  · rw [if_neg h0] at ps2
    exact advance (by decide) (stT.trans st0) ps2 gs2 ms02 s2r13 s2r14
      (fun eq => h0 (twEq.mpr eq).1.symm)

open Classical in
private theorem guard_inner {im : Image} {eb i : Nat} {es : List PEnt} {tip : Bool} {p : Nat}
    (hc : Code im) (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0)
    (ebHi : eb + 24 * es.length ≤ 0x9e0000) (hp : p < es.length) :
    ∀ (d q : Nat) {s : MachineState}, d = es.length - q → q ≤ es.length →
      Bank s eb i tip es → s.pc = pcT 66 →
      s.getReg .x10 = W (eb + 24 * es.length) →
      s.getReg .x13 = W (eb + 24 * q) →
      s.getReg .x14 = W (Guard.slot i q) →
      s.getReg .x5 = s.getMem (W (eb + 24 * p)) →
      s.getReg .x6 = s.getMem (W (eb + 24 * p + 8)) →
      s.getReg .x7 = s.getMem (W (Guard.slot i p + 24)) →
      ∃ t k, k ≤ 10 * d + 1 ∧ Steps im s k k t ∧
        RegsPreserved [.x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        if ∃ r, q ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v
        then t.pc = 0x3000 else t.pc = pcT 76 := by
  intro d
  induction d with
  | zero =>
    intro q s hd hq _ pc r10 r13 _ _ _ _
    obtain ⟨t, stT, pt, gt, mt⟩ := step_innerT hc pc (by omega) (by omega) r13 r10
    rw [if_pos (by omega)] at pt
    refine ⟨t, 1, by omega, stT, fun r _ => gt r, mt, ?_⟩
    rw [if_neg (by rintro ⟨r, h1, h2, _⟩; omega)]
    exact pt
  | succ d ih =>
    intro q s hd hq bank pc r10 r13 r14 r5 r6 r7
    have hqlt : q < es.length := by omega
    obtain ⟨u, k1, hk1, r1, gu, mu, out1⟩ :=
      guard_inner_step hc bank hi hn al ebHi hp hqlt pc r10 r13 r14 r5 r6 r7
    by_cases hhit : (es.getD p default).v = (es.getD q default).v
    · rw [if_pos hhit] at out1
      refine ⟨u, k1, by omega, r1, gu, mu, ?_⟩
      rw [if_pos ⟨q, le_rfl, hqlt, hhit⟩]
      exact out1
    · rw [if_neg hhit] at out1
      obtain ⟨pu, ur13, ur14⟩ := out1
      obtain ⟨t, k2, hk2, r2, gt, mt, out2⟩ :=
        ih (q + 1) (by omega) (by omega) (bank_of_mem_eq bank mu) pu
          ((gu .x10 (by decide)).trans r10) ur13 ur14
          ((gu .x5 (by decide)).trans (r5.trans (mu _).symm))
          ((gu .x6 (by decide)).trans (r6.trans (mu _).symm))
          ((gu .x7 (by decide)).trans (r7.trans (mu _).symm))
      have exIff : (∃ r, q + 1 ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v) ↔
          (∃ r, q ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v) := by
        constructor
        · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, by omega, h2, h3⟩
        · rintro ⟨r, h1, h2, h3⟩
          by_cases heq : r = q
          · subst r; exact absurd h3 hhit
          · exact ⟨r, by omega, h2, h3⟩
      rw [if_congr exIff rfl rfl] at out2
      exact ⟨t, k1 + k2, by omega, r1.trans r2,
        gu.trans gt (fun _ h => h) (fun _ h => h), fun a => (mt a).trans (mu a), out2⟩

open Classical in
private theorem guard_outer {im : Image} {eb i : Nat} {es : List PEnt} {tip : Bool}
    (hc : Code im) (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0)
    (ebHi : eb + 24 * es.length ≤ 0x9e0000) :
    ∀ (d p : Nat) {s : MachineState}, d = es.length - p → p ≤ es.length →
      Bank s eb i tip es → s.pc = pcT 60 →
      s.getReg .x10 = W (eb + 24 * es.length) →
      s.getReg .x11 = W (eb + 24 * p) →
      s.getReg .x12 = W (Guard.slot i p) →
      ∃ t k, k ≤ (10 * es.length + 11) * d + 1 ∧ Steps im s k k t ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        if ∃ a b, p ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v
        then t.pc = 0x3000 else t.pc = pcT 79 := by
  intro d
  induction d with
  | zero =>
    intro p s hd hp _ pc r10 r11 _
    obtain ⟨t, stT, pt, gt, mt⟩ := step_outerT hc pc (by omega) (by omega) r11 r10
    rw [if_pos (by omega)] at pt
    refine ⟨t, 1, by omega, stT, fun r _ => gt r, mt, ?_⟩
    rw [if_neg (by rintro ⟨a, b, ha, hab, hb, _⟩; omega)]
    exact pt
  | succ d ih =>
    intro p s hd hp bank pc r10 r11 r12
    have hplt : p < es.length := by omega
    obtain ⟨s1, stT, ps1, gs1, ms1⟩ := step_outerT hc pc (by omega) (by omega) r11 r10
    rw [if_neg (by omega)] at ps1
    obtain ⟨s2, stB, ps2, g12, ms2, r5, r6, r7, r13, r14⟩ :=
      step_outerB hc ps1 hi (by omega) al (by omega) ((gs1 .x11).trans r11) ((gs1 .x12).trans r12)
    have gs2 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s s2 :=
      RegsPreserved.trans (fun r _ => gs1 r) g12 (fun _ h => h) (by decide)
    have ms02 : ∀ a, s2.getMem a = s.getMem a := fun a => (ms2 a).trans (ms1 a)
    obtain ⟨s3, k1, hk1, r1, gs3, ms3, out1⟩ :=
      guard_inner hc hi hn al ebHi hplt (es.length - (p + 1)) (p + 1) rfl (by omega)
        (bank_of_mem_eq bank ms02) ps2 ((gs2 .x10 (by decide)).trans r10) r13 r14
        (r5.trans (ms2 _).symm) (r6.trans (ms2 _).symm) (r7.trans (ms2 _).symm)
    have gs03 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s s3 :=
      gs2.trans gs3 (fun _ h => h) (by decide)
    have ms03 : ∀ a, s3.getMem a = s.getMem a := fun a => (ms3 a).trans (ms02 a)
    by_cases hhit : ∃ r, p + 1 ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v
    · rw [if_pos hhit] at out1
      obtain ⟨r, hr1, hr2, hr3⟩ := hhit
      refine ⟨s3, 6 + k1, ?_, (stT.trans stB).trans r1, gs03, ms03, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [if_pos ⟨p, r, le_rfl, by omega, hr2, hr3⟩]
        exact out1
    · rw [if_neg hhit] at out1
      have s3r11 : s3.getReg .x11 = W (eb + 24 * p) :=
        (gs3 .x11 (by decide)).trans ((g12 .x11 (by decide)).trans ((gs1 .x11).trans r11))
      have s3r12 : s3.getReg .x12 = W (Guard.slot i p) :=
        (gs3 .x12 (by decide)).trans ((g12 .x12 (by decide)).trans ((gs1 .x12).trans r12))
      obtain ⟨s4, stN, ps4, g34, ms4, s4r11, s4r12⟩ := step_onext hc out1 s3r11 s3r12
      have gs4 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s s4 :=
        gs03.trans g34 (fun _ h => h) (by decide)
      have ms04 : ∀ a, s4.getMem a = s.getMem a := fun a => (ms4 a).trans (ms03 a)
      obtain ⟨t, k2, hk2, r2, gt, mt, out2⟩ :=
        ih (p + 1) (by omega) (by omega) (bank_of_mem_eq bank ms04)
          ps4 ((gs4 .x10 (by decide)).trans r10) s4r11 s4r12
      have exIff : (∃ a b, p + 1 ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v) ↔
          (∃ a b, p ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v) := by
        constructor
        · rintro ⟨a, b, h1, h2, h3, h4⟩; exact ⟨a, b, by omega, h2, h3, h4⟩
        · rintro ⟨a, b, h1, h2, h3, h4⟩
          by_cases heq : a = p
          · subst a; exact absurd ⟨b, by omega, h3, h4⟩ hhit
          · exact ⟨a, b, by omega, h2, h3, h4⟩
      rw [if_congr exIff rfl rfl] at out2
      refine ⟨t, 6 + k1 + 3 + k2, ?_, (((stT.trans stB).trans r1).trans stN).trans r2,
        gs4.trans gt (fun _ h => h) (fun _ h => h), fun a => (mt a).trans (ms04 a), out2⟩
      rw [Nat.mul_succ]; omega

private theorem step_guard_twins {im : Image} {s : MachineState} {eb i : Nat}
    {es : List PEnt} {tip : Bool}
    (hc : Code im) (bank : Bank s eb i tip es)
    (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0) (ebHi : eb + 24 * es.length ≤ 0x9e0000)
    (pc : s.pc = pcT 52) (r8 : s.getReg .x8 = W i) (r21 : s.getReg .x21 = W eb)
    (r25 : s.getReg .x25 = W es.length) :
    ∃ t k, k ≤ 10601 ∧ Steps im s k k t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      if (es.map PEnt.v).Nodup then t.pc = pcT 79 else t.pc = 0x3000 := by
  classical
  obtain ⟨s1, stS, ps1, gs1, ms1, s1r10, s1r11, s1r12⟩ := step_gsetup hc pc r8 r21 r25
  obtain ⟨t, k, hk, rt, gt, mt, out⟩ :=
    guard_outer hc hi hn al ebHi es.length 0 (Nat.sub_zero _).symm (Nat.zero_le _)
      (bank_of_mem_eq bank ms1) ps1 s1r10 s1r11 s1r12
  have hkBound : 8 + k ≤ 10601 := by
    have h1 : 10 * es.length + 11 ≤ 331 := by omega
    have h2 : (10 * es.length + 11) * es.length ≤ 331 * 32 := Nat.mul_le_mul h1 hn
    omega
  refine ⟨t, 8 + k, hkBound, stS.trans rt, gs1.trans gt (by decide) (by decide),
    fun a => (mt a).trans (ms1 a), ?_⟩
  by_cases nd : (es.map PEnt.v).Nodup
  · rw [if_pos nd]
    have no : ¬ ∃ a b, 0 ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v := by
      rintro ⟨a, b, _, hab, hb, eq⟩
      exact (nodup_iff_pairs es).mp nd a (by omega) b hb hab eq
    rwa [if_neg no] at out
  · rw [if_neg nd]
    have yes : ∃ a b, 0 ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v := by
      by_contra hno
      apply nd
      rw [nodup_iff_pairs]
      intro a ha b hb hab eq
      exact hno ⟨a, b, Nat.zero_le _, hab, hb, eq⟩
    rwa [if_pos yes] at out

private theorem step_guard_select {im : Image} {s : MachineState} {eb i j h : Nat}
    {es : List PEnt} {tip : Bool}
    (hc : Code im) (bank : Bank s eb i tip es)
    (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0) (ebHi : eb + 24 * es.length ≤ 0x9e0000)
    (sel : j < es.length) (pc : s.pc = pcT 79) (a : At s i)
    (p20 : s.getReg .x20 = W (cell i)) (p21 : s.getReg .x21 = W eb) (idx : Index s i j) :
    let e := es.getD j default
    let r := record tip j e
    ∃ t k, k ≤ 38 ∧ Steps im s k k t ∧ At t i ∧
      t.getReg .x15 = W r.li ∧ t.getReg .x16 = W r.ri ∧
      t.pc = (if r.ri = 0 then pcT 42 else pcT 36) ∧
      Written t i j h e.v e.mid ∧
      MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24)] s t := by
  intro e r
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, st1, ps1, gs1, ms1, s1x6, s1x28⟩ := step_gindex hc pc hi p20 p21 idx
  have bank1 : Bank s1 eb i tip es := bank_of_mem_eq bank ms1
  have recEnt1 : EntAt s1 eb j (record tip j (narrow e)) := by
    have ent := bank1.data.1 j (by simpa using sel)
    simpa [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem sel, record] using ent
  obtain ⟨s2, st2, ps2, gs2, ms2, s2x10, s2x15, s2x16⟩ :=
    step_grefs hc ps1 al (by omega) ((gs1 .x20 (by decide)).trans p20) s1x28 recEnt1
  have hli : (record tip j (narrow e)).li = r.li := by cases tip <;> rfl
  have hri : (record tip j (narrow e)).ri = r.ri := by cases tip <;> rfl
  rw [hli] at s2x15; rw [hri] at s2x16
  have bank2 : Bank s2 eb i tip es := bank_of_mem_eq bank1 ms2
  -- Yukon R-w1: the refs' hop goes to the pick at 0x2680 (Yukon R-w2+: from 0x1ecc); Yukon T1: its last word
  -- jumps to the tail at 0x3888.
  obtain ⟨s3a, st3a, ps3a, nd3a, mid3a, gs3a, ms3a⟩ :=
    Guard.pick_run hc.pick (s := s2) ps2 (bank2.entry sel) hi (by omega) al (by omega)
      ((gs2 .x8 (by decide)).trans ((gs1 .x8 (by decide)).trans a.id))
      ((gs2 .x6 (by decide)).trans s1x6) ((gs2 .x28 (by decide)).trans s1x28)
      s2x10
  have sb := symRun_sound bgback hc.back s3a (ps3a.trans rfl) trivial
  let s3 := bgback.res.toState s3a
  have gsb (r : Reg) : s3.getReg r = s3a.getReg r := SymState.regsPreserved (clob := []) rfl s3a _ r (by simp)
  have msb (q : Word) : s3.getMem q = s3a.getMem q := SymState.memEq_of_nil rfl s3a _ q
  have st3 := st3a.trans sb
  have nd3 : NodeAt s3 (BitVec.ofNat 64 (0x60000+32*i)) e.v := by
    refine ⟨(msb _).trans nd3a.1, (msb _).trans nd3a.2.1, (msb _).trans nd3a.2.2⟩
  have mid3 : NodeAt s3 (BitVec.ofNat 64 (0x70000+32*i)) e.mid := by
    refine ⟨(msb _).trans mid3a.1, (msb _).trans mid3a.2.1, (msb _).trans mid3a.2.2⟩
  have gs3 : RegsPreserved [.x5,.x7,.x12,.x13,.x29,.x30,.x31] s2 s3 := fun r h =>
    (gsb r).trans (gs3a r h)
  have ms3 : MemEqOutside [(0x60000+32*i,0x60000+32*i+24),(0x70000+32*i,0x70000+32*i+24)] s2 s3 :=
    fun q h => (msb q).trans (ms3a q h)
  have ps3' : s3.pc = pcE 0 := rfl
  have s3x20 : s3.getReg .x20 = W (cell i) :=
    (gs3 .x20 (by decide)).trans ((gs2 .x20 (by decide)).trans ((gs1 .x20 (by decide)).trans p20))
  have s3x6 : s3.getReg .x6 = W j :=
    (gs3 .x6 (by decide)).trans ((gs2 .x6 (by decide)).trans s1x6)
  have s3x15 : s3.getReg .x15 = W r.li := (gs3 .x15 (by decide)).trans s2x15
  have s3x16 : s3.getReg .x16 = W r.ri := (gs3 .x16 (by decide)).trans s2x16
  have s3at : At s3 i :=
    ⟨(gs3 .x8 (by decide)).trans ((gs2 .x8 (by decide)).trans ((gs1 .x8 (by decide)).trans a.id)),
     (gs3 .x18 (by decide)).trans ((gs2 .x18 (by decide)).trans ((gs1 .x18 (by decide)).trans a.table)),
     (gs3 .x19 (by decide)).trans ((gs2 .x19 (by decide)).trans ((gs1 .x19 (by decide)).trans a.heap))⟩
  have hriLt : r.ri < 2 ^ 16 := by rw [← hri]; exact recEnt1.2.2.2
  obtain ⟨t, k4, hk4, st4, pt, gs4, ms4⟩ := step_gfin hc ps3' hi hriLt s3x20 s3x6 s3x16
  have neCell (off : Nat) (ho : off ≤ 16) : W (cell i + off) ≠ W (cell i + 24) := by
    intro eq; rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    unfold cell at eq; omega
  have neMid (off : Nat) (ho : off ≤ 16) : W (midCell i + off) ≠ W (cell i + 24) := by
    intro eq; rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    unfold cell midCell at eq; omega
  have wr : Written t i j h e.v e.mid := by
    refine ⟨⟨?_, ?_, ?_⟩, by rw [ms4, if_pos rfl], fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [ms4, if_neg (by simpa using neCell 0 (by decide))]; exact nd3.1
    · rw [show W (cell i) + 8#64 = W (cell i + 8) from ad8 _ 8, ms4, if_neg (neCell 8 (by decide)),
        ← show W (cell i) + 8#64 = W (cell i + 8) from ad8 _ 8]; exact nd3.2.1
    · rw [show W (cell i) + 16#64 = W (cell i + 16) from ad8 _ 16, ms4, if_neg (neCell 16 (by decide)),
        ← show W (cell i) + 16#64 = W (cell i + 16) from ad8 _ 16]; exact nd3.2.2
    · rw [ms4, if_neg (by simpa using neMid 0 (by decide))]; exact mid3.1
    · rw [show W (midCell i) + 8#64 = W (midCell i + 8) from ad8 _ 8, ms4, if_neg (neMid 8 (by decide)),
        ← show W (midCell i) + 8#64 = W (midCell i + 8) from ad8 _ 8]; exact mid3.2.1
    · rw [show W (midCell i) + 16#64 = W (midCell i + 16) from ad8 _ 16, ms4, if_neg (neMid 16 (by decide)),
        ← show W (midCell i) + 16#64 = W (midCell i + 16) from ad8 _ 16]; exact mid3.2.2
  have frame : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24)] s t := by
    intro q hq
    have hq1 := hq _ (List.mem_cons_self ..)
    have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at hq1 hq2
    have hne : q ≠ W (cell i + 24) := by
      rintro rfl; rw [W, bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hq1; omega
    rw [ms4, if_neg hne, ms3 q (by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> dsimp only [cell, midCell] at hq1 hq2 ⊢ <;> omega), ms2, ms1]
  exact ⟨t, 8 + 7 + (19 + 1) + k4, by omega, ((st1.trans st2).trans st3).trans st4,
    ⟨(gs4 .x8).trans s3at.id, (gs4 .x18).trans s3at.table, (gs4 .x19).trans s3at.heap⟩,
    (gs4 .x15).trans s3x15, (gs4 .x16).trans s3x16, pt, wr, frame⟩


private def RowExit (s : MachineState) (i j h : Nat) (e : PEnt) (r : PEnt) : Prop :=
  Written s i j h e.v e.mid ∧ At s i ∧ s.getReg .x15 = W r.li ∧ s.getReg .x16 = W r.ri ∧
  s.pc = (if r.ri = 0 then pcT 42 else pcT 36)

private theorem row_step {im : Image} {orig s : MachineState} {u i j : Nat}
    {tip : Bool} {es : List PEnt}
    (hc : Code im) (hu : 4 ≤ u) (hv : u ≤ 6) (desc : Descriptors u orig)
    (il : 2 ≤ i) (ih : i < 2 ^ (u + 4)) (a : Ready u orig s i j)
    (cnt : countAt orig (stateAddr i) = es.length)
    (list : Route.ListAt orig u i tip es)
    (cap : es.length ≤ (plan u).capacity i) (sel : j < es.length)
    (htip : tip = true → u < i.log2) :
    let h := u + 3 - i.log2
    let e := es.getD j default
    ∃ t k, k ≤ SFit.sortCost ((plan u).capacity i) + 10650 ∧ Steps im s k k t ∧
      (Frame u i s t ∧ Other u i s t) ∧
      if (es.map PEnt.v).Nodup then RowExit t i j h e (record tip j e) else t.pc = 0x3000 := by
  classical
  intro h e
  have bound := (Guard.Grid.width hu hv).1
  obtain ⟨hd, _, _⟩ := Guard.Grid.index (by omega : 1 ≤ i) ih
  obtain ⟨al, lo, ebHi, room, gRoom⟩ := plan_room hu hv il ih
  have nodeD := desc.node i (by omega) ih
  have readD (off : Nat) (ho : off ≤ 40) : s.getMem (W (stateAddr i + off)) = orig.getMem (W (stateAddr i + off)) :=
    a.desc _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  obtain ⟨v, rv, pv, av, _, v20, v21, v22, v25, mv⟩ :=
    step_visit (eb := (plan u).entry i) (n := es.length) (h := h) hc a.pc a.toAt (by omega)
      (by unfold countAt; rw [readD 24 (by decide)]; exact cnt)
      (by rw [readD 8 (by decide)]; exact nodeD.2.1)
      (by rw [readD 40 le_rfl]; exact nodeD.2.2.2) (by omega)
  have hleIff : h ≤ 2 ↔ u < i.log2 := by unfold h; omega
  by_cases guard : u < i.log2
  · rw [if_pos (hleIff.mpr guard)] at pv rv
    rw [Route.ListAt, if_pos guard] at list
    have hn : es.length ≤ 32 := cap.trans (gRoom guard)
    have slabV : Eqr orig v ((plan u).entry i) ((plan u).entry i + 24 * es.length) :=
      fun p p1 p2 => (mv _).trans (a.slab i il ih (Sub.reflZ i) p p1 (by omega))
    have auxV : Eqr orig v 0xa40000 0xb40000 := fun p p1 p2 => (mv _).trans (a.aux p p1 p2)
    have bankV : Bank v ((plan u).entry i) i tip es := bank_move_slab list (by omega) hn slabV auxV
    obtain ⟨w, k1, hk1, rw', gw, mw, out1⟩ :=
      step_guard_twins hc bankV (by omega) hn al (by omega) pv av.id v21 v25
    by_cases nd : (es.map PEnt.v).Nodup
    · rw [if_pos nd] at out1
      have bankW : Bank w ((plan u).entry i) i tip es := bank_of_mem_eq bankV mw
      have aw : At w i :=
        ⟨(gw .x8 (by decide)).trans av.id, (gw .x18 (by decide)).trans av.table,
         (gw .x19 (by decide)).trans av.heap⟩
      obtain ⟨t, k2, hk2, rt, at', r15, r16, pt, wr, frameT⟩ :=
        step_guard_select (h := h) hc bankW (by omega) hn al (by omega) sel out1 aw
          ((gw .x20 (by decide)).trans v20) ((gw .x21 (by decide)).trans v21)
          (by unfold Index; rw [mw, mv]; exact a.idx)
      have mAll : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
          ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s t := by
        intro p hp
        rw [frameT p (fun r hr => hp r (by simp at hr ⊢; tauto)), mw, mv]
      refine ⟨t, 10 + k1 + k2, by omega, (rv.trans rw').trans rt, Frame.of_row hu hv il ih mAll, ?_⟩
      rw [if_pos nd]
      exact ⟨wr, at', r15, r16, pt⟩
    · rw [if_neg nd] at out1
      have mAll : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
          ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s w :=
        fun p _ => (mw p).trans (mv p)
      refine ⟨w, 10 + k1, by omega, rv.trans rw', Frame.of_row hu hv il ih mAll, ?_⟩
      rw [if_neg nd]
      exact out1
  · rw [if_neg (mt hleIff.mp guard)] at pv rv
    rw [Route.ListAt, if_neg guard] at list
    have notTip : tip = false := by cases tip with | false => rfl | true => exact absurd (htip rfl) guard
    obtain ⟨w, rw', pw, gw, mw, ra, r10, r11, r13, r17⟩ := step_usort hc pv v21
    have sw : Saved w ((plan u).entry i) tip es :=
      saved_move_slab list fun p p1 p2 => (mw _).trans ((mv _).trans (a.slab i il ih (Sub.reflZ i) p p1 (by omega)))
    have geo : Geo 0xeda000 0xef2000 ((plan u).entry i) es.length := by
      have hm : MEMORY_BYTES = 2 ^ 24 := rfl
      exact ⟨by decide, by decide, al, by omega, by omega, by omega,
        Or.inl (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    obtain ⟨x, ks, bills, rx, ⟨px, gx, mx⟩, testEq, clean⟩ :=
      Sr.UO.Retry.Twins.sort_one hc.sort sw cap geo pw ((gw .x25 (by decide)).trans v25) r10 r11 r13 r17
    rw [ra] at px
    obtain ⟨y, ry, py, gy, my⟩ := step_utest hc px
    rw [if_congr testEq rfl rfl] at ry
    have initSteps := ((rv.trans rw').trans rx).trans ry
    have spend : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
        ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s y := by
      have wr : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
          ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] w x :=
        extend_range mx (by
          simp only [List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_implies,
            implies_true, and_true, false_and, exists_false, or_false]
          omega)
      exact fun p hp => (my p).trans ((wr p hp).trans ((mw p).trans (mv p)))
    rw [if_congr testEq rfl rfl] at py
    by_cases nd : (es.map PEnt.v).Nodup
    · rw [if_pos nd] at py initSteps
      have sx := clean (testEq.mpr nd)
      have ent : EntAt x ((plan u).entry i) j (record tip j e) := by
        have h' := sx.1 j (by simpa using sel)
        simpa [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem sel] using h'
      have p20 := (gy .x20).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans v20))
      have p21 := (gy .x21).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans v21))
      have idxY : Index y i j := by
        unfold Index
        rw [my, mx, mw, mv]
        · exact a.idx
        · rw [W, bv_ofNat_toNat_of_lt (by unfold cell; omega)]
          simp [cell]; omega
      obtain ⟨z1, r1, p1, g1, m1, x6, x7⟩ := step_uindex hc py (by omega) p20 p21 idxY
      have ent1 : EntAt z1 ((plan u).entry i) j (record tip j e) := by
        refine ⟨⟨((m1 _).trans (my _)).trans ent.1.1, ((m1 _).trans (my _)).trans ent.1.2.1, ent.1.2.2⟩,
          ?_, ent.2.2⟩
        unfold Sr.lw at *; rw [m1, my]; exact ent.2.1
      obtain ⟨z2, r2, p2, g2, m2, rlo, rhi, rli, rri⟩ :=
        step_uvalue hc p1 x7 al (by unfold MEMORY_BYTES; omega) ent1
      obtain ⟨t, r3, p3, g3, m3, wr⟩ := step_uwrite (h := h) (m := e.mid) hc p2 (by omega)
        ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans p20))
        ((g2 _ (by decide)).trans x6) rlo rhi ent1.1.2.2 (by unfold h; omega)
      have keep (q : Reg) (hq : q = .x8 ∨ q = .x18 ∨ q = .x19) : t.getReg q = v.getReg q := by
        rcases hq with rfl | rfl | rfl <;>
          exact (g3 _).trans ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans
            ((gy _).trans ((gx _ (by decide)).trans (gw _ (by decide))))))
      have mAll : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
          ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s t :=
        fun p hp => (m3 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans
          ((m2 p).trans ((m1 p).trans (spend p hp)))
      have riNe : (record tip j e).ri ≠ 0 := by simp [notTip, record]
      refine ⟨t, 9 + 5 + ks + 1 + 7 + 6 + 4, by omega, ((initSteps.trans r1).trans r2).trans r3,
        Frame.of_row hu hv il ih mAll, ?_⟩
      rw [if_pos nd]
      refine ⟨wr,
        ⟨(keep .x8 (by simp)).trans av.id, (keep .x18 (by simp)).trans av.table,
         (keep .x19 (by simp)).trans av.heap⟩,
        (g3 _).trans rli, (g3 _).trans rri, ?_⟩
      rw [if_neg riNe]; exact p3
    · rw [if_neg nd] at py initSteps
      obtain ⟨t, rF, pt, _, mt⟩ := step_fail hc py
      refine ⟨t, 9 + 5 + ks + 2 + 1, by omega, initSteps.trans rF,
        Frame.of_row hu hv il ih (fun p hp => (mt p).trans (spend p hp)), ?_⟩
      rw [if_neg nd]
      exact pt


private def nodes : Tr → Nat
  | .tip _ => 1
  | .join _ _ l r => nodes l + nodes r + 1

private def price (tr : Tr) : Nat := SFit.sortTree false tr + 11000 * nodes tr

private theorem nodes_le {u d : Nat} {tr : Tr} (h : Guard.Describes u d tr) :
    nodes tr + 1 ≤ 2 ^ (u + 4 - d) := by
  induction tr generalizing d with
  | tip =>
    rw [h.1, nodes, show u + 4 - (u + 3) = 1 by omega]
    decide
  | join _ _ l r hl hr =>
    have dl := Guard.Grid.depth h.2.2.1
    have al := hl h.2.2.1
    have ar := hr h.2.2.2
    rw [show u + 4 - d = (u + 4 - (d + 1)) + 1 by omega, pow_succ, nodes]
    omega

private def Check (im : Image) (u : Nat) (orig : MachineState) (tr : Tr) (i : Nat)
    (st : PSt) (j : Nat) : Prop :=
  ∀ s, Ready u orig s i j →
    ∃ t k, k ≤ price tr ∧ Steps im s k k t ∧ Frame u i s t ∧
      if st.twins then t.pc = 0x3000 else
        t.pc = pcT 42 ∧ At t i ∧ Placed t (st.pick j) (u + 3 - i.log2) i

private theorem pair_step {im : Image} {orig s : MachineState} {u i x y : Nat}
    {tl tr : Tr} {l r : PSt}
    (hc : Code im) (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : 2 * i + 1 < 2 ^ (u + 4))
    (L : Check im u orig tl (2 * i) l x) (R : Check im u orig tr (2 * i + 1) r y)
    (pc : s.pc = pcT 5) (a : At s (2 * i)) (ix : Index s (2 * i) x) (iy : Index s (2 * i + 1) y)
    (desc : Eqr orig s 0x40000 0x50000) (aux : Eqr orig s 0xa40000 0xb40000)
    (slab : ∀ k, 2 ≤ k → k < 2 ^ (u + 4) → Sub i k → i ≠ k → Slab u orig s k) :
    ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame u i s t ∧ Slot s t i ∧
      if l.twins || r.twins then t.pc = 0x3000 else
        t.pc = pcT 42 ∧ At t i ∧
        Placed t (l.pick x) (u + 3 - (2 * i).log2) (2 * i) ∧
        Placed t (r.pick y) (u + 3 - (2 * i + 1).log2) (2 * i + 1) := by
  have bound := (Guard.Grid.width hu hv).1
  obtain ⟨v, n1, bn1, rn1, fn1, out1⟩ := L s ⟨a, pc, ix, desc, aux, fun k kl kh g =>
    slab k kl kh (g.upZ (e := 0) (by decide)) (by have := g.geZ; omega)⟩
  have sn : Slot s v i := fn1.heap i (by omega) (by intro sub; have := sub.geZ; omega)
  cases eqL : l.twins
  · rw [eqL, if_neg (by decide)] at out1
    obtain ⟨w, rw', pw, aw, mw⟩ := step_back hc out1.1 (b := 0) (by decide) il (by omega) out1.2.1
    have fw := fn1.trans (Frame.same mw)
    have sy : Index w (2 * i + 1) y :=
      (fw.heap (2 * i + 1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
    have readyR : Ready u orig w (2 * i + 1) y := by
      refine ⟨aw, pw, sy, eqr_trans desc fw.desc, eqr_trans aux fw.aux, ?_⟩
      intro k kl kh g
      have := g.geZ
      exact eqr_trans (slab k kl kh (g.upZ (e := 1) (by decide)) (by omega))
        (fw.slab k kl kh (fun h => Sub.neZ il h g))
    obtain ⟨z, n2, bn2, rn2, fn2, out2⟩ := R w readyR
    have f := (fw.up (e := 0) (by decide)).trans (fn2.up (by decide))
    have sm : Slot s z i :=
      (sn.trans ⟨fun _ _ _ => mw _, fun _ _ _ => mw _⟩).trans
        (fn2.heap i (by omega) (by intro sub; have := sub.geZ; omega))
    have both := (rn1.trans rw').trans rn2
    cases eqR : r.twins
    · rw [eqR, if_neg (by decide)] at out2
      obtain ⟨t, rt, pt, at', mt⟩ := step_back hc out2.1 (b := 1) (by decide) il (by omega) out2.2.1
      refine ⟨t, n1 + 6 + n2 + 6, by omega, both.trans rt, f.trans (Frame.same mt),
        sm.trans ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩, ?_⟩
      simp only [Bool.false_or, Bool.false_eq_true, if_false]
      refine ⟨pt, at', out1.2.2.move ?_, out2.2.2.move fun _ _ _ => ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩⟩
      intro k hk g
      exact ⟨fun p lo hi => (mt _).trans (((fn2.heap k hk (Sub.neZ il g)).1 p lo hi).trans (mw _)),
        fun p lo hi => (mt _).trans (((fn2.heap k hk (Sub.neZ il g)).2 p lo hi).trans (mw _))⟩
    · rw [eqR, if_pos rfl] at out2
      exact ⟨z, n1 + 6 + n2, by omega, both, f, sm, out2⟩
  · rw [eqL, if_pos rfl] at out1
    simpa only [Bool.true_or, if_true] using
      (show ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame u i s t ∧ Slot s t i ∧
        t.pc = 0x3000 from ⟨v, n1, by omega, rn1, fn1.up (e := 0) (by decide), sn, out1⟩)

private theorem check_tree {im : Image} {orig : MachineState} {u i j : Nat}
    {tr : Tr} {st : PSt}
    (hc : Code im) (hu : 4 ≤ u) (hv : u ≤ 6) (desc : Descriptors u orig)
    (shape : Guard.Describes u i.log2 tr) (data : Route.StateAt u orig tr i st)
    (ev : Even tr st) (idx : Indexed st) (il : 2 ≤ i) (sel : j < st.es.length) :
    Check im u orig tr i st j := by
  classical
  have bound := (Guard.Grid.width hu hv).1
  induction tr generalizing i j st with
  | tip cap =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s a
      have hd : i.log2 = u + 3 := shape.1
      have ih : i < 2 ^ (u + 4) := (Nat.log2_lt (by omega)).mp (by omega)
      have hcap : (plan u).capacity i = cap := shape.2.1.symm
      obtain ⟨t, k, bk, run, ⟨frame, _⟩, res⟩ :=
        row_step hc hu hv desc il ih a data.1 data.2 (hcap.symm ▸ ev) sel (fun _ => by omega)
      rw [hcap] at bk
      refine ⟨t, k, ?_, run, frame, ?_⟩
      · simp [price, SFit.sortTree, SFit.sortNode, nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        simp only [PSt.twins, decide_eq_true nd, Bool.not_true, Bool.false_eq_true, if_false, PSt.pick]
        obtain ⟨wr, at', _, _, pt⟩ := res
        have hri0 : (record true j (es.getD j default)).ri = 0 := rfl
        rw [if_pos hri0] at pt
        exact ⟨pt, at', by omega, by omega, wr⟩
      · rw [if_neg nd] at res
        simpa [PSt.twins, nd] using res
  | join m cap l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es L R step qs =>
      intro s a
      have dl := Guard.Grid.depth shape.2.2.1
      have ilt : i < 2 ^ (u + 3) := (Nat.log2_lt (by omega)).mp dl
      have ih : i < 2 ^ (u + 4) := by rw [show u + 4 = u + 3 + 1 by omega, pow_succ]; omega
      have ih2 : 2 * i + 1 < 2 ^ (u + 4) := by rw [show u + 4 = u + 3 + 1 by omega, pow_succ]; omega
      have hcap : (plan u).capacity i = cap := shape.2.1.symm
      obtain ⟨t, k, bk, run, ⟨frame, other⟩, res⟩ :=
        row_step hc hu hv desc il ih a data.1 data.2.1 (hcap.symm ▸ ev.1) sel (fun h => by cases h)
      rw [hcap] at bk
      have cost : price (.join m cap l r) = SFit.sortCost cap + price l + price r + 11000 := by
        simp [price, SFit.sortTree, SFit.sortNode, nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        obtain ⟨wr, here, li, ri, pt⟩ := res
        let e := es.getD j default
        have ref := idx.2.1 e (getD_mem sel)
        have hriNe : (record false j e).ri ≠ 0 := by simp [record]
        rw [if_neg hriNe] at pt
        obtain ⟨w, pre, pw, aw, mem, xl, xr⟩ :=
          step_descend hc pt here (by omega) (l := e.li) (r := e.ri) li ri
        obtain ⟨fw, ow⟩ := frame.addRefs other hu hv il ih2 mem
        have wri : Written w i j (u + 3 - i.log2) e.v e.mid := by
          apply wr.move
          constructor
          · intro p p1 p2
            unfold cell at p1 p2
            apply mem
            rw [bv_ofNat_toNat_of_lt (by omega)]
            simp [cell]; omega
          · intro p p1 p2
            unfold midCell at p1 p2
            apply mem
            rw [bv_ofNat_toNat_of_lt (by omega)]
            simp [cell]; omega
        have lgL : (2 * i).log2 = i.log2 + 1 := Z.log2_kid (e := 0) (by omega) (by decide)
        have lgR : (2 * i + 1).log2 = i.log2 + 1 := Z.log2_kid (e := 1) (by omega) (by decide)
        have lc := hl (by rw [lgL]; exact shape.2.2.1) data.2.2.2.2.1 ev.2.2.2.1 idx.2.2.1 (by omega) ref.1
        have rc := hr (by rw [lgR]; exact shape.2.2.2) data.2.2.2.2.2 ev.2.2.2.2 idx.2.2.2 (by omega) ref.2
        obtain ⟨z, k', budget, go, f, base, out⟩ := pair_step hc hu hv (by omega) ih2 lc rc pw aw xl xr
          (eqr_trans a.desc fw.desc) (eqr_trans a.aux fw.aux)
          (fun k kl kh g ne => eqr_trans (a.slab k kl kh g) (ow k kl kh ne))
        refine ⟨z, k + 6 + k', by omega, (run.trans pre).trans go, fw.trans f, ?_⟩
        simp only [PSt.twins, decide_eq_true nd, Bool.not_true, Bool.false_or, PSt.pick]
        split at out <;> rename_i cond
        · rw [if_pos cond]; exact out
        · rw [if_neg cond]
          have hsubL : u + 3 - (2 * i).log2 = u + 3 - i.log2 - 1 := by rw [lgL]; omega
          have hsubR : u + 3 - (2 * i + 1).log2 = u + 3 - i.log2 - 1 := by rw [lgR]; omega
          rw [hsubL, hsubR] at out
          exact ⟨out.1, out.2.1, by omega, ⟨j, wri.move base⟩, out.2.2⟩
      · refine ⟨t, k, by omega, run, frame, ?_⟩
        rw [if_neg nd] at res
        simpa [PSt.twins, nd] using res

end RvsTwinsImpl

theorem twins_run {im : Image} (hc : CodeAt im 0x38cc twinsCode) (hp : CodeAt im 0x2680 pickHole)
    (ht : CodeAt im 0x3888 twinsEnd) (htr : CodeAt im 0x3920 twinsTramps) (ha : CodeAt im 0x57f0 twinsHoleA) (hb : CodeAt im 0x2914 twinsHoleB)
    (hcc : CodeAt im 0x1ec0 twinsHoleC) (hm : CodeAt im 0x57f8 ((FtsSignP.prepareCode.drop 308).take 61)) :
    TwinsSpec im := by
  intro hsort u s a b x y hu hv cand
  have code := RvsTwinsImpl.code_of hc hm hp hsort ht htr ha hb hcc
  obtain ⟨m, n, l, r, eq, sl, sr, evl, evr, idxl, idxr⟩ := cand.rows
  have shape := Guard.describes_fts hu
  rw [eq] at shape
  have bound := (Guard.Grid.width hu hv).1
  obtain ⟨u0, r0, p0, a0, ix, iy, m0⟩ := RvsTwinsImpl.step_init code cand.pc cand.xl cand.xr
  have clear : MemEqOutside twinWrites s u0 :=
    RvsTwinsImpl.extend_range m0 fun _ hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨(0x50000, 0x78000), by simp [twinWrites], by decide, by decide⟩
  have desc0 : Eqr s u0 0x40000 0x50000 := fun p p1 p2 =>
    m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)
  have aux0 : Eqr s u0 0xa40000 0xb40000 := fun p p1 p2 =>
    m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)
  have slab0 (k : Nat) (kl : 2 ≤ k) (kh : k < 2 ^ (u + 4)) : RvsTwinsImpl.Slab u s u0 k := by
    obtain ⟨_, lo, hi, _, _⟩ := RvsTwinsImpl.plan_room hu hv kl kh
    exact fun p p1 p2 => m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)
  have hlg2 : (2 : Nat).log2 = 1 := by decide
  have hlg3 : (3 : Nat).log2 = 1 := by decide
  have L := RvsTwinsImpl.check_tree code hu hv cand.desc (hlg2.symm ▸ shape.2.2.1) sl evl idxl (by decide) cand.left
  have R := RvsTwinsImpl.check_tree code hu hv cand.desc (hlg3.symm ▸ shape.2.2.2) sr evr idxr (by decide) cand.right
  have ih2 : 2 * 1 + 1 < 2 ^ (u + 4) := by
    have : 16 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    rw [pow_add]; omega
  obtain ⟨w, k1, bk1, rw', fw, _, out⟩ :=
    RvsTwinsImpl.pair_step code hu hv le_rfl ih2 L R p0 a0 ix iy desc0 aux0
      (fun k kl kh _ _ => slab0 k kl kh)
  have hnodes : RvsTwinsImpl.nodes l + RvsTwinsImpl.nodes r ≤ 1022 := by
    have nl := RvsTwinsImpl.nodes_le shape.2.2.1
    have nr := RvsTwinsImpl.nodes_le shape.2.2.2
    rw [show u + 4 - 1 = u + 3 by omega] at nl nr
    rw [show u + 4 = u + 3 + 1 by omega, pow_succ] at bound
    omega
  have hbudget : RvsTwinsImpl.price l + RvsTwinsImpl.price r + 20 ≤
      SFit.sortBelow false (ftsShape u) + 20000000 := by
    rw [eq, SFit.sortBelow, RvsTwinsImpl.price, RvsTwinsImpl.price]
    omega
  split at out
  · rename_i hbad
    refine ⟨w, 5 + k1, 5 + k1, le_rfl, by omega, r0.trans rw', clear.trans fw.mem, ?_⟩
    rw [if_pos hbad]
    exact out
  · rename_i hok
    obtain ⟨t, rW, pt, mt⟩ := RvsTwinsImpl.step_win code out.1 out.2.1
    have pl := (out.2.2.1.move fun _ _ _ => ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩).output
    have pr := (out.2.2.2.move fun _ _ _ => ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩).output
    rw [show (2 * 1 : Nat) = 2 from rfl, hlg2, show u + 3 - 1 = u + 2 by omega] at pl
    rw [show (2 * 1 + 1 : Nat) = 3 from rfl, hlg3, show u + 3 - 1 = u + 2 by omega] at pr
    refine ⟨t, 5 + k1 + 3, 5 + k1 + 3, le_rfl, by omega, (r0.trans rw').trans rW,
      (clear.trans fw.mem).trans fun p _ => mt p, ?_⟩
    rw [if_neg hok]
    exact ⟨pt, pl.1, pr.1, pl.2, pr.2⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
