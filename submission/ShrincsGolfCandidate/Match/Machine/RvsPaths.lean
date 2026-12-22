-- Modified 2026-12-22 (Yukon, P6d: shared sibCopySub @ 0x1ac8 (x13=src, x19=dst, x15=stride, x16=end, x1=ret) + 4w stub @ 0x1cc0; ours).
-- Modified 2026-12-21 (Yukon, P2b / S4b: shared stage-row runs R/S/D/A; setup and carryCode moved into Row.body; idea: RKursatV, submission 89350212)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): the head sits at 0x319c (`paths_head`); word 15 jumps from 0x31d8.
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B); `pathsCode` keeps words 0..14 and a jump): `pcP`/`cutP` index the head and the moved words; one jump step in the prologue
-- Modified 2026-12-19 (Yukon, R-g3: paths words 61..65 in the batch slot's free words at 0x1d00): word 61 jumps to 0x1d00 (`blkSib0` there, with the nonce pointer step); `pathsCode` is 62 words.
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): word 66 jumps to 0x2308 (`blkSib0b`, `blkPost`, `blkJump` there; `code_putRem` at 0x231c); `pathsCode` is 67 words.
-- Modified 2026-12-19 (Yukon, R-g: the paths copy loop in the freed sort copy's last words at 0x1ac8): word 76 jumps to the copy loop at 0x1ac8 (`blkJump`, `loop_code`, `ret_code`); `pathsCode` is 77 words.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): the paths block's absolute exit goes to the chains at 0x20f8.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks.
import ShrincsGolfCandidate.Match.Machine.SignTop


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

def pathsCode : List (BitVec 32) := [
  0x000012b7#32,
  0x1182b303#32,
  0x00531313#32,
  0x000039b7#32,
  0x0a098993#32,
  0x006989b3#32,
  0x0602b823#32,
  0x0602bc23#32,
  0x0802b023#32,
  0x0802b423#32,
  0x0a028413#32,
  0x00002a37#32,
  0xa20a0a13#32,
  0x00028b13#32,
  0x0001abb7#32,
  0x9d1ff06f#32 -- 15: jal   x0, 0x2b4c          -- Yukon R-p2: the rest (`hlpPathBody`) sits at 0x2b4c; Yukon R-s: from 0x317c
]

theorem paths_fits : pathsCode.length ≤ 16 := by decide

namespace RvsPathsP

theorem paths_len : pathsCode.length = 16 := rfl

/-- Yukon R-s: the head sits in the signer's top program copy (`Lower.pathHeadWords`). -/
theorem paths_head : pathsCode = Sr.UO.Retry.Lower.pathHeadWords := rfl

/-- Yukon R-p2: index `i` of the original list; words from 15 on sit at 0x2b4c. -/
abbrev pcP (i : Nat) : Word := if i < 15 then 0x3140#64 + w (4 * i) else 0x2b4c#64 + w (4 * (i - 15))
def pathsVirt : List (BitVec 32) := pathsCode.take 15 ++ hlpPathBody
abbrev cutP (i n : Nat) := (pathsVirt.drop i).take n

/-- Yukon R-p2: a block lies in the head or in the moved words. -/
abbrev PSplit (i k : Nat) : Prop :=
  (i + k ≤ 15 ∧ pcP i = 0x3140#64 + w (4 * i) ∧ cutP i k = (pathsCode.drop i).take k) ∨
  (15 ≤ i ∧ i - 15 + k ≤ hlpPathBody.length ∧ pcP i = 0x2b4c#64 + w (4 * (i - 15)) ∧
    cutP i k = (hlpPathBody.drop (i - 15)).take k)

theorem code_sub {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    (i k : Nat) (hk : PSplit i k := by decide) : CodeAt im (pcP i) (cutP i k) := by
  rcases hk with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h2, h3]; exact CodeAt.sub hc i k (by rw [paths_len]; omega)
  · rw [h3, h4]; exact CodeAt.sub hpb (i - 15) k h2

theorem code_putRem {im : Image} (hm : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords) :
    CodeAt im 0x231c Carry.putRem := by
  have h := CodeAt.sub hm 5 2 (by decide)
  exact h

macro "pblk " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (cutP $i $k) (pcP $i) $k)

pblk blkPro      0  15
pblk blkL0      15   8
pblk blkL1      23  13
pblk blkL2      36   9
pblk blkL3      45  10
pblk blkEpi     55   2
pblk blkNonce   57   5

-- Yukon R-p2: word 15 of the head jumps to the moved words at 0x2b4c.
shrincs_block blkSplit := symRun {} (pathsCode.drop 15) 0x317c#64 1

theorem split_at {im : Image} (hc : CodeAt im 0x3140 pathsCode) :
    CodeAt im 0x317c (pathsCode.drop 15) := by
  have h := CodeAt.sub hc 15 1 (by decide)
  exact h
shrincs_block blkSib0 := symRun {} ShrincsGolfCandidate.S2769.Machine.hlpPathHead 0x1d00#64 6
shrincs_block blkSib0b := symRun {} (Sr.UO.Retry.pathMidWords.take 5) 0x2308#64 5
shrincs_block blkPost := symRun {} ((Sr.UO.Retry.pathMidWords.drop 7).take 3) 0x2324#64 3
shrincs_block blkJump := symRun {} (Sr.UO.Retry.pathMidWords.drop 10) 0x2330#64 1
def sibStubWords : List (BitVec 32) := [0x00048693#32, 0x02000793#32, 0x000a8093#32, 0xdfdff06f#32]
shrincs_block blkStub := symRun {} sibStubWords 0x1cc0#64 4

theorem head_code {im : Image} (hh : CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead) :
    CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead := hh

theorem mid_code {im : Image} (hm : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords) :
    CodeAt im 0x2308 (Sr.UO.Retry.pathMidWords.take 5) := by simpa using CodeAt.sub hm 0 5 (by decide)

theorem post_code {im : Image} (hm : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords) :
    CodeAt im 0x2324 ((Sr.UO.Retry.pathMidWords.drop 7).take 3) := by
  have h := CodeAt.sub hm 7 3 (by decide)
  exact h

theorem jump_code {im : Image} (hm : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords) :
    CodeAt im 0x2330 (Sr.UO.Retry.pathMidWords.drop 10) := by
  have h := CodeAt.sub hm 10 1 (by decide)
  exact h
shrincs_block blkLoop := symRun {} (hlpPathLoop.take 12) 0x1ac8#64 12
shrincs_block blkRet := symRun {} (hlpPathLoop.drop 12) 0x1af8#64 1

theorem loop_code {im : Image} (hl : CodeAt im 0x1ac8 hlpPathLoop) :
    CodeAt im 0x1ac8 (hlpPathLoop.take 12) := by simpa using CodeAt.sub hl 0 12 (by decide)

theorem ret_code {im : Image} (hl : CodeAt im 0x1ac8 hlpPathLoop) :
    CodeAt im 0x1af8 (hlpPathLoop.drop 12) := by
  have h := CodeAt.sub hl 12 1 (by decide)
  exact h

private theorem step_blk {im : Image} {i k f : Nat} {r : Result}
    (hr : symRun {} (cutP i k) (pcP i) f = some r)
    (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody) (hk : PSplit i k := by decide)
    {s : MachineState} (hp : s.pc = pcP i) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (code_sub hc hpb i k hk) s hp ho


private theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
private theorem sh1 : (1#64 : Word).toNat % 64 = 1 := rfl

private theorem bv_xor1 {n : Nat} (hn : n < 2 ^ 16) : w n ^^^ 1#64 = w (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, w, w, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.xor_lt_two_pow hn (by decide)) (by decide))]
  rfl

private theorem bv_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    w a ≠ w b := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [w, w, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this

private theorem lfN_bounds {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) :
    2 ^ pathLen l lf ≤ HtS.lfN l lf ∧ HtS.lfN l lf < 2 ^ (pathLen l lf + 1) ∧
    8 ≤ pathLen l lf ∧ pathLen l lf ≤ htHeight l := by
  unfold HtS.lfN pathLen shallow leafIdx
  interval_cases l <;> simp only [htN, htDeep, htHeight] at hlf ⊢ <;>
    split_ifs <;> omega

private theorem div_pow_range {e n m : Nat}
    (hlo : 2 ^ n ≤ e) (hhi : e < 2 ^ (n + 1)) (hm : m ≤ n) :
    2 ^ (n - m) ≤ e / 2 ^ m ∧ e / 2 ^ m < 2 ^ (n - m + 1) := by
  have h1 : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ m * 2 ^ (n - m + 1) = 2 ^ (n + 1) := by rw [← pow_add]; congr 1; omega
  have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm, h1]; exact hlo)
  · exact (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm, h2]; exact hhi)

private theorem div_pow_eq_one_iff {e n m : Nat}
    (hlo : 2 ^ n ≤ e) (hhi : e < 2 ^ (n + 1)) (hm : m ≤ n) :
    e / 2 ^ m = 1 ↔ m = n := by
  obtain ⟨a, b⟩ := div_pow_range hlo hhi hm
  constructor
  · intro heq
    by_contra hne
    have hge : 1 ≤ n - m := by omega
    have h2 : 2 ≤ 2 ^ (n - m) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (n - m) := Nat.pow_le_pow_right (by decide) hge
    omega
  · intro heq; subst heq; simp only [Nat.sub_self, pow_zero, Nat.zero_add, pow_one] at a b; omega

private theorem laySlot_facts (p : HTPos) :
    laySlot p 0 = p.uLog ∧
    laySlot p 0 + (pathLen 0 (p.leafAt 0) - 1) = laySlot p 1 ∧
    laySlot p 1 + (pathLen 1 (p.leafAt 1) - 1) = laySlot p 2 ∧
    laySlot p 2 + (pathLen 2 (p.leafAt 2) - 1) = laySlot p 3 ∧
    laySlot p 3 + (pathLen 3 (p.leafAt 3) - 1) = 37 ∧
    p.uLog ≤ laySlot p 1 ∧ laySlot p 1 ≤ laySlot p 2 ∧ laySlot p 2 ≤ laySlot p 3 ∧
    laySlot p 3 ≤ 37 := by
  have h0 : shallow 0 p.lf0.val = 0 := if_neg (Nat.not_le.mpr p.lf0.isLt)
  have h2 : shallow 2 p.lf2.val = 0 := if_neg (Nat.not_le.mpr p.lf2.isLt)
  have s1 : shallow 1 p.lf1.val = 0 ∨ shallow 1 p.lf1.val = 1 := by
    unfold shallow; split <;> simp
  have s3 : shallow 3 p.lf3.val = 0 ∨ shallow 3 p.lf3.val = 1 := by
    unfold shallow; split <;> simp
  simp only [laySlot, layLen, pathLen, HTPos.leafAt, HTPos.uLog, HTPos.sh, htHeight, h0, h2]
  rcases s1 with h1 | h1 <;> rcases s3 with h3 | h3 <;> rw [h1, h3] <;> decide

private theorem lfN_l0 {lf : Nat} (hlf : lf < htN 0) :
    w lf + 512#64 = w (HtS.lfN 0 lf) := by
  have hs : shallow 0 lf = 0 := if_neg (Nat.not_le.mpr hlf)
  have hi : leafIdx 0 lf = lf := if_neg (Nat.not_le.mpr hlf)
  rw [HtS.lfN, hs, hi, show htHeight 0 - 0 = 9 from rfl, show 2 ^ 9 = 512 from rfl,
    show (512#64 : Word) = w 512 from rfl, w, w, w, bv_ofNat_add, Nat.add_comm]

private theorem lfN_l2 {lf : Nat} (hlf : lf < htN 2) :
    w lf + 512#64 = w (HtS.lfN 2 lf) := by
  have hs : shallow 2 lf = 0 := if_neg (Nat.not_le.mpr hlf)
  have hi : leafIdx 2 lf = lf := if_neg (Nat.not_le.mpr hlf)
  rw [HtS.lfN, hs, hi, show htHeight 2 - 0 = 9 from rfl, show 2 ^ 9 = 512 from rfl,
    show (512#64 : Word) = w 512 from rfl, w, w, w, bv_ofNat_add, Nat.add_comm]

private theorem lfN_l1 {lf : Nat} (hlf : lf < htN 1) :
    w lf + 32#64 + ((0#64 - if (w lf).ult 960#64 then 1#64 else 0#64) &&& 992#64) =
      w (HtS.lfN 1 lf) := by
  change lf < 992 at hlf
  have hult : (w lf).ult 960#64 = decide (lf < 960) := by
    rw [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega)]; rfl
  rw [hult]
  unfold HtS.lfN shallow leafIdx
  simp only [htDeep, htHeight]
  by_cases h : lf < 960
  · rw [decide_eq_true h, if_pos rfl, if_neg (by omega), if_neg (by omega),
      show ((0#64 - 1#64 : Word) &&& 992#64) = w 992 from rfl,
      show (32#64 : Word) = w 32 from rfl, w, w, w, w, bv_ofNat_add, bv_ofNat_add]
    congr 1; omega
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega),
      show ((0#64 - 0#64 : Word) &&& 992#64) = 0#64 from rfl, BitVec.add_zero,
      show (32#64 : Word) = w 32 from rfl, w, w, w, bv_ofNat_add]
    congr 1; omega

private theorem lfN_l3 {lf : Nat} (hlf : lf < htN 3) :
    w lf + 100#64 + ((0#64 - if (w lf).ult 312#64 then 1#64 else 0#64) &&& 412#64) =
      w (HtS.lfN 3 lf) := by
  change lf < 412 at hlf
  have hult : (w lf).ult 312#64 = decide (lf < 312) := by
    rw [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega)]; rfl
  rw [hult]
  unfold HtS.lfN shallow leafIdx
  simp only [htDeep, htHeight]
  by_cases h : lf < 312
  · rw [decide_eq_true h, if_pos rfl, if_neg (by omega), if_neg (by omega),
      show ((0#64 - 1#64 : Word) &&& 412#64) = w 412 from rfl,
      show (100#64 : Word) = w 100 from rfl, w, w, w, w, bv_ofNat_add, bv_ofNat_add]
    congr 1; omega
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega),
      show ((0#64 - 0#64 : Word) &&& 412#64) = 0#64 from rfl, BitVec.add_zero,
      show (100#64 : Word) = w 100 from rfl, w, w, w, bv_ofNat_add]
    congr 1; omega

private def HeapRoom (heap l : Nat) : Prop :=
  0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (htHeight l + 1) ≤ MEMORY_BYTES

private theorem heap3_room : HeapRoom 0x20000 3 := by
  unfold HeapRoom htHeight MEMORY_BYTES; decide

private theorem heap_retry_room {l k : Nat} (hl : l < 3) (hk : k < 26) :
    HeapRoom (Retry.heap l k) l := by
  unfold HeapRoom Retry.heap Retry.base SFit.retry MEMORY_BYTES
  interval_cases l <;> simp only [htHeight, ite_true, ite_false, Nat.reduceEqDiff] <;> omega

private theorem heap_sub0 {k : Nat} (hk : k < 26) :
    w (Retry.recordAt 0 k) + (18446744073709420544#64 : Word) = w (Retry.heap 0 k) := by
  have hneg : (18446744073709420544#64 : Word) = -w 0x20000 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, w, w, w]
  unfold Retry.recordAt Retry.heap Retry.base SFit.retry
  simp only [ite_true]
  exact (bv_ofNat_sub (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))

private theorem heap_sub1 {k : Nat} (hk : k < 26) :
    w (Retry.recordAt 1 k) + (18446744073709453056#64 : Word) = w (Retry.heap 1 k) := by
  have hneg : (18446744073709453056#64 : Word) = -w 0x18100 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, w, w, w]
  unfold Retry.recordAt Retry.heap Retry.base SFit.retry
  simp only [ite_true, ite_false, Nat.reduceEqDiff]
  exact (bv_ofNat_sub (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))

private theorem heap_sub2 {k : Nat} (hk : k < 26) :
    w (Retry.recordAt 2 k) + (18446744073709518336#64 : Word) = w (Retry.heap 2 k) := by
  have hneg : (18446744073709518336#64 : Word) = -w 0x8200 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, w, w, w]
  unfold Retry.recordAt Retry.heap Retry.base SFit.retry
  simp only [ite_false, Nat.reduceEqDiff]
  exact (bv_ofNat_sub (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))

private theorem pathAt_of_pair {s : MachineState} (p : HTPos) {l heap : Nat} {q : VT × VT}
    (hl : l < 4) (hp : PairAt s (w heap) (htShape l) q) :
    HtS.PathAt s (w heap) (HtS.lfN l (p.leafAt l)) (pathLen l (p.leafAt l))
      (authPath l (p.leafAt l) q) := by
  have hlf := HtS.leaf_bound p hl
  obtain ⟨he, hw, hlen⟩ := HtS.route_ok l hl _ hlf
  obtain ⟨_, _, h8, _⟩ := lfN_bounds hl hlf
  have hne : leafRoute l (p.leafAt l) ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have H := HtS.open_at hp he hne
  rwa [hw, hlen] at H

private theorem pathAt_frame {s t : MachineState} {heap e n : Nat} {o : List Node × Nat}
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t)
    (hlo : 0x20000 ≤ heap) (hhi : heap + 32 * 2 ^ (n + 1) ≤ MEMORY_BYTES)
    (he : e < 2 ^ (n + 1)) (hfree : ∀ r ∈ rs, r.2 ≤ 0x20000 ∨ MEMORY_BYTES ≤ r.1)
    (hp : HtS.PathAt s (w heap) e n o) : HtS.PathAt t (w heap) e n o := by
  have keep (off : Nat) (hoff : off + 8 ≤ 32 * 2 ^ (n + 1)) :
      t.getMem (w heap + w off) = s.getMem (w heap + w off) := by
    rw [w, w, bv_ofNat_add]
    apply hm
    intro r hr
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]
    have := hfree r hr; omega
  refine ⟨hp.len, hp.mer, fun j hj => ?_, ?_⟩
  · have hdiv : e / 2 ^ j < 2 ^ (n + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) he
    have hxor : e / 2 ^ j ^^^ 1 < 2 ^ (n + 1) :=
      Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
    have hsib := hp.sib j hj
    refine ⟨(keep _ (by omega)).trans hsib.1, ?_, ?_⟩
    · have := keep (32 * (e / 2 ^ j ^^^ 1) + 8) (by omega)
      rw [show w (32 * (e / 2 ^ j ^^^ 1) + 8) = w (32 * (e / 2 ^ j ^^^ 1)) + 8#64 from
        (bv_ofNat_add _ 8).symm, ← BitVec.add_assoc] at this
      exact this.trans hsib.2.1
    · have := keep (32 * (e / 2 ^ j ^^^ 1) + 16) (by omega)
      rw [show w (32 * (e / 2 ^ j ^^^ 1) + 16) = w (32 * (e / 2 ^ j ^^^ 1)) + 16#64 from
        (bv_ofNat_add _ 16).symm, ← BitVec.add_assoc] at this
      exact this.trans hsib.2.2
  · exact (keep (32 * e + 24) (by omega)).trans hp.non

/-! ### Path copy loop (`blkLoop`, Yukon R-g: at 0x1ac8) -/

private theorem loop_step {im : Image} (hl : CodeAt im 0x1ac8 hlpPathLoop)
    {s : MachineState} {heap e n j slot : Nat} {o : List Node × Nat}
    (hroom : 0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (n + 1) ≤ MEMORY_BYTES)
    (helo : 2 ^ n ≤ e) (hehi : e < 2 ^ (n + 1)) (hn : n ≤ 10)
    (hj : j + 1 < n) (hslot : slot < 37)
    (hpath : HtS.PathAt s (w heap) e n o)
    (hp : s.pc = 0x1ac8#64) (h13 : s.getReg .x13 = w heap) (h15 : s.getReg .x15 = 32#64) (h16 : s.getReg .x16 = 1#64)
    (h18 : s.getReg .x18 = w (e / 2 ^ (j + 1))) (h19 : s.getReg .x19 = w (mnodeA slot)) :
    ∃ u, Steps im s 12 12 u ∧
      u.pc = (if j + 2 = n then 0x1af8#64 else 0x1ac8#64) ∧
      u.getReg .x18 = w (e / 2 ^ (j + 2)) ∧
      u.getReg .x19 = w (mnodeA (slot + 1)) ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x18, .x19] s u ∧
      NodeAt u (w (mnodeA slot)) (o.1.getD (j + 1) 0) ∧
      MemEqOutside [(mnodeA slot, mnodeA (slot + 1))] s u := by
  have hpow : 2 ^ (n + 1) ≤ 2048 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n + 1 ≤ 11)).trans (by decide)
  have hcur_lt : e / 2 ^ (j + 1) < 2 ^ (n + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hehi
  have hxor_lt : e / 2 ^ (j + 1) ^^^ 1 < 2 ^ (n + 1) :=
    Nat.xor_lt_two_pow hcur_lt (Nat.one_lt_two_pow (by omega))
  have hsrc : w heap + ((w (e / 2 ^ (j + 1)) ^^^ 1#64) <<< 5) =
      w (heap + 32 * (e / 2 ^ (j + 1) ^^^ 1)) := by
    rw [bv_xor1 (by omega), w, bv_shl_ofNat_eq _ 5 (by decide) (by omega),
      show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm, bv_ofNat_add]
  have hsrc_split : w (heap + 32 * (e / 2 ^ (j + 1) ^^^ 1)) =
      w heap + w (32 * (e / 2 ^ (j + 1) ^^^ 1)) := (bv_ofNat_add _ _).symm
  have hsr : w (e / 2 ^ (j + 1)) >>> 1 = w (e / 2 ^ (j + 2)) := by
    rw [w, bv_shr_ofNat_eq _ 1 (by omega), Nat.div_div_eq_div_mul, ← pow_add]
  have hdst_next : w (mnodeA slot) + 32#64 = w (mnodeA (slot + 1)) := by
    rw [show (32#64 : Word) = w 32 from rfl, w, w, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold mnodeA; omega)
  have hma_lt : mnodeA slot + 32 ≤ 0x3540 := by unfold mnodeA; omega
  have hmem_hi : heap + 32 * (e / 2 ^ (j + 1) ^^^ 1) + 24 ≤ MEMORY_BYTES := by omega
  have hob : blkLoop.res.obligs s := by
    simp only [Result.obligs, blkLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, h13, h18, h19, sh5, hsrc, BitVec.add_zero]
    rw [show (8#64 : Word) = w 8 from rfl, show (16#64 : Word) = w 16 from rfl,
      w, w, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply accessValid_of_align8 <;>
      unfold mnodeA MEMORY_BYTES at * <;> omega
  have hst := symRun_sound blkLoop (loop_code hl) s hp hob
  set u := blkLoop.res.toState s
  have hpc : u.pc = if j + 2 = n then 0x1af8#64 else 0x1ac8#64 := by
    have h1 : (w (e / 2 ^ (j + 2)) = 1#64) ↔ (j + 2 = n) := by
      have hdiv : e / 2 ^ (j + 2) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hbv : (w (e / 2 ^ (j + 2)) = 1#64) ↔ (e / 2 ^ (j + 2) = 1) := by
        rw [← BitVec.toNat_inj, w, bv_ofNat_toNat_of_lt hdiv]; rfl
      exact hbv.trans (div_pow_eq_one_iff helo hehi (by omega))
    simp only [u, Result.toState_pc, blkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
      h16, h18, sh1, hsr, bne_iff_ne, ne_eq, h1]
    by_cases heq : j + 2 = n
    · rw [if_pos heq, if_neg (by omega)]
    · rw [if_neg heq, if_pos heq]
  have hsib := hpath.sib (j + 1) hj
  have hne01 : w (mnodeA slot) ≠ w (mnodeA slot) + 8#64 := by
    rw [show (8#64 : Word) = w 8 from rfl, w, bv_ofNat_add]; exact bv_ne_of_lt (by omega) (by omega) (by omega)
  have hne02 : w (mnodeA slot) ≠ w (mnodeA slot) + 16#64 := by
    rw [show (16#64 : Word) = w 16 from rfl, w, bv_ofNat_add]; exact bv_ne_of_lt (by omega) (by omega) (by omega)
  have hne12 : w (mnodeA slot) + 8#64 ≠ w (mnodeA slot) + 16#64 := by
    rw [show (8#64 : Word) = w 8 from rfl, show (16#64 : Word) = w 16 from rfl, w, bv_ofNat_add, bv_ofNat_add]
    exact bv_ne_of_lt (by omega) (by omega) (by omega)
  have hnode : NodeAt u (w (mnodeA slot)) (o.1.getD (j + 1) 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [u, Result.toState_getMem, blkLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h13, h18, h19, sh5, hsrc, BitVec.add_zero, hne01, hne02, if_false, if_true, hsrc_split]
      exact hsib.1
    · simp only [u, Result.toState_getMem, blkLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h13, h18, h19, sh5, hsrc, BitVec.add_zero, hne12, if_false, if_true, hsrc_split]
      exact hsib.2.1
    · simp only [u, Result.toState_getMem, blkLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h13, h18, h19, sh5, hsrc, BitVec.add_zero, if_true, hsrc_split]
      exact hsib.2.2
  have hmem : MemEqOutside [(mnodeA slot, mnodeA (slot + 1))] s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hout := ha _ List.mem_cons_self
    simp only [blkLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> rintro rfl
    · simp only [Addr.eval, E.eval, h19] at hout
      rw [show (16#64 : Word) = w 16 from rfl, w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at hout
      unfold mnodeA at hout; omega
    · simp only [Addr.eval, E.eval, h19] at hout
      rw [show (8#64 : Word) = w 8 from rfl, w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at hout
      unfold mnodeA at hout; omega
    · simp only [Addr.eval, E.eval, h19, BitVec.add_zero] at hout
      rw [w, bv_ofNat_toNat_of_lt (by omega)] at hout
      unfold mnodeA at hout; omega
  refine ⟨u, hst, hpc, ?_, ?_, SymState.regsPreserved rfl s _, hnode, hmem⟩
  · simp only [u, Result.toState_getReg, blkLoop.res, RegFile.get, E.eval, BinOp.eval, h18, sh1, hsr]
  · simp only [u, Result.toState_getReg, blkLoop.res, RegFile.get, E.eval, BinOp.eval, h19, h15, hdst_next]

private theorem loop_run {im : Image} (hl : CodeAt im 0x1ac8 hlpPathLoop)
    {heap e n : Nat} {o : List Node × Nat}
    (hroom : 0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (n + 1) ≤ MEMORY_BYTES)
    (helo : 2 ^ n ≤ e) (hehi : e < 2 ^ (n + 1)) (hn : n ≤ 10) :
    ∀ (m : Nat) {s : MachineState} {j slot : Nat},
      1 ≤ m → j + m = n - 1 → slot + m ≤ 37 →
      HtS.PathAt s (w heap) e n o →
      s.pc = 0x1ac8#64 → s.getReg .x13 = w heap → s.getReg .x15 = 32#64 → s.getReg .x16 = 1#64 →
      s.getReg .x18 = w (e / 2 ^ (j + 1)) → s.getReg .x19 = w (mnodeA slot) →
      ∃ t, Steps im s (12 * m) (12 * m) t ∧
        t.pc = 0x1af8#64 ∧
        t.getReg .x19 = w (mnodeA (slot + m)) ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x18, .x19] s t ∧
        (∀ d < m, NodeAt t (w (mnodeA (slot + d))) (o.1.getD (j + d + 1) 0)) ∧
        MemEqOutside [(mnodeA slot, mnodeA (slot + m))] s t := by
  intro m
  induction m with
  | zero => intro _ _ _ hm; omega
  | succ m ih =>
    intro s j slot _ hjm hsm hpath hp h13 h15 h16 h18 h19
    obtain ⟨u, st1, upc, u18, u19, ureg, unode, umem⟩ :=
      loop_step hl hroom helo hehi hn (by omega) (by omega) hpath hp h13 h15 h16 h18 h19
    cases m with
    | zero =>
      rw [if_pos (by omega)] at upc
      refine ⟨u, st1, upc, u19, ureg, fun d hd => ?_, umem⟩
      obtain rfl : d = 0 := by omega
      simpa using unode
    | succ m' =>
      rw [if_neg (by omega)] at upc
      have hpath' : HtS.PathAt u (w heap) e n o :=
        pathAt_frame umem hroom.1 hroom.2.2 hehi
          (fun r hr => by rw [List.mem_singleton.1 hr]; left; unfold mnodeA; omega) hpath
      obtain ⟨t, st2, tpc, t19, treg, tnodes, tmem⟩ :=
        ih (s := u) (j := j + 1) (slot := slot + 1) (by omega) (by omega) (by omega)
          hpath' upc ((ureg .x13 (by decide)).trans h13) ((ureg .x15 (by decide)).trans h15) ((ureg .x16 (by decide)).trans h16) u18 u19
      have hsteps : Steps im s (12 * (m' + 2)) (12 * (m' + 2)) t :=
        Steps.of_eq (st1.trans st2) (by omega) (by omega)
      have hmem_all : MemEqOutside [(mnodeA slot, mnodeA (slot + (m' + 2)))] s t := by
        intro a ha
        have hout := ha _ List.mem_cons_self
        have ha1 : a.toNat < mnodeA (slot + 1) ∨ mnodeA (slot + 1 + (m' + 1)) ≤ a.toNat := by
          unfold mnodeA at hout ⊢; omega
        have ha0 : a.toNat < mnodeA slot ∨ mnodeA (slot + 1) ≤ a.toNat := by
          unfold mnodeA at hout ⊢; omega
        exact (tmem a (by simpa using ha1)).trans (umem a (by simpa using ha0))
      refine ⟨t, hsteps, tpc, by rw [show slot + 1 + (m' + 1) = slot + (m' + 2) by omega] at t19; exact t19,
        ureg.trans treg (fun _ h => h) (fun _ h => h), fun d hd => ?_, hmem_all⟩
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        have hkeep (off : Nat) (hoff : off ≤ 16) :
            t.getMem (w (mnodeA slot) + w off) = u.getMem (w (mnodeA slot) + w off) := by
          rw [w, w, bv_ofNat_add]
          apply tmem
          intro r hr
          rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]
          left; unfold mnodeA; omega
        have hk0 := hkeep 0 (by decide)
        rw [show w 0 = 0#64 from rfl, BitVec.add_zero] at hk0
        exact ⟨hk0.trans unode.1,
          (hkeep 8 (by decide)).trans unode.2.1, (hkeep 16 (by decide)).trans unode.2.2⟩
      | succ d' =>
        have := tnodes d' (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this


private def subWrites (l slot0 len : Nat) : List (Nat × Nat) :=
  [(0x1a20 + 8 * l, 0x1a20 + 8 * (l + 1)),
   (0x10a0 + 16 * l, 0x10a0 + 16 * (l + 1)),
   (mnodeA slot0, mnodeA (slot0 + len))]

private theorem open_path_run {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    (hloop : CodeAt im 0x1ac8 hlpPathLoop) (hstub : CodeAt im 0x1cc0 sibStubWords) (hmid : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords)
    (hhead : CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead) (hcarry : CodeAt im 0x4cb8 carryCode)
    {s : MachineState} {p : HTPos} {l heap slot0 : Nat} {q : VT × VT} {o : LayerOut}
    {retPC : Word}
    (hl : l < 4) (hroom : HeapRoom heap l)
    (hslot : slot0 + (pathLen l (p.leafAt l) - 1) ≤ 37)
    (hpath0 : HtS.PathAt s (w heap) (HtS.lfN l (p.leafAt l)) (pathLen l (p.leafAt l))
      (authPath l (p.leafAt l) q))
    (hpath_eq : o.path = (authPath l (p.leafAt l) q).1)
    (hnon_eq : o.nonce = (authPath l (p.leafAt l) q).2)
    (hp : s.pc = pcP 57) (hret : retPC &&& ~~~1#64 = retPC)
    (h8 : s.getReg .x8 = Carry.remSlot l) (h9 : s.getReg .x9 = w heap)
    (h13 : s.getReg .x13 = w (htCarryT l))
    (h18 : s.getReg .x18 = w (HtS.lfN l (p.leafAt l)))
    (h19 : s.getReg .x19 = w (mnodeA slot0))
    (h20 : s.getReg .x20 = w (0x1a20 + 8 * l))
    (h21 : s.getReg .x21 = retPC) :
    ∃ t k c, k ≤ 700 ∧ c ≤ 700 ∧ Steps im s k c t ∧
      t.pc = retPC ∧
      t.getReg .x8 = Carry.remSlot (l + 1) ∧
      t.getReg .x19 = w (mnodeA (slot0 + (pathLen l (p.leafAt l) - 1))) ∧
      t.getReg .x20 = w (0x1a20 + 8 * (l + 1)) ∧
      t.getReg .x22 = s.getReg .x22 ∧
      t.getReg .x23 = s.getReg .x23 ∧
      NonceAt t l o.nonce ∧
      W2At t (ADDR_CARRY + w (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1 ∧
      (∀ j < pathLen l (p.leafAt l) - 1,
        NodeAt t (w (mnodeA (slot0 + j))) (o.path.getD (j + 1) 0)) ∧
      MemEqOutside (subWrites l slot0 (pathLen l (p.leafAt l) - 1)) s t := by
  set lf := p.leafAt l
  set e := HtS.lfN l lf
  set n := pathLen l lf
  have hlf : lf < htN l := HtS.leaf_bound p hl
  obtain ⟨helo, hehi, hn8, hnle⟩ : 2 ^ n ≤ e ∧ e < 2 ^ (n + 1) ∧ 8 ≤ n ∧ n ≤ htHeight l :=
    lfN_bounds hl hlf
  have hpow_le : 2 ^ (n + 1) ≤ 2 ^ (htHeight l + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hht_le : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hpow_2048 : 2 ^ (n + 1) ≤ 2048 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n + 1 ≤ 11)).trans (by decide)
  have hroom_n : 0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (n + 1) ≤ MEMORY_BYTES :=
    ⟨hroom.1, hroom.2.1, by have := hroom.2.2; omega⟩
  have hnon_src : w heap + (w e <<< 5) = w (heap + 32 * e) := by
    rw [w, bv_shl_ofNat_eq _ 5 (by decide) (by omega), show (2 : Nat) ^ 5 = 32 from rfl,
      Nat.mul_comm, bv_ofNat_add]
  have hob1 : blkNonce.res.obligs s := by
    simp only [Result.obligs, blkNonce.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, h9, h18, h20, sh5, hnon_src, BitVec.add_zero]
    rw [show (24#64 : Word) = w 24 from rfl, w, bv_ofNat_add]
    exact ⟨accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega),
      accessValid_of_align8 (by omega) (by omega)⟩
  have st1 := step_blk blkNonce hc hpb (by decide) hp hob1
  set s1 := blkNonce.res.toState s
  have s1_pc : s1.pc = 0x1d00#64 := rfl
  have s1_reg : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved rfl s _
  have s1_mem : MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * (l + 1))] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hout := ha _ List.mem_cons_self
    rw [List.mem_singleton.1 hkv]
    rintro rfl
    simp only [Addr.eval, E.eval, h20, BitVec.add_zero] at hout
    rw [w, bv_ofNat_toNat_of_lt (by omega)] at hout
    omega
  have s1_non : NonceAt s1 l o.nonce := by
    have haddr : ADDR_SMALL_DIGS + w (8 * (4 + l)) = w (0x1a20 + 8 * l) := by
      rw [show ADDR_SMALL_DIGS = w 0x1a00 from rfl, w, w, bv_ofNat_add]; congr 1; omega
    have hsrc24 : w (heap + 32 * e) + 24#64 = w heap + w (32 * e + 24) := by
      rw [show (24#64 : Word) = w 24 from rfl, w, w, w, bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
    rw [NonceAt, haddr]
    simp only [s1, Result.toState_getMem, blkNonce.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h9, h18, h20, sh5, hnon_src, BitVec.add_zero, if_true, hsrc24, hnon_eq]
    exact hpath0.non
  have hpath1 : HtS.PathAt s1 (w heap) e n (authPath l lf q) :=
    pathAt_frame s1_mem hroom_n.1 hroom_n.2.2 hehi
      (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega) hpath0
  have hxor0_lt : e ^^^ 1 < 2 ^ (n + 1) :=
    Nat.xor_lt_two_pow hehi (Nat.one_lt_two_pow (by omega))
  have hsib0_src : w heap + ((w e ^^^ 1#64) <<< 5) = w (heap + 32 * (e ^^^ 1)) := by
    rw [bv_xor1 (by omega), w, bv_shl_ofNat_eq _ 5 (by decide) (by omega),
      show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm, bv_ofNat_add]
  have hsib0_split : w (heap + 32 * (e ^^^ 1)) = w heap + w (32 * (e ^^^ 1)) :=
    (bv_ofNat_add _ _).symm
  have s1_x9 : s1.getReg .x9 = w heap := (s1_reg .x9 (by decide)).trans h9
  have s1_x18 : s1.getReg .x18 = w e := (s1_reg .x18 (by decide)).trans h18
  have hob2 : blkSib0.res.obligs s1 := by
    simp only [Result.obligs, blkSib0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, s1_x9, s1_x18, sh5, hsib0_src, BitVec.add_zero]
    apply accessValid_of_align8 <;> unfold MEMORY_BYTES at * <;> omega
  have st2a := symRun_sound blkSib0 (head_code hhead) s1 s1_pc hob2
  set s2a := blkSib0.res.toState s1
  have s2a_pc : s2a.pc = 0x2308#64 := rfl
  have s2a_reg : RegsPreserved [.x5, .x10, .x20] s1 s2a := SymState.regsPreserved rfl s1 _
  have s2a_x20 : s2a.getReg .x20 = w (0x1a20 + 8 * (l + 1)) := by
    simp only [s2a, Result.toState_getReg, blkSib0.res, RegFile.get, E.eval, BinOp.eval,
      (s1_reg .x20 (by decide)).trans h20]
    rw [show (8#64 : Word) = w 8 from rfl, w, w, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have s2a_x5 : s2a.getReg .x5 = w (heap + 32 * (e ^^^ 1)) := by
    simp only [s2a, Result.toState_getReg, blkSib0.res, RegFile.get, E.eval, BinOp.eval,
      s1_x9, s1_x18, sh5, hsib0_src]
  have hob2b : blkSib0b.res.obligs s2a := by
    simp only [Result.obligs, blkSib0b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, s2a_x5]
    rw [show (8#64 : Word) = w 8 from rfl, show (16#64 : Word) = w 16 from rfl, w, bv_ofNat_add, bv_ofNat_add]
    refine ⟨?_, ?_⟩ <;> apply accessValid_of_align8 <;> unfold MEMORY_BYTES at * <;> omega
  have st2b := symRun_sound blkSib0b (mid_code hmid) s2a s2a_pc hob2b
  have st2 := st2a.trans st2b
  set s2 := blkSib0b.res.toState s2a
  have s2_pc : s2.pc = 0x4cb8#64 := rfl
  have s2b_reg : RegsPreserved [.x1, .x5, .x11, .x12] s2a s2 := SymState.regsPreserved rfl s2a _
  have s2_reg : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x20] s1 s2 :=
    s2a_reg.trans s2b_reg (by decide) (by decide)
  have s2_x20 : s2.getReg .x20 = w (0x1a20 + 8 * (l + 1)) := (s2b_reg .x20 (by decide)).trans s2a_x20
  have s2_mem : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have s2_ra : s2.getReg .x1 &&& ~~~1#64 = 0x231c#64 := by
    simp only [s2, Result.toState_getReg, blkSib0b.res, RegFile.get, E.eval]; decide
  have s2_node : NodeRegs s2 .x10 .x11 .x12 (o.path.getD 0 0) := by
    have hsib := hpath1.sib 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hsib
    rw [hpath_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [s2b_reg .x10 (by decide)]
      simp only [s2a, Result.toState_getReg, blkSib0.res, RegFile.get, E.eval, BinOp.eval,
        s1_x9, s1_x18, sh5, hsib0_src, hsib0_split]; exact hsib.1
    · simp only [s2, Result.toState_getReg, blkSib0b.res, RegFile.get, E.eval, BinOp.eval, s2a_x5]
      rw [hsib0_split]
      exact (SymState.memEq_of_nil rfl s1 _ _).trans hsib.2.1
    · simp only [s2, Result.toState_getReg, blkSib0b.res, RegFile.get, E.eval, BinOp.eval, s2a_x5]
      rw [hsib0_split]
      exact (SymState.memEq_of_nil rfl s1 _ _).trans hsib.2.2
  obtain ⟨s3, k3, c3, hk3, hc3, st3, s3_pc, s3_rem, _, s3_reg, s3_mem_raw⟩ :=
    Carry.rem_run (o := o) hcarry (code_putRem hmid) hl s2_pc s2_ra
      ((s2_reg .x8 (by decide)).trans ((s1_reg .x8 (by decide)).trans h8))
      s2_node
      ((s2_reg .x13 (by decide)).trans ((s1_reg .x13 (by decide)).trans h13))
  have s3_mem : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * (l + 1))] s2 s3 := by
    intro a ha
    have hout := ha _ List.mem_cons_self
    apply s3_mem_raw a
    · rintro rfl
      have hrem : (Carry.remSlot l).toNat = 0x10a0 + 16 * l := by
        unfold Carry.remSlot; rw [show ADDR_CARRY = w 0x1090 from rfl, w, w, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hrem] at hout; omega
    · rintro rfl
      have hrem8 : (Carry.remSlot l + 8#64).toNat = 0x10a0 + 16 * l + 8 := by
        unfold Carry.remSlot; rw [show ADDR_CARRY = w 0x1090 from rfl, show (8#64 : Word) = w 8 from rfl,
          w, w, bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hrem8] at hout; omega
  have s3_pc' : s3.pc = 0x2324#64 := s3_pc.trans (by decide)
  have st4 := symRun_sound blkPost (post_code hmid) s3 s3_pc' trivial
  set s4 := blkPost.res.toState s3
  have s4_pc : s4.pc = 0x2330#64 := rfl
  have s4_reg : RegsPreserved [.x7, .x8, .x16, .x18] s3 s4 := SymState.regsPreserved rfl s3 _
  have s4_mem : ∀ a, s4.getMem a = s3.getMem a := fun _ => rfl
  have s3_x8 : s3.getReg .x8 = Carry.remSlot l :=
    (s3_reg .x8 (by decide)).trans ((s2_reg .x8 (by decide)).trans ((s1_reg .x8 (by decide)).trans h8))
  have s3_x18 : s3.getReg .x18 = w e :=
    (s3_reg .x18 (by decide)).trans ((s2_reg .x18 (by decide)).trans s1_x18)
  have s4_x8 : s4.getReg .x8 = Carry.remSlot (l + 1) := by
    simp only [s4, Result.toState_getReg, blkPost.res, RegFile.get, E.eval, BinOp.eval, s3_x8]
    unfold Carry.remSlot
    rw [show (16#64 : Word) = w 16 from rfl, BitVec.add_assoc, w, w, bv_ofNat_add]
    exact congrArg (ADDR_CARRY + BitVec.ofNat 64 ·) (by omega)
  have s4_x18 : s4.getReg .x18 = w (e / 2 ^ 1) := by
    simp only [s4, Result.toState_getReg, blkPost.res, RegFile.get, E.eval, BinOp.eval, s3_x18, sh1]
    rw [w, bv_shr_ofNat_eq _ 1 (by omega)]
  have s4_x16 : s4.getReg .x16 = 1#64 := rfl
  have hpath4 : HtS.PathAt s4 (w heap) e n (authPath l lf q) :=
    pathAt_frame (fun a ha => (s4_mem a).trans ((s3_mem a ha).trans (s2_mem a)))
      hroom_n.1 hroom_n.2.2 hehi
      (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega) hpath1
  -- Yukon R-g + P6d: word 76 jumps to 4w stub @ 0x1cc0 then sibCopySub @ 0x1ac8
  have stJ0 := symRun_sound blkJump (jump_code hmid) s4 s4_pc trivial
  have stJ1 := symRun_sound blkStub hstub (blkJump.res.toState s4) rfl trivial
  have stJ := stJ0.trans stJ1
  set s4' := blkStub.res.toState (blkJump.res.toState s4)
  have gJ0 : RegsPreserved [] s4 (blkJump.res.toState s4) := SymState.regsPreserved rfl s4 _
  have gJ1 : RegsPreserved [.x1, .x13, .x15] (blkJump.res.toState s4) s4' := SymState.regsPreserved rfl _ _
  have gJ : RegsPreserved [.x1, .x13, .x15] s4 s4' := gJ0.trans gJ1 (by decide) (by decide)
  have mJ : ∀ a, s4'.getMem a = s4.getMem a := fun _ => rfl
  have hpathJ : HtS.PathAt s4' (w heap) e n (authPath l lf q) :=
    pathAt_frame (rs := []) (fun a _ => mJ a) hroom_n.1 hroom_n.2.2 hehi (fun r hr => by simp at hr) hpath4
  have s4'_x13 : s4'.getReg .x13 = w heap :=
    ((s4_reg .x9 (by decide)).trans ((s3_reg .x9 (by decide)).trans ((s2_reg .x9 (by decide)).trans s1_x9)))
  have s4'_x1 : s4'.getReg .x1 = retPC :=
    ((s4_reg .x21 (by decide)).trans ((s3_reg .x21 (by decide)).trans ((s2_reg .x21 (by decide)).trans ((s1_reg .x21 (by decide)).trans h21))))
  obtain ⟨s5, st5, s5_pc, s5_x19, s5_reg0, s5_nodes, s5_mem0⟩ :=
    loop_run hloop hroom_n helo hehi (by omega) (n - 1) (s := s4') (j := 0) (slot := slot0)
      (by omega) (by omega) hslot hpathJ rfl s4'_x13 rfl
      ((gJ .x16 (by decide)).trans s4_x16)
      ((gJ .x18 (by decide)).trans s4_x18)
      ((gJ .x19 (by decide)).trans ((s4_reg .x19 (by decide)).trans ((s3_reg .x19 (by decide)).trans
        ((s2_reg .x19 (by decide)).trans ((s1_reg .x19 (by decide)).trans h19)))))
  have s5_mem : MemEqOutside [(mnodeA slot0, mnodeA (slot0 + (n - 1)))] s4 s5 :=
    fun a h => (s5_mem0 a h).trans (mJ a)
  have s5_reg : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x15, .x18, .x19] s4 s5 :=
    gJ.trans s5_reg0 (by decide) (by decide)
  have st6 := symRun_sound blkRet (ret_code hloop) s5 s5_pc trivial
  set t := blkRet.res.toState s5
  have keep_callee (r : Reg) (hr : r ∈ [.x20, .x21, .x22, .x23]) :
      s5.getReg r = s2.getReg r := by
    have c1 : r ∉ [.x1, .x5, .x10, .x11, .x12, .x13, .x15, .x18, .x19] := by
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rw [List.mem_singleton.mp hr]; decide
    have c2 : r ∉ [.x7, .x8, .x16, .x18] := by
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rw [List.mem_singleton.mp hr]; decide
    have c3 : r ∉ callerClob := by
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rw [List.mem_singleton.mp hr]; decide
    exact (s5_reg r c1).trans ((s4_reg r c2).trans (s3_reg r c3))
  have t_pc : t.pc = retPC := by
    simp only [t, Result.toState_pc, blkRet.res, E.eval, BinOp.eval]
    rw [s5_reg0 .x1 (by decide), s4'_x1]
    change retPC &&& ~~~1#64 = retPC
    exact hret
  have t_reg : ∀ r, t.getReg r = s5.getReg r := fun r => by cases r <;> rfl
  have t_mem : ∀ a, t.getMem a = s5.getMem a := fun _ => rfl
  have hmem_all : MemEqOutside (subWrites l slot0 (n - 1)) s t := by
    intro a ha
    have ha0 := ha (0x1a20 + 8 * l, 0x1a20 + 8 * (l + 1)) (by simp [subWrites])
    have ha1 := ha (0x10a0 + 16 * l, 0x10a0 + 16 * (l + 1)) (by simp [subWrites])
    have ha2 := ha (mnodeA slot0, mnodeA (slot0 + (n - 1))) (by simp [subWrites])
    rw [t_mem, s5_mem a (by simpa using ha2), s4_mem, s3_mem a (by simpa using ha1),
      s2_mem, s1_mem a (by simpa using ha0)]
  have t_non : NonceAt t l o.nonce := by
    rw [NonceAt]
    have haddr : ADDR_SMALL_DIGS + w (8 * (4 + l)) = w (0x1a20 + 8 * l) := by
      rw [show ADDR_SMALL_DIGS = w 0x1a00 from rfl, w, w, bv_ofNat_add]; congr 1; omega
    rw [haddr, t_mem, s5_mem, s4_mem, s3_mem, s2_mem]
    · rw [← haddr]; exact s1_non
    · intro r hr; rw [List.mem_singleton.1 hr, w, bv_ofNat_toNat_of_lt (by omega)]; right; omega
    · intro r hr; rw [List.mem_singleton.1 hr, w, bv_ofNat_toNat_of_lt (by omega)]; left; unfold mnodeA; omega
  have t_rem : W2At t (ADDR_CARRY + w (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1 := by
    have hkeep (off : Nat) (hoff : off ≤ 8) :
        t.getMem (ADDR_CARRY + w (16 * (l + 1)) + w off) =
          s3.getMem (ADDR_CARRY + w (16 * (l + 1)) + w off) := by
      rw [t_mem, s5_mem, s4_mem]
      intro r hr
      rw [List.mem_singleton.1 hr, show ADDR_CARRY = w 0x1090 from rfl, w, w, w,
        bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      left; unfold mnodeA; omega
    have hk0 := hkeep 0 (by decide)
    rw [show w 0 = 0#64 from rfl, BitVec.add_zero] at hk0
    exact ⟨hk0.trans s3_rem.1, (hkeep 8 (by decide)).trans s3_rem.2⟩
  refine ⟨t, 5 + (6 + 5) + k3 + 3 + 5 + 12 * (n - 1) + 1, 5 + (6 + 5) + c3 + 3 + 5 + 12 * (n - 1) + 1,
    by omega, by omega,
    Steps.of_eq ((((((st1.trans st2).trans st3).trans st4).trans stJ).trans st5).trans st6)
      (by simp [blkNonce.res, blkSib0.res, blkSib0b.res, blkPost.res, blkJump.res, blkStub.res, blkRet.res])
      (by simp [blkNonce.res, blkSib0.res, blkSib0b.res, blkPost.res, blkJump.res, blkStub.res, blkRet.res]),
    t_pc,
    (t_reg .x8).trans ((s5_reg .x8 (by decide)).trans s4_x8),
    (t_reg .x19).trans s5_x19,
    (t_reg .x20).trans ((keep_callee .x20 (by decide)).trans s2_x20),
    (t_reg .x22).trans ((keep_callee .x22 (by decide)).trans ((s2_reg .x22 (by decide)).trans (s1_reg .x22 (by decide)))),
    (t_reg .x23).trans ((keep_callee .x23 (by decide)).trans ((s2_reg .x23 (by decide)).trans (s1_reg .x23 (by decide)))),
    t_non, t_rem, fun j hj => ?_, hmem_all⟩
  have hn' := s5_nodes j hj
  rw [Nat.zero_add, ← hpath_eq] at hn'
  exact ⟨(t_mem _).trans hn'.1, (t_mem _).trans hn'.2.1, (t_mem _).trans hn'.2.2⟩


private def actualWrites (p : HTPos) : List (Nat × Nat) :=
  [(0x1070, 0x1090), (0x10a0, 0x10e0), (0x1a20, 0x1a40), (mnodeA p.uLog, mnodeA 37)]

private theorem actualWrites_sub_pathWrites (p : HTPos) :
    ∀ a : Word, (∀ r ∈ pathWrites p, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
      ∀ r ∈ actualWrites p, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  intro a ha r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ha _ (by simp [pathWrites])

private theorem subWrites_sub_actualWrites (p : HTPos) {l : Nat} (hl : l < 4) :
    ∀ a : Word, (∀ r ∈ actualWrites p, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
      ∀ r ∈ subWrites l (laySlot p l) (pathLen l (p.leafAt l) - 1),
        a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  obtain ⟨ls0, ls1, ls2, ls3, ls4, h01, h12, h23, h34⟩ := laySlot_facts p
  have hlo : p.uLog ≤ laySlot p l := by interval_cases l <;> omega
  have hhi : laySlot p l + (pathLen l (p.leafAt l) - 1) ≤ 37 := by interval_cases l <;> omega
  intro a ha r hr
  simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have := ha (0x1a20, 0x1a40) (by simp [actualWrites]); omega
  · have := ha (0x10a0, 0x10e0) (by simp [actualWrites]); omega
  · have := ha (mnodeA p.uLog, mnodeA 37) (by simp [actualWrites]); unfold mnodeA at this ⊢; omega

private theorem actualWrites_lt_20000 (p : HTPos) :
    ∀ r ∈ actualWrites p, r.2 ≤ 0x20000 ∨ MEMORY_BYTES ≤ r.1 := by
  intro r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> left <;> simp only [mnodeA] <;> omega

private theorem actualWrites_keep_leaf {s t : MachineState} {p : HTPos} {l : Nat}
    (hl : l < 4) (hm : MemEqOutside (actualWrites p) s t) :
    t.getMem (ADDR_POS + w (8 + 8 * l)) = s.getMem (ADDR_POS + w (8 + 8 * l)) := by
  apply hm
  rw [show ADDR_POS = w 0x10e0 from rfl, w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
  have hlg := FtsSignP.uLog_mem p
  intro r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega

private theorem actualWrites_keep_slot {s t : MachineState} {p : HTPos} {l : Fin 3}
    (hm : MemEqOutside (actualWrites p) s t) :
    t.getMem (Carry.slot l.castSucc) = s.getMem (Carry.slot l.castSucc) := by
  apply hm
  have haddr : (Carry.slot l.castSucc).toNat = 0x1a048 + 8 * l.val := by fin_cases l <;> rfl
  rw [haddr]
  have hlg := FtsSignP.uLog_mem p
  intro r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega

private theorem pathMem_keep {s t : MachineState} {p : HTPos} {l l' : Nat} {o : LayerOut}
    (hl : l < l') (hl' : l' < 4)
    (hm : MemEqOutside (subWrites l' (laySlot p l') (pathLen l' (p.leafAt l') - 1)) s t)
    (hp : PathMem s p l o) : PathMem t p l o := by
  have hl4 : l < 4 := by omega
  obtain ⟨ls0, ls1, ls2, ls3, ls4, h01, h12, h23, h34⟩ := laySlot_facts p
  have hend : laySlot p l + (pathLen l (p.leafAt l) - 1) ≤ laySlot p l' := by
    interval_cases l <;> interval_cases l' <;> omega
  have h37 : laySlot p l' + (pathLen l' (p.leafAt l') - 1) ≤ 37 := by
    interval_cases l' <;> omega
  have hctr_addr : ADDR_CTRS + w (8 * l) = w (0x1070 + 8 * l) := by
    rw [show ADDR_CTRS = w 0x1070 from rfl, w, w, bv_ofNat_add]
  have hnon_addr : ADDR_SMALL_DIGS + w (8 * (4 + l)) = w (0x1a20 + 8 * l) := by
    rw [show ADDR_SMALL_DIGS = w 0x1a00 from rfl, w, w, bv_ofNat_add]; congr 1; omega
  have hrem_addr : ADDR_CARRY + w (16 * (l + 1)) = w (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = w 0x1090 from rfl, w, w, bv_ofNat_add]; congr 1; omega
  have hrem8_addr : ADDR_CARRY + w (16 * (l + 1)) + 8#64 = w (0x10a0 + 16 * l + 8) := by
    rw [hrem_addr, show (8#64 : Word) = w 8 from rfl, w, w, bv_ofNat_add]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun j hj => ?_⟩
  · rw [hctr_addr]; refine (hm _ ?_).trans (by rw [← hctr_addr]; exact hp.ctr)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · rw [NonceAt, hnon_addr]; refine (hm _ ?_).trans (by rw [← hnon_addr]; exact hp.nonce)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · rw [hrem_addr]; refine (hm _ ?_).trans (by rw [← hrem_addr]; exact hp.rem.1)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · rw [hrem8_addr]; refine (hm _ ?_).trans (by rw [← hrem8_addr]; exact hp.rem.2)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · have hn := hp.path j hj
    have keep (off : Nat) (hoff : off ≤ 16) :
        t.getMem (w (mnodeA (laySlot p l + j)) + w off) =
          s.getMem (w (mnodeA (laySlot p l + j)) + w off) := by
      rw [w, w, bv_ofNat_add]; apply hm
      rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]
      intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
    have k0 := keep 0 (by decide)
    rw [show w 0 = 0#64 from rfl, BitVec.add_zero] at k0
    exact ⟨k0.trans hn.1, (keep 8 (by decide)).trans hn.2.1, (keep 16 (by decide)).trans hn.2.2⟩

private theorem ctr_keep {s t : MachineState} {p : HTPos} {l : Nat}
    (hl : l < 4) (hctr : ∀ i < 4, s.getMem (ADDR_CTRS + w (8 * i)) = 0#64)
    (hm : MemEqOutside (subWrites l (laySlot p l) (pathLen l (p.leafAt l) - 1)) s t) :
    ∀ i < 4, t.getMem (ADDR_CTRS + w (8 * i)) = 0#64 := by
  intro i hi
  have ha : ADDR_CTRS + w (8 * i) = w (0x1070 + 8 * i) := by
    rw [show ADDR_CTRS = w 0x1070 from rfl, w, w, bv_ofNat_add]
  rw [ha]; refine (hm _ ?_).trans (by rw [← ha]; exact hctr i hi)
  rw [w, bv_ofNat_toNat_of_lt (by omega)]
  intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega

private theorem pro_run {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    {s : MachineState} {gd : GoodDigest}
    (hp : s.pc = 0x3140#64) (hu : s.getMem (ADDR_UINIT + 8#64) = w gd.pos.uLog) :
    ∃ t, Steps im s 16 16 t ∧
      t.pc = pcP 15 ∧
      t.getReg .x8 = Carry.remSlot 0 ∧
      t.getReg .x19 = w (mnodeA (laySlot gd.pos 0)) ∧
      t.getReg .x20 = w 0x1a20 ∧
      t.getReg .x22 = 0x1000#64 ∧
      t.getReg .x23 = 0x1a000#64 ∧
      (∀ i < 4, t.getMem (ADDR_CTRS + w (8 * i)) = 0#64) ∧
      MemEqOutside (actualWrites gd.pos) s t := by
  have hlg := FtsSignP.uLog_mem gd.pos
  have hob : blkPro.res.obligs s := by
    simp only [Result.obligs, blkPro.res, Oblig.all]
  have hst := step_blk blkPro hc hpb (by decide) (hp.trans (by decide)) hob
  set t := blkPro.res.toState s
  have hmem : MemEqOutside (actualWrites gd.pos) s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hout := ha (0x1070, 0x1090) (by simp [actualWrites])
    simp only [blkPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval] at hout <;> revert hout <;> decide
  have ht19 : t.getReg .x19 = w (mnodeA (laySlot gd.pos 0)) := by
    have hmul : w gd.pos.uLog <<< 5 = w (32 * gd.pos.uLog) := by
      rw [w, bv_shl_ofNat_eq _ 5 (by decide) (by omega), show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm]
    have hu' : s.getMem 0x1118#64 = w gd.pos.uLog := hu
    simp only [t, Result.toState_getReg, blkPro.res, RegFile.get, E.eval, BinOp.eval, sh5, hu', hmul]
    rw [show (12448#64 : Word) = w 0x30a0 from rfl, w, w, bv_ofNat_add, (laySlot_facts gd.pos).1, mnodeA]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hctr : ∀ i < 4, t.getMem (ADDR_CTRS + w (8 * i)) = 0#64 := by
    intro i hi
    interval_cases i <;> simp [t, Result.toState_getMem, blkPro.res, memEval, Addr.eval, E.eval, ADDR_CTRS, w]
  -- Yukon R-p2: word 15 jumps to the moved words at 0x2b4c
  have hj := symRun_sound blkSplit (split_at hc) t rfl trivial
  exact ⟨blkSplit.res.toState t, hst.trans hj, rfl, rfl, ht19, rfl, rfl, rfl, hctr, hmem⟩

private theorem layer0_setup {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    {s : MachineState} {p : HTPos} {k0 : Nat}
    (hk0 : k0 < 26) (hp : s.pc = pcP 15)
    (h22 : s.getReg .x22 = 0x1000#64) (h23 : s.getReg .x23 = 0x1a000#64)
    (hslot : s.getMem (Carry.slot 0) = w (Retry.recordAt 0 k0))
    (hlf : s.getMem (ADDR_POS + w 8) = w (p.leafAt 0)) :
    ∃ u, Steps im s 8 8 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w (Retry.heap 0 k0) ∧
      u.getReg .x13 = w (htCarryT 0) ∧ u.getReg .x18 = w (HtS.lfN 0 (p.leafAt 0)) ∧
      u.getReg .x21 = pcP 23 ∧
      RegsPreserved [.x5, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : blkL0.res.obligs s := by
    simp only [Result.obligs, blkL0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h22, h23]
    decide
  have hst := step_blk blkL0 hc hpb (by decide) hp hob
  set u := blkL0.res.toState s
  have hslot' : s.getMem 0x1a048#64 = w (Retry.recordAt 0 k0) := hslot
  have hlf' : s.getMem 0x10e8#64 = w (p.leafAt 0) := hlf
  refine ⟨u, hst, rfl, ?_, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [u, Result.toState_getReg, blkL0.res, RegFile.get, E.eval, BinOp.eval, h23,
      show (0x1a000#64 : Word) + 72#64 = 0x1a048#64 from rfl, hslot']
    exact heap_sub0 hk0
  · simp only [u, Result.toState_getReg, blkL0.res, RegFile.get, E.eval, BinOp.eval, h22,
      show (0x1000#64 : Word) + 232#64 = 0x10e8#64 from rfl, hlf']
    exact lfN_l0 p.lf0.isLt

private theorem layer1_setup {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    {s : MachineState} {p : HTPos} {k1 : Nat}
    (hk1 : k1 < 26) (hp : s.pc = pcP 23)
    (h22 : s.getReg .x22 = 0x1000#64) (h23 : s.getReg .x23 = 0x1a000#64)
    (hslot : s.getMem (Carry.slot 1) = w (Retry.recordAt 1 k1))
    (hlf : s.getMem (ADDR_POS + w 16) = w (p.leafAt 1)) :
    ∃ u, Steps im s 13 13 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w (Retry.heap 1 k1) ∧
      u.getReg .x13 = w (htCarryT 1) ∧ u.getReg .x18 = w (HtS.lfN 1 (p.leafAt 1)) ∧
      u.getReg .x21 = pcP 36 ∧
      RegsPreserved [.x5, .x6, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : blkL1.res.obligs s := by
    simp only [Result.obligs, blkL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h22, h23]
    decide
  have hst := step_blk blkL1 hc hpb (by decide) hp hob
  set u := blkL1.res.toState s
  have hslot' : s.getMem 0x1a050#64 = w (Retry.recordAt 1 k1) := hslot
  have hlf' : s.getMem 0x10f0#64 = w (p.leafAt 1) := hlf
  refine ⟨u, hst, rfl, ?_, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [u, Result.toState_getReg, blkL1.res, RegFile.get, E.eval, BinOp.eval, h23,
      show (0x1a000#64 : Word) + 80#64 = 0x1a050#64 from rfl, hslot']
    exact heap_sub1 hk1
  · simp only [u, Result.toState_getReg, blkL1.res, RegFile.get, E.eval, BinOp.eval, h22,
      show (0x1000#64 : Word) + 240#64 = 0x10f0#64 from rfl, hlf']
    exact lfN_l1 p.lf1.isLt

private theorem layer2_setup {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    {s : MachineState} {p : HTPos} {k2 : Nat}
    (hk2 : k2 < 26) (hp : s.pc = pcP 36)
    (h22 : s.getReg .x22 = 0x1000#64) (h23 : s.getReg .x23 = 0x1a000#64)
    (hslot : s.getMem (Carry.slot 2) = w (Retry.recordAt 2 k2))
    (hlf : s.getMem (ADDR_POS + w 24) = w (p.leafAt 2)) :
    ∃ u, Steps im s 9 9 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w (Retry.heap 2 k2) ∧
      u.getReg .x13 = w (htCarryT 2) ∧ u.getReg .x18 = w (HtS.lfN 2 (p.leafAt 2)) ∧
      u.getReg .x21 = pcP 45 ∧
      RegsPreserved [.x5, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : blkL2.res.obligs s := by
    simp only [Result.obligs, blkL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h22, h23]
    decide
  have hst := step_blk blkL2 hc hpb (by decide) hp hob
  set u := blkL2.res.toState s
  have hslot' : s.getMem 0x1a058#64 = w (Retry.recordAt 2 k2) := hslot
  have hlf' : s.getMem 0x10f8#64 = w (p.leafAt 2) := hlf
  refine ⟨u, hst, rfl, ?_, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [u, Result.toState_getReg, blkL2.res, RegFile.get, E.eval, BinOp.eval, h23,
      show (0x1a000#64 : Word) + 88#64 = 0x1a058#64 from rfl, hslot']
    exact heap_sub2 hk2
  · simp only [u, Result.toState_getReg, blkL2.res, RegFile.get, E.eval, BinOp.eval, h22,
      show (0x1000#64 : Word) + 248#64 = 0x10f8#64 from rfl, hlf']
    exact lfN_l2 p.lf2.isLt

private theorem layer3_setup {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    {s : MachineState} {p : HTPos}
    (hp : s.pc = pcP 45) (h22 : s.getReg .x22 = 0x1000#64)
    (hlf : s.getMem (ADDR_POS + w 32) = w (p.leafAt 3)) :
    ∃ u, Steps im s 10 10 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w 0x20000 ∧
      u.getReg .x13 = w (htCarryT 3) ∧ u.getReg .x18 = w (HtS.lfN 3 (p.leafAt 3)) ∧
      u.getReg .x21 = pcP 55 ∧
      RegsPreserved [.x5, .x6, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : blkL3.res.obligs s := by
    simp only [Result.obligs, blkL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h22]
    decide
  have hst := step_blk blkL3 hc hpb (by decide) hp hob
  set u := blkL3.res.toState s
  have hlf' : s.getMem 0x1100#64 = w (p.leafAt 3) := hlf
  refine ⟨u, hst, rfl, rfl, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [u, Result.toState_getReg, blkL3.res, RegFile.get, E.eval, BinOp.eval, h22,
    show (0x1000#64 : Word) + 256#64 = 0x1100#64 from rfl, hlf']
  exact lfN_l3 p.lf3.isLt

private theorem epi_run {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody)
    {s : MachineState} (hp : s.pc = pcP 55) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x20f8#64 ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, step_blk blkEpi hc hpb (by decide) hp trivial, rfl, fun _ => rfl⟩

theorem paths_main {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody) (hloop : CodeAt im 0x1ac8 hlpPathLoop)
    (hstub : CodeAt im 0x1cc0 sibStubWords) (hmid : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords) (hhead : CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead) :
    PathsSpec im := by
  intro hcarry _ p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds hret hpc
  obtain ⟨k0, hk0, hptr0, hwin0⟩ := hret.zero.record
  obtain ⟨k1, hk1, hptr1, hwin1⟩ := hret.one.record
  obtain ⟨k2, hk2, hptr2, hwin2⟩ := hret.two.record
  obtain ⟨ls0, ls1, ls2, ls3, ls4, h01, h12, h23, h34⟩ := laySlot_facts gd.pos
  have hroom0 := heap_retry_room (l := 0) (by decide) hk0
  have hroom1 := heap_retry_room (l := 1) (by decide) hk1
  have hroom2 := heap_retry_room (l := 2) (by decide) hk2
  have hroom3 := heap3_room
  have hpa0 := pathAt_of_pair gd.pos (l := 0) (by decide) hwin0.pair
  have hpa1 := pathAt_of_pair gd.pos (l := 1) (by decide) hwin1.pair
  have hpa2 := pathAt_of_pair gd.pos (l := 2) (by decide) hwin2.pair
  have hpa3 := pathAt_of_pair gd.pos (l := 3) (by decide) hret.saved.heap
  let L := layers gd.pos top w2 w1 w0 a2 a1 a0 ds
  have frame_pa {u v : MachineState} {l heap : Nat} {q : VT × VT}
      (hl : l < 4) (hr : HeapRoom heap l) (hm : MemEqOutside (actualWrites gd.pos) u v)
      (hpa : HtS.PathAt u (w heap) (HtS.lfN l (gd.pos.leafAt l)) (pathLen l (gd.pos.leafAt l))
        (authPath l (gd.pos.leafAt l) q)) :
      HtS.PathAt v (w heap) (HtS.lfN l (gd.pos.leafAt l)) (pathLen l (gd.pos.leafAt l))
        (authPath l (gd.pos.leafAt l) q) := by
    obtain ⟨_, hehi, _, hnle⟩ := lfN_bounds hl (HtS.leaf_bound gd.pos hl)
    have hpow : 2 ^ (pathLen l (gd.pos.leafAt l) + 1) ≤ 2 ^ (htHeight l + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact pathAt_frame hm hr.1 (by have := hr.2.2; omega) hehi (actualWrites_lt_20000 gd.pos) hpa
  obtain ⟨s0, st0, p0, s0_x8, s0_x19, s0_x20, s0_x22, s0_x23, s0_ctr, m0⟩ :=
    pro_run hc hpb hpc hret.digest.uLog
  obtain ⟨u0, stu0, pu0, u0_x9, u0_x13, u0_x18, u0_x21, ru0, mu0⟩ :=
    layer0_setup hc hpb hk0 p0 s0_x22 s0_x23
      ((actualWrites_keep_slot (l := 0) m0).trans hptr0)
      ((actualWrites_keep_leaf (l := 0) (by decide) m0).trans (hret.digest.leaf 0 (by decide)))
  obtain ⟨s1, k_0, c_0, hk_0, hc_0, st1, p1, s1_x8, s1_x19, s1_x20, s1_x22, s1_x23,
      s1_non, s1_rem, s1_path, m1_sub⟩ :=
    open_path_run hc hpb hloop hstub hmid hhead hcarry (p := gd.pos) (l := 0) (slot0 := laySlot gd.pos 0) (o := L 0)
      (by decide) hroom0 (by omega)
      (frame_pa (by decide) hroom0 (m0.trans (fun a _ => mu0 a)) hpa0) rfl rfl pu0 (by decide)
      ((ru0 .x8 (by decide)).trans s0_x8) u0_x9 u0_x13 u0_x18
      ((ru0 .x19 (by decide)).trans s0_x19) ((ru0 .x20 (by decide)).trans s0_x20) u0_x21
  have m1_full : MemEqOutside (subWrites 0 (laySlot gd.pos 0) (pathLen 0 (gd.pos.leafAt 0) - 1)) s0 s1 :=
    fun a ha => (m1_sub a ha).trans (mu0 a)
  have m01 : MemEqOutside (actualWrites gd.pos) s s1 :=
    m0.trans (m1_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s1_ctr := ctr_keep (by decide) s0_ctr m1_full
  have s1_pm0 : PathMem s1 gd.pos 0 (L 0) := ⟨s1_ctr 0 (by decide), s1_non, s1_rem, s1_path⟩
  rw [ls1] at s1_x19
  obtain ⟨u1, stu1, pu1, u1_x9, u1_x13, u1_x18, u1_x21, ru1, mu1⟩ :=
    layer1_setup hc hpb hk1 p1 (s1_x22.trans ((ru0 .x22 (by decide)).trans s0_x22))
      (s1_x23.trans ((ru0 .x23 (by decide)).trans s0_x23))
      ((actualWrites_keep_slot (l := 1) m01).trans hptr1)
      ((actualWrites_keep_leaf (l := 1) (by decide) m01).trans (hret.digest.leaf 1 (by decide)))
  obtain ⟨s2, k_1, c_1, hk_1, hc_1, st2, p2, s2_x8, s2_x19, s2_x20, s2_x22, s2_x23,
      s2_non, s2_rem, s2_path, m2_sub⟩ :=
    open_path_run hc hpb hloop hstub hmid hhead hcarry (p := gd.pos) (l := 1) (slot0 := laySlot gd.pos 1) (o := L 1)
      (by decide) hroom1 (by omega)
      (frame_pa (by decide) hroom1 (m01.trans (fun a _ => mu1 a)) hpa1) rfl rfl pu1 (by decide)
      ((ru1 .x8 (by decide)).trans s1_x8) u1_x9 u1_x13 u1_x18
      ((ru1 .x19 (by decide)).trans s1_x19) ((ru1 .x20 (by decide)).trans s1_x20) u1_x21
  have m2_full : MemEqOutside (subWrites 1 (laySlot gd.pos 1) (pathLen 1 (gd.pos.leafAt 1) - 1)) s1 s2 :=
    fun a ha => (m2_sub a ha).trans (mu1 a)
  have m02 : MemEqOutside (actualWrites gd.pos) s s2 :=
    m01.trans (m2_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s2_ctr := ctr_keep (by decide) s1_ctr m2_full
  have s2_pm0 : PathMem s2 gd.pos 0 (L 0) := pathMem_keep (by decide) (by decide) m2_full s1_pm0
  have s2_pm1 : PathMem s2 gd.pos 1 (L 1) := ⟨s2_ctr 1 (by decide), s2_non, s2_rem, s2_path⟩
  rw [ls2] at s2_x19
  obtain ⟨u2, stu2, pu2, u2_x9, u2_x13, u2_x18, u2_x21, ru2, mu2⟩ :=
    layer2_setup hc hpb hk2 p2
      (s2_x22.trans ((ru1 .x22 (by decide)).trans (s1_x22.trans ((ru0 .x22 (by decide)).trans s0_x22))))
      (s2_x23.trans ((ru1 .x23 (by decide)).trans (s1_x23.trans ((ru0 .x23 (by decide)).trans s0_x23))))
      ((actualWrites_keep_slot (l := 2) m02).trans hptr2)
      ((actualWrites_keep_leaf (l := 2) (by decide) m02).trans (hret.digest.leaf 2 (by decide)))
  obtain ⟨s3, k_2, c_2, hk_2, hc_2, st3, p3, s3_x8, s3_x19, s3_x20, s3_x22, _,
      s3_non, s3_rem, s3_path, m3_sub⟩ :=
    open_path_run hc hpb hloop hstub hmid hhead hcarry (p := gd.pos) (l := 2) (slot0 := laySlot gd.pos 2) (o := L 2)
      (by decide) hroom2 (by omega)
      (frame_pa (by decide) hroom2 (m02.trans (fun a _ => mu2 a)) hpa2) rfl rfl pu2 (by decide)
      ((ru2 .x8 (by decide)).trans s2_x8) u2_x9 u2_x13 u2_x18
      ((ru2 .x19 (by decide)).trans s2_x19) ((ru2 .x20 (by decide)).trans s2_x20) u2_x21
  have m3_full : MemEqOutside (subWrites 2 (laySlot gd.pos 2) (pathLen 2 (gd.pos.leafAt 2) - 1)) s2 s3 :=
    fun a ha => (m3_sub a ha).trans (mu2 a)
  have m03 : MemEqOutside (actualWrites gd.pos) s s3 :=
    m02.trans (m3_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s3_ctr := ctr_keep (by decide) s2_ctr m3_full
  have s3_pm0 : PathMem s3 gd.pos 0 (L 0) := pathMem_keep (by decide) (by decide) m3_full s2_pm0
  have s3_pm1 : PathMem s3 gd.pos 1 (L 1) := pathMem_keep (by decide) (by decide) m3_full s2_pm1
  have s3_pm2 : PathMem s3 gd.pos 2 (L 2) := ⟨s3_ctr 2 (by decide), s3_non, s3_rem, s3_path⟩
  rw [ls3] at s3_x19
  obtain ⟨u3, stu3, pu3, u3_x9, u3_x13, u3_x18, u3_x21, ru3, mu3⟩ :=
    layer3_setup hc hpb p3
      (s3_x22.trans ((ru2 .x22 (by decide)).trans
        (s2_x22.trans ((ru1 .x22 (by decide)).trans (s1_x22.trans ((ru0 .x22 (by decide)).trans s0_x22))))))
      ((actualWrites_keep_leaf (l := 3) (by decide) m03).trans (hret.digest.leaf 3 (by decide)))
  obtain ⟨s4, k_3, c_3, hk_3, hc_3, st4, p4, _, _, _, _, _,
      s4_non, s4_rem, s4_path, m4_sub⟩ :=
    open_path_run hc hpb hloop hstub hmid hhead hcarry (p := gd.pos) (l := 3) (slot0 := laySlot gd.pos 3) (o := L 3)
      (by decide) hroom3 (by omega)
      (frame_pa (by decide) hroom3 (m03.trans (fun a _ => mu3 a)) hpa3) rfl rfl pu3 (by decide)
      ((ru3 .x8 (by decide)).trans s3_x8) u3_x9 u3_x13 u3_x18
      ((ru3 .x19 (by decide)).trans s3_x19) ((ru3 .x20 (by decide)).trans s3_x20) u3_x21
  have m4_full : MemEqOutside (subWrites 3 (laySlot gd.pos 3) (pathLen 3 (gd.pos.leafAt 3) - 1)) s3 s4 :=
    fun a ha => (m4_sub a ha).trans (mu3 a)
  have m04 : MemEqOutside (actualWrites gd.pos) s s4 :=
    m03.trans (m4_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s4_ctr := ctr_keep (by decide) s3_ctr m4_full
  have s4_pm0 : PathMem s4 gd.pos 0 (L 0) := pathMem_keep (by decide) (by decide) m4_full s3_pm0
  have s4_pm1 : PathMem s4 gd.pos 1 (L 1) := pathMem_keep (by decide) (by decide) m4_full s3_pm1
  have s4_pm2 : PathMem s4 gd.pos 2 (L 2) := pathMem_keep (by decide) (by decide) m4_full s3_pm2
  have s4_pm3 : PathMem s4 gd.pos 3 (L 3) := ⟨s4_ctr 3 (by decide), s4_non, s4_rem, s4_path⟩
  obtain ⟨t, st5, pt, mt⟩ := epi_run hc hpb p4
  have m_final : MemEqOutside (pathWrites gd.pos) s t :=
    (m04.trans (fun a _ => mt a)).mono (actualWrites_sub_pathWrites gd.pos)
  have lift_pm {l : Nat} (h : PathMem s4 gd.pos l (L l)) : PathMem t gd.pos l (L l) :=
    ⟨(mt _).trans h.ctr, (mt _).trans h.nonce, ⟨(mt _).trans h.rem.1, (mt _).trans h.rem.2⟩,
      fun j hj => ⟨(mt _).trans (h.path j hj).1, (mt _).trans (h.path j hj).2.1,
        (mt _).trans (h.path j hj).2.2⟩⟩
  refine ⟨t, 16 + 8 + k_0 + 13 + k_1 + 9 + k_2 + 10 + k_3 + 2,
    16 + 8 + c_0 + 13 + c_1 + 9 + c_2 + 10 + c_3 + 2, by omega, by omega,
    Steps.of_eq (((((((((st0.trans stu0).trans st1).trans stu1).trans st2).trans stu2).trans
      st3).trans stu3).trans st4).trans st5) (by omega) (by omega),
    pt, m_final, fun l hl => ?_⟩
  interval_cases l
  · exact lift_pm s4_pm0
  · exact lift_pm s4_pm1
  · exact lift_pm s4_pm2
  · exact lift_pm s4_pm3

end RvsPathsP

theorem paths_run {im : Image} (hc : CodeAt im 0x3140 pathsCode) (hpb : CodeAt im 0x2b4c hlpPathBody) (hl : CodeAt im 0x1ac8 hlpPathLoop)
    (hstub : CodeAt im 0x1cc0 RvsPathsP.sibStubWords) (hm : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords) (hh : CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead) : PathsSpec im :=
  RvsPathsP.paths_main hc hpb hl hstub hm hh

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
