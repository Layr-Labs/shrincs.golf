-- Modified 2026-12-19 (Yukon, keygen+signer K1L): the keygen stage is at 0x2830 (tail moves by -324).
-- Modified 2026-12-19 (Yukon, keygen KD): the data segment is a 214-byte zero-run token stream and the 9 descriptor halfwords (232 bytes at 0xffff10); the 24-word stage at 0x2974 decodes the book straight to 0xfff690 and fills its column 5 as a prefix sum (`kdOk`, one kernel evaluation), then falls through into the glue at 0x29d4; keygen 7,145 -> 6,980 bytes (-165).
-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): M7's 23-word stage moves from 0x2a34 to 0x2a14 (the keygen tree image is 8 words shorter); its words are unchanged.
-- Modified 2026-12-18 (Yukon, short keygen decoder in the fall-through stage): YBHM056's 19-word one-byte-distance decoder and packed stream (PR 1024, 4c9c375c; shared limit setup after mdvillagra fb3613be) replace the 26-word loop of the stage at 0x2a34, which keeps its four setup words and still falls through into the glue, now at 0x2a90; keygen 7,337 bytes, total 45,001 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline): the unpacking stage now sits at 0x2a34 and falls through into the glue; the glue runs the table generator body inline and resets sp itself (no jal/ret); keygen 7,365 bytes, total 47,901 bytes.
-- Modified 2026-12-18 (Yukon, keygen setup): the unpacking stage derives a1 and sp from a2 = 2^24; four setup words, keygen 7,377 bytes, total 47,913 bytes.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
import ShrincsGolfCandidate.Match.Machine.KgShort
-- Added 2026-12-16 (Yukon, packed data): the key generator's data segment is stored packed and unpacked in place at startup; base PiHiker PR 984.

/-! # The key generator's packed data segment (`LzKg`, Yukon KD)

`kgLzNat` is the data segment (232 bytes, little-endian, as one number): a zero-run token stream for
the book and the fold descriptors behind it, loaded at `0xffff10`.  The stage decodes the stream into
`[0xfff690, 0xfff9f0)` and fills column 5 of rows 1..12 as a prefix sum.  `kdOk` is the kernel check
that the result is the book `pre` and that the descriptor words at `0xffffe0` are `desc`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Lz

/-- The packed data segment of the key generator. -/
def kgLzNat : Nat := 0x47492559e74902580f770005000400020000002901383a483978690d403a318105396439483978690d97c0230138318305399c5920110270b2326101190d39325920110270a2104e326301190d394e5920111a40a21009326101198c391959201116b0a220273263011979392751041916b0a22009326120197939205102191ea9300932611019a0391051041928e0a2400932612019da39085104801266603a106150093261241102223a04511011011970a360093261801105dd3a02512011055140a37009325901191c5c3a014940e102040a98ec127019082901390d390129dad2882b98ec0a

theorem kgLzNat_lt : kgLzNat < 2 ^ (8 * 232) := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine.Lz

namespace ShrincsGolfCandidate.S2769.Machine.LzKg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)
open ShrincsGolfCandidate.S2769.Machine.Lz (W)

set_option maxRecDepth 8000

/-- The stage at `0x2830`; it falls through into the keygen glue at `0x2890`. -/
def stage : List (BitVec 32) := Lz.kdCode

theorem stage_length : stage.length = 24 := rfl

/-- The stored (packed) data segment. -/
def data : List Byte := Lz.natBytes 232 Lz.kgLzNat

theorem data_length : data.length = 232 := Lz.natBytes_length _ _

def wordAt (l : List Byte) (j : Nat) : Word := bytesToWordLE ((l.drop (8 * j)).take 8)

/-- The region `[0xfff690, 2^24)` (2,416 bytes) holds the stream at offset 2,176.  After the token
loop the book is `pre` except column 5 of rows 1..12, which the prefix sums give, and `desc` is at
offset 2,384. -/
def kdOk (pre desc : List Byte) : Bool :=
  match Lz.zrRun 2416 864 2416 (Lz.kgLzNat <<< (8 * 2176)) 2176 0 with
  | some (M, r) => r == 2390 && Lz.bytesMatch desc M 2384 &&
      (List.range 108).all (fun j => (j % 8 == 5 && 1 ≤ j / 8) ||
        wordAt (Lz.natBytes 864 M) j == wordAt pre j) &&
      (List.range 12).all (fun r => wordAt pre (8 * (r + 1) + 5) ==
        wordAt pre (8 * (r + 1) + 1) * wordAt pre (8 * (r + 1) + 3) + wordAt pre (8 * (r + 1) - 3))
  | none => false

/-- Steps of the stage: 3 set-up words, 6 per stream byte (214), 1, and 12 passes of 8. -/
abbrev stageSteps : Nat := 1384
abbrev stageCycles : Nat := 1420

theorem run {im : Image} (hc : CodeAt im 0x2830#64 stage) {pre desc : List Byte}
    (hok : kdOk pre desc = true) (hdl : desc.length = 32)
    (s : MachineState) (hpc : s.pc = 0x2830#64) (hsp : s.getReg .x2 = W 0xffff10)
    (hdata : DataAt data 0xffff10 s)
    (hzero : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xffff10 ∨ 0xfffff8 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t, Steps im s stageSteps stageCycles t ∧ t.pc = 0x2890#64 ∧ t.getReg .x2 = W 0xffffe6 ∧
      t.getReg .x10 = W 0xfff9f0 ∧ (∀ j < 108, t.getMem (W (0xfff690 + 8 * j)) = wordAt pre j) ∧
      DataAt desc 0xffffe0 t ∧ MemEqOutside [(0xfff690, 0x1000000)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  unfold kdOk at hok
  split at hok
  swap
  · cases hok
  rename_i M rf hrun
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hrf, hdesc⟩, hwords⟩, hsums⟩ := hok
  subst hrf
  obtain ⟨u, st1, hupc, hu10, hu12, hu2, humem⟩ := Lz.kd_set_run (CodeAt.sub hc 0 3 (by decide)) s hpc
  have hb := Lz.BytesAt.init (s := u) (B := 0xfff690) (n := 2416) (k := 2176) (c := 232)
    (by decide) (by decide) (by decide) Lz.kgLzNat_lt
    (fun i hi => (humem _).trans (hdata i hi))
    (fun a hlo _ hor => (humem a).trans (hzero a hlo hor))
  obtain ⟨v, st2, -, hvpc, hv2, hv10, hvb, hvout⟩ :=
    Lz.kd_loop_run (CodeAt.sub hc 3 12 (by decide)) (B := 0xfff690) (by decide) (by decide)
      (e := 864) (by decide) 2416 _ 2176 0 M 2390 u (by decide) hrun (by rw [hupc]; rfl)
      (by rw [hu2, hsp]) hu10 hu12 hb
  have hbook : DataAt (Lz.natBytes 864 M) (0xfff690 + 0) v :=
    Lz.BytesAt.dataAt_off hvb (by decide) (by decide) (by decide)
      (by rw [Lz.natBytes_length]) (by rw [Lz.natBytes_length]; decide)
      (fun i hi => by rw [Nat.zero_add]; exact Lz.natBytes_getElem? 864 M i (by rwa [Lz.natBytes_length] at hi))
  have hvd : DataAt desc (0xfff690 + 2384) v :=
    Lz.BytesAt.dataAt_off hvb (by decide) (by decide) (by decide) (by rw [hdl])
      (by rw [hdl]) (Lz.bytesMatch_get desc M 2384 hdesc)
  obtain ⟨x, st3, hxpc, hx7, hxpres, hxmem⟩ :=
    Lz.kd_pre_run (CodeAt.sub hc 15 1 (by decide)) v (by rw [hvpc]; rfl) (a := 0xfff690 + 864)
      (by decide) (by decide) hv10
  obtain ⟨t, st4, htpc, htT, htout, htpres⟩ :=
    Lz.kd_sum_run (CodeAt.sub hc 16 8 (by decide)) (B := 0xfff690) (by decide) (by decide)
      (wordAt pre) (fun r h1 h2 => by
        have := hsums (r - 1) (by omega)
        rwa [show r - 1 + 1 = r by omega] at this)
      12 1 x (by decide) (by decide) (by decide) (by rw [hxpc]; rfl) (by rw [hx7]) 
      ((hxpres .x10 (by decide)).trans hv10)
      (fun j hj => by
        by_cases h5 : j % 8 = 5 ∧ 1 ≤ j / 8
        · exact .inl h5
        · right
          rw [hxmem]
          have := hbook j (by rw [Lz.natBytes_length]; omega)
          rw [Nat.add_zero] at this
          rw [this]
          have hw := hwords j hj
          rcases hw with h | h
          · exact absurd ⟨by simpa using h.1, h.2⟩ h5
          · exact h)
  refine ⟨t, Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl, ?_, ?_, ?_, htT, ?_, ?_⟩
  · rw [htpc]; rfl
  · rw [htpres .x2 (by decide), hxpres .x2 (by decide), hv2]
  · rw [htpres .x10 (by decide), hxpres .x10 (by decide), hv10]
  · intro i hi
    rw [htout _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hxmem]
    exact hvd i hi
  · intro a ha
    have h1 := ha _ (List.mem_singleton.mpr rfl)
    rw [htout a (by dsimp only at h1; omega), hxmem, hvout a ha, humem]

end ShrincsGolfCandidate.S2769.Machine.LzKg
