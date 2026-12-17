-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): the signer's rank install is now `sgCode3` (the generator and a four-word header of the third unpack pass, 89 words) with `sg_install3` (at most 39,924 steps): the third pass unpacks the 2,128-byte tail in place from `LzSg.top`; `sgCode`/`sg_install` with the tail unpacker stay for the verifier.
-- Source: yukonautominer, public shrincs.golf PR 996 (submission d3e68eb1): the signer's rank install from the generator and the tail unpacker (`install` of RankInstall.lean of PR 996, here `sg_install` next to the verifier's unchanged `install`; the generated cells are matched with PiHiker's rank stream by `cw_ranks`); adapted to the PR 993 layout.
-- Bridge the compact procedural rank generator + tail unpacker to the original read-only tables.
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwGen
import ShrincsGolfCandidate.Match.Machine.LzSg

/-! # The signer's rank install (`RankCwInstall`)

The signer no longer stores PiHiker's pair dictionary: its second unpack pass leaves
`sgCompact` (the masks, the 352-byte generator packet of PR 996 and the packed tail, 1,248 bytes)
at `0xfffb20`, and `sgCode` (the 85-word generator of PR 996 followed by the 32-word tail
unpacker) restores the original fixed tail from it.  The verifier keeps `compact`, `code` and
`install` of `RankInstall`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

/-- The signer's stored rank part: masks, generator packet and packed tail. -/
def sgCompact := masks ++ (CwGen.packet ++ Tail.packed)

/-- The signer's rank install: the generator, then the tail unpacker. -/
def sgCode := CwGen.code ++ Tail.code

theorem sgCompact_len : sgCompact.length = 1248 := by
  rw [sgCompact,List.length_append,List.length_append,masks_len,CwGen.packet_len,Tail.len]

theorem sgCode_len : sgCode.length = 117 := by
  rw [sgCode,List.length_append,CwGen.code_len,Tail.code_len]

/-- The generated cells are PiHiker's rank stream (both are the nine rank sections). -/
theorem cw_ranks : serial CwGen.expectedCells = ranks := by
  rw [CwGen.expected_serial_eq,ranks_parts]
  rfl

/-- Restore the original fixed tail from the signer's compact part, without touching bytes
below the masks. -/
theorem sg_install (hc : CodeAt im pc sgCode) (hp : s.pc = pc)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24367 24367 t ∧ t.pc = pc+468 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have hcw : CodeAt im pc CwGen.code := by
    have h := CodeAt.sub hc 0 85 (by rw [sgCode_len]; decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have htail : CodeAt im (pc+340) Tail.code := CodeAt.sub hc 85 32 (by rw [sgCode_len])
  rw [sgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install hcw hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install htail tp tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,vp.trans (BitVec.add_assoc _ _ _),
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩

/-! ### The signer's install with the third unpack pass

Since the third unpack pass the signer's rank install is the generator followed by a four-word
header that calls the shared LZ loop at `0x17b8` (the return address in `sp`): it unpacks the
2,128-byte tail of the fixed tables in place to `0xfff7b0` from the third stream in `LzSg.top`.
The verifier keeps `sgCode` with PiHiker's tail unpacker. -/

/-- The third-pass header (at `0x7a4c`): `a2` = `2^24`, `a0` = the third stream at `0xfffe2a`,
`a1` = `0xfff7b0`, then the call of the loop with the return address in `sp`. -/
def passCCode : List (BitVec 32) := [0x01000637#32, 0xe2a60513#32, 0x98650593#32, 0xd61f916f#32]

shrincs_block passCBlock := symRun {} passCCode 0x7a4c#64 4

/-- The signer's rank install: the generator, then the third-pass header. -/
def sgCode3 := CwGen.code ++ passCCode

theorem sgCode3_len : sgCode3.length = 89 := by
  rw [sgCode3,List.length_append,CwGen.code_len]
  rfl

/-- The masks and the generator packet sit at `0xfffb20` in the top 2,128 bytes. -/
theorem top_split :
    LzSg.top = LzSg.top.take 880 ++ (masks ++ (CwGen.packet ++ LzSg.top.drop 1248)) := by
  decide +kernel

theorem top_take_len : (LzSg.top.take 880).length = 880 := by
  rw [List.length_take,LzSg.top_length]
  rfl

/-- The third pass leaves the tail of the fixed tables. -/
theorem rest_match : Lz.bytesMatch rest Lz.sgRestNat 0 = true := by decide +kernel

/-- Restore the original fixed tail from the top 2,128 bytes left by the start-up. -/
theorem sg_install3 (hc : CodeAt im 0x78f8 sgCode3) (hloop : CodeAt im 0x17b8 Lz.lzLoopCode)
    (hret : CodeAt im 0x1820 LzSg.retCode) (hp : s.pc = 0x78f8)
    (d : DataAt LzSg.top 0xfff7b0 s) :
    ∃ t k, k ≤ 39924 ∧ Steps im s k k t ∧ t.pc = 0x7a5c ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have hcw : CodeAt im 0x78f8 CwGen.code := by
    have h := CodeAt.sub hc 0 85 (by rw [sgCode3_len]; decide)
    exact h
  have hhd : CodeAt im 0x7a4c passCCode := CodeAt.sub hc 85 4 (by rw [sgCode3_len])
  have d0 := d
  rw [top_split] at d
  obtain ⟨_,z⟩ := DpBoot.split_data (b:=0xfffb20) d (by rw [top_take_len]) (by rw [top_take_len])
  obtain ⟨m,z2⟩ := DpBoot.split_data (b:=0xfffb30) z (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,_⟩ := DpBoot.split_data (b:=0xfffc90) z2 (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,_,_⟩ := CwGen.cw_install hcw hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have dt : DataAt LzSg.top 0xfff7b0 t :=
    Tail.keep d0 ft (by rw [LzSg.top_length]; decide) (by right; decide)
  have sh := symRun_sound passCBlock hhd t (tp.trans (by decide))
    (by simp only [passCBlock.res, Result.obligs, Oblig.all])
  let u := passCBlock.res.toState t
  have upc : u.pc = 0x17b8#64 := rfl
  have u2 : u.getReg .x2 = 0x7a5c#64 := rfl
  have u10 : u.getReg .x10 = Lz.W (0xfff7b0 + 1658) := rfl
  have u11 : u.getReg .x11 = Lz.W (0xfff7b0 + 0) := rfl
  have u12 : u.getReg .x12 = Lz.W (0xfff7b0 + 2128) := rfl
  have umem : ∀ q, u.getMem q = t.getMem q :=
    SymState.memEq_of_nil (st := passCBlock.res.st) rfl t _
  have hb : Lz.BytesAt u 0xfff7b0 2128 (Lz.sgTopNat <<< (8 * 0)) :=
    Lz.BytesAt.init (B := 0xfff7b0) (n := 2128) (k := 0) (c := 2128) (by decide) (by decide)
      (by decide) Lz.sgTopNat_lt (fun i hi => (umem _).trans (dt i hi))
      (fun a lo hi hor => absurd hor (by omega))
  obtain ⟨t2,j,hj,sC,t2pc,t2_2,t2b,t2out⟩ :=
    Lz.loop_run hloop (B := 0xfff7b0) (n := 2128) (by decide) (by decide)
      2128 _ 1658 0 _ u (by decide) (by decide) Lz.sgC_run upc u10 u11 u12 hb
  obtain ⟨v,sR,vpc,vmem⟩ := LzSg.ret_run hret t2 t2pc (t2_2.trans u2) (by decide)
  have keepv : ∀ q : Word, q.toNat < 0xfff7b0 → v.getMem q = t.getMem q := by
    intro q hq
    rw [vmem, t2out q (by intro r hr; rw [List.mem_singleton] at hr; subst hr; exact Or.inl hq),
      umem]
  have vm : DataAt masks 0xffcf70 v :=
    DpBoot.keep_data tm (fun q _ h => keepv q (by rw [masks_len] at h; omega))
      (by rw [masks_len]; decide)
  have vd : DataAt ranks 0xffcf80 v :=
    DpBoot.keep_data td (fun q _ h => keepv q (by rw [ranks_len] at h; omega))
      (by rw [ranks_len]; decide)
  have vr : DataAt rest 0xfff7b0 v := by
    have h := t2b.dataAt (by decide) (by decide) (by decide) rest_len rest_match
    intro i hi
    exact (vmem _).trans (h i hi)
  rw [orig]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  refine ⟨v,23391+4+j+1,by omega,((st.trans sh).trans sC).trans sR,vpc,
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),?_⟩
  intro q hq
  have h1 := hq _ (List.mem_singleton.mpr rfl)
  rw [vmem, t2out q (by intro r hr; rw [List.mem_singleton] at hr; subst hr; omega), umem]
  exact ft q (by intro r hr; rw [List.mem_singleton] at hr; subst hr; omega)

end ShrincsGolfCandidate.S2769.Machine.RankBoot
