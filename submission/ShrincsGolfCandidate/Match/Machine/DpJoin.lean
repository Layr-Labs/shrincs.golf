-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 (Yukon, link P7): packer emit64 helper moved into the dead hole at 0x2440 (continues the hole fills of links P1/P5); base Yukon link P6 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P6): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link P5 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P5): two sign boot routines moved into unreachable holes; base Yukon link P4 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P2): boot row calls of the signer tables run as two counted loops; base Yukon link P1 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
import ShrincsGolfCandidate.Match.Machine.DpTables

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def tables : List Byte := (dpBytes 43 0 11 ++ middle) ++ dpBytes 54 1 11
def folds : List Byte := (dataSections.take 2).flatMap Prod.snd

theorem original : verifyData = folds ++ tables ++ fixedTail := by
  have x : verifyData = folds ++ (dpBytes 43 0 11 ++
      (middle ++ (dpBytes 54 1 11 ++ fixedTail))) := by
    unfold verifyData
    rw [show dataSections = dataSections.take 2 ++ dataSections.drop 2 from
      (List.take_append_drop 2 dataSections).symm]
    rw [List.flatMap_append]
    have t : dataSections.drop 2 =
        (RO_DP_43, dpBytes 43 0 11) :: (RO_DP_43_TAIL,middle) :: (RO_DP_54,[]) ::
        (RO_DP_54_CUT1,dpBytes 54 1 11) :: dataSections.drop 6 := by rfl
    rw [t,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
    simp only [List.nil_append,folds,fixedTail]
  rw [x,tables]
  simp only [List.append_assoc]

private theorem size_split (s : List (Nat × List Byte)) :
    (s.flatMap Prod.snd).length =
    ((s.map fun (a,d) => (a,d.length)).map Prod.snd).sum := by
  rw [List.length_flatMap,List.map_map]
  rfl

theorem tail_len : fixedTail.length = 12432 := by
  rw [fixedTail,size_split,List.map_drop,dataSections_layout]
  rfl

theorem plain_bytes : (dpBytes 43 0 11).length = 12520 := by
  rw [dpBytes,dpPack_length,List.length_append,List.length_replicate,List.length_replicate]
  rfl

theorem middle_bytes : middle.length = 4872 := by rw [tail_start,tailB_length]

theorem broad_bytes : (dpBytes 54 1 11).length = 16704 := by
  rw [dpBytes,dpPack_length,List.length_append,List.length_replicate,List.length_replicate]
  rfl

theorem table_bytes : tables.length = 34096 := by
  rw [tables,List.length_append,List.length_append,plain_bytes,middle_bytes,broad_bytes]

theorem tables_run {im : Image} {s : MachineState} (h : Schedule im) (hp : s.pc = 0x4ef4)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : ∀ w p, CellRow s w p 0) (pad : Pad s) :
    ∃ t, Steps im s 149720 149720 t ∧ t.pc = 0x4f8c ∧
      DataAt tables 0xff4a40 t ∧ Work 0xff4a40 0xffcf70 s t := by
  obtain ⟨u,su,up,u9,uz,ur,ud,um⟩ := plain_run h hp ha hd (z 43 11) pad
  obtain ⟨v,uv,vp,v9,vz,vd,vm⟩ := middle_run h up u9 ur uz
  have x := um.link vm (by decide) (by decide)
  obtain ⟨t,vt,tp,_,td,tm⟩ := broad_run h vp v9 (x.base (z 54 10) (by decide)) vz
  have y := vm.link tm (by decide) (by decide)
  have dl := y.keep ud (by decide) (by rw [plain_bytes]) (by decide)
  have dm := tm.keep vd (by decide) (by rw [middle_bytes]) (by decide)
  have both := joinData dl dm (by rw [plain_bytes]) (by rw [plain_bytes])
  refine ⟨t,(su.trans uv).trans vt,tp,?_,x.link tm (by decide) (by decide)⟩
  exact joinData both td (by rw [List.length_append,plain_bytes,middle_bytes])
    (by rw [List.length_append,plain_bytes,middle_bytes])

end ShrincsGolfCandidate.S2769.Machine.DpBoot
