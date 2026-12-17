-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
import ShrincsGolfCandidate.Match.Machine.DpTables

/-! # Join the physical table pieces and recover the logical data -/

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
      (List.take_append_drop 2 dataSections).symm] -- split before either compressed row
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

theorem folds_len : folds.length = 3504 := by
  rw [folds,size_split,List.map_take,dataSections_layout]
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

theorem tables_run {im : Image} {s : MachineState} (h : Schedule im) (hp : s.pc = 0x7860)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : ∀ w p, CellRow s w p 0) (pad : Pad s) :
    ∃ t, Steps im s 149720 149720 t ∧ t.pc = 0x78f8 ∧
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
