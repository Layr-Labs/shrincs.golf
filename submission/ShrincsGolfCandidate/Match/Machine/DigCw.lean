-- Modified 2026-12-18 by Kasimir. Link the paired verifier entry, tables and rank calls.
-- Modified 2026-12-18 by Kasimir. Added the paired middle-rank
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.DigCwModel
import ShrincsGolfCandidate.S2795.Machine.FieldRunCoef
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Dig
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
set_option maxRecDepth 8000
theorem rob_lt (a:Nat):rob a < 256:=Nat.mod_lt _ (by decide)
theorem ro_byte {s:MachineState} (h:RodataAt s) {a:Nat} (ha:a < 1424):(s.getByte (BitVec.ofNat 64 (RODATA_LO + a))).zeroExtend 64 = BitVec.ofNat 64 (rob a):=by
  have hk:RODATA_LO = 0xfffa70:=rfl
  have e1:(BitVec.ofNat 64 RODATA_LO).toNat = RODATA_LO:=by rw [wof]; omega
  have h1:=getByte_aligned_eq s (BitVec.ofNat 64 RODATA_LO) (by omega) (a / 8) (a % 8) (Nat.mod_lt _ (by decide)) (by omega)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, h _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans (rob_lt a) (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rob, Nat.mul_comm (a % 8) 8]
  omega
theorem lbu_ro {image:Image} {p:Word} {code:List (BitVec 32)} (hc:CodeAt image p code) (idx:Nat) {w:BitVec 32} (hw:code[idx]? = some w)
    {rd rs:Reg} {off:BitVec 12} (hd:decodeInstruction w = some (.base (.LBU rd rs off))) (hrd:rd ≠ .x0) (s:MachineState) (hpc:s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hro:RodataAt s) {a:Nat} (ha:a < 1424) (hA:s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧ t.getReg rd = BitVec.ofNat 64 (rob a) ∧ ∀ m, t.getMem m = s.getMem m:=by
  have hk:RODATA_LO = 0xfffa70:=rfl
  have hMB:MEMORY_BYTES = 2 ^ 24:=rfl
  have st:=Steps.of_lbu ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, ro_byte hro ha] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ 4
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s rd r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq hrd
  · simp
theorem plain_block {image:Image} {p:Word} {code sub:List (BitVec 32)} {res:Result} {fuel:Nat} (hc:CodeAt image p code) (idx len:Nat) (hs:(code.drop idx).take len = sub)
    (hlen:idx + len ≤ code.length) (hrun:symRun {} sub 0x1000#64 fuel = some res) (hind:allPcIndep sub = true) (hobl:res.st.obl = []) (hmem:res.st.mem = [])
    (s:MachineState) (hpc:s.pc = p + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc (by rw [Result.obligs, hobl]; trivial), fun r => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _,    SymState.memEq_of_nil hmem s _⟩
theorem bv_ult_nat {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64):(BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b):=by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
end ShrincsGolfCandidate.S2769.Machine.Dig
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8192
def rankCap (U ow:Nat):Nat:=rankBase U ow 1 - 16
def roundCap (U ow r:Nat):Nat :=
  if r = 1 then rankCap U ow else RO_F_ROUNDS + 8*r
def roundField (U ow r j:Nat):Nat :=
  if j < 4 then CodeW.capAt U ow r j
  else if j = 4 then (CodeW.capsAt U ow r).length
  else if j = 5 ∧ r = 1 then 9
  else if j = 7 then 1 + S2795.Scheme.ftsEdgeOff r else 0
private def capBytes (U ow r:Nat) :=
  (List.range 8).map (fun j => BitVec.ofNat 8 (roundField U ow r j))
private theorem cap_section (U ow r:Nat) (hr:r < 15) :
    ∃ b bs i, (b,bs) ∈ dataSections ∧ b % 8 = 0 ∧ roundCap U ow r = b + i ∧
      b + i + 8 ≤ 2^64 ∧ (bs.drop i).take 8 = capBytes U ow r:=by
  by_cases h:r = 1
  · subst r
    simp only [roundCap, rankCap, rankBase, capBytes, roundField, CodeW.capAt,
      CodeW.capsAt, Nat.one_ne_zero, if_false, if_true]
    by_cases hw:U = 16
    · simp only [if_pos hw]
      by_cases hl:CodeW.lane1 ow < 3
      · simp only [if_pos hl]
        exact ⟨RO_F_R1_SYN_CAP, (dataSections.getD 11 (0, [])).2, 0,
          List.mem_of_getElem? (i:=11) rfl, rfl, rfl, by decide, rfl⟩
      · simp only [if_neg hl]
        exact ⟨RO_F_R1_RAW_CAP, (dataSections.getD 13 (0, [])).2, 0,
          List.mem_of_getElem? (i:=13) rfl, rfl, rfl, by decide, rfl⟩
    · simp only [if_neg hw]
      exact ⟨RO_F_R1_WIDE_CAP, (dataSections.getD 9 (0, [])).2, 0,
        List.mem_of_getElem? (i:=9) rfl, rfl, rfl, by decide, rfl⟩
  refine ⟨RO_META, (dataSections.getD 18 (0, [])).2, 712 + 8*r,
    List.mem_of_getElem? (i:=18) rfl, rfl, ?_, ?_, ?_⟩
  · rw [roundCap, if_neg h, ← Nat.add_assoc]
  · change 0xfffa70 + (712 + 8*r) + 8 ≤ 2^64
    omega
  · simp only [capBytes, roundField, CodeW.capAt, CodeW.capsAt, if_neg h]
    interval_cases r <;> first | contradiction | decide +kernel
theorem RodataAt.roundCapByte {s:MachineState} (h:RodataAt s) (U ow r j:Nat)
    (hr:r < 15) (hj:j < 8) :
    (s.getByte (BitVec.ofNat 64 (roundCap U ow r + j))).zeroExtend 64 =
      BitVec.ofNat 64 (roundField U ow r j):=by
  obtain ⟨b, bs, i, mem, ha, eq, hu, row⟩:=cap_section U ow r hr
  have len:=congrArg List.length row
  simp only [capBytes, List.length_map, List.length_range, List.length_take, List.length_drop] at len
  have hb:=congrArg (fun l => l[j]?) row
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop, capBytes, List.getElem?_map,
    List.getElem?_range hj, Option.map_some] at hb
  rw [eq, Nat.add_assoc, (h.section mem).byte ha (by omega) (by omega), hb, Option.getD_some]
  have lt:roundField U ow r j < 256:=by
    have limits:(CodeW.capsAt U ow r).length < 256 ∧ ∀ x ∈ CodeW.capsAt U ow r, x < 256:=by
      unfold CodeW.capsAt CodeW.caps
      split_ifs <;> decide
    unfold roundField
    split
    · rw [CodeW.capAt, List.getD_eq_getElem?_getD]
      by_cases hj':j < (CodeW.capsAt U ow r).length
      · rw [List.getElem?_eq_getElem hj']
        exact limits.2 _ (List.getElem_mem _)
      · rw [List.getElem?_eq_none (by omega)]; decide
    · have:=limits.1
      unfold S2795.Scheme.ftsEdgeOff
      split_ifs <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
def vfRoundCap (U ow r:Nat):Nat :=
  if r = 1 then rankCap U ow else VF_RO_ROUNDS + 8*r
private theorem vf_cap_section {s:MachineState} (ro:VfRodataAt s) (U ow r:Nat) (hr:r < 15) :
    ∃ b bs i, DataAt bs b s ∧ b % 8 = 0 ∧ vfRoundCap U ow r = b + i ∧
      b + i + 8 ≤ 2^64 ∧ (bs.drop i).take 8 = capBytes U ow r:=by
  by_cases h:r = 1
  · subst r
    simp only [vfRoundCap, rankCap, rankBase, capBytes, roundField, CodeW.capAt,
      CodeW.capsAt, Nat.one_ne_zero, if_false, if_true]
    by_cases hw:U = 16
    · simp only [if_pos hw]
      by_cases hl:CodeW.lane1 ow < 3
      · simp only [if_pos hl]
        exact ⟨RO_F_R1_SYN_CAP, (dataSections.getD 11 (0, [])).2, 0,
          ro.section (List.mem_of_getElem? (i:=11) rfl) (by decide), rfl, rfl, by decide, rfl⟩
      · simp only [if_neg hl]
        exact ⟨RO_F_R1_RAW_CAP, (dataSections.getD 13 (0, [])).2, 0,
          ro.section (List.mem_of_getElem? (i:=13) rfl) (by decide), rfl, rfl, by decide, rfl⟩
    · simp only [if_neg hw]
      exact ⟨RO_F_R1_WIDE_CAP, (dataSections.getD 9 (0, [])).2, 0,
        ro.section (List.mem_of_getElem? (i:=9) rfl) (by decide), rfl, rfl, by decide, rfl⟩
  refine ⟨VF_RO_ROUNDS, vfRounds, 8*r, ro.rounds, rfl, ?_, ?_, ?_⟩
  · rw [vfRoundCap, if_neg h]
  · unfold VF_RO_ROUNDS; omega
  · simp only [capBytes, roundField, CodeW.capAt, CodeW.capsAt, if_neg h]
    interval_cases r <;> first | contradiction | decide +kernel
theorem VfRodataAt.roundCapByte {s:MachineState} (h:VfRodataAt s) (U ow r j:Nat)
    (hr:r < 15) (hj:j < 8) :
    (s.getByte (BitVec.ofNat 64 (vfRoundCap U ow r + j))).zeroExtend 64 =
      BitVec.ofNat 64 (roundField U ow r j):=by
  obtain ⟨b, bs, i, mem, ha, eq, hu, row⟩:=vf_cap_section h U ow r hr
  have len:=congrArg List.length row
  simp only [capBytes, List.length_map, List.length_range, List.length_take, List.length_drop] at len
  have hb:=congrArg (fun l => l[j]?) row
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop, capBytes, List.getElem?_map,
    List.getElem?_range hj, Option.map_some] at hb
  rw [eq, Nat.add_assoc, mem.byte ha (by omega) (by omega), hb, Option.getD_some]
  have lt:roundField U ow r j < 256:=by
    have limits:(CodeW.capsAt U ow r).length < 256 ∧ ∀ x ∈ CodeW.capsAt U ow r, x < 256:=by
      unfold CodeW.capsAt CodeW.caps
      split_ifs <;> decide
    unfold roundField
    split
    · rw [CodeW.capAt, List.getD_eq_getElem?_getD]
      by_cases hj':j < (CodeW.capsAt U ow r).length
      · rw [List.getElem?_eq_getElem hj']
        exact limits.2 _ (List.getElem_mem _)
      · rw [List.getElem?_eq_none (by omega)]; decide
    · have:=limits.1
      unfold S2795.Scheme.ftsEdgeOff
      split_ifs <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
theorem VfRodataAt.rankDigit {s:MachineState} (h:VfRodataAt s) (U ow r k j:Nat)
    (hr:r < 15) (hk:k < CodeW.roundN r) (hj:j < 4) :
    (s.getByte (BitVec.ofNat 64 (rankBase U ow r + (4*k+j)))).zeroExtend 64 =
      BitVec.ofNat 64 ((CodeW.digitsAt U ow r k).getD j 0):=by
  obtain ⟨ha, hlo, hu⟩:=rankBase_bounds U ow r
  have hi:4*k+j < (rankTable U ow r).length:=by
    rw [rankTable_length _ _ _ hr]
    unfold CodeW.roundN at hk
    split_ifs at * <;> omega
  have hb:4*k+j < 2048:=by rw [rankTable_length _ _ _ hr] at hi; split at hi <;> omega
  rw [(h.section (rankTable_mem U ow r hr) ⟨by omega, by unfold RO_F_MID at hlo; unfold RO_F_MASKS_WIDE; omega⟩).byte ha hi (by unfold RO_TOP_LIMIT at hu; omega),
    rankTable_byte U ow r k j hr hk hj, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  have hl:=rankDigit_lt U ow r k j hr hk
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
end ShrincsGolfCandidate.S2769.Machine.Survive
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open PairedVerify
open Survive (DataAt rankRow)
def bookBase:Nat:=0xfe9cc0
def rows:List (List Nat):=books.table 8 ++ books.table 9
def dataBytes:List Byte:=rows.flatMap rankRow
def extension:=dataBytes ++ WDp.Dual.tables ++ List.replicate 1032 (0#8)
theorem rows_len:rows.length = 512:=by
  rw [rows,List.length_append,books.eight.1,books.nine.1]
private theorem bytes_len' (xs:List (List Nat)) :
    (xs.flatMap rankRow).length = xs.length * 4:=by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    have h:(rankRow d).length = 4:=by simp [rankRow]
    rw [List.flatMap_cons, List.length_append,h,ih,List.length_cons]
    omega
theorem bytes_len:dataBytes.length = 2048:=by
  rw [dataBytes,bytes_len',rows_len]
private theorem ext_len (a b:List Byte) (ha:a.length = 2048) (hb:b.length = 32936) :
    (a ++ b ++ List.replicate 1032 (0#8)).length = 36016:=by
  rw [List.length_append,List.length_append,List.length_replicate,ha,hb]
theorem size:extension.length = 36016 ∧ extension.length ≤ 60640 ∧
    bookBase + 2048 = WDp.Dual.metaBase ∧ bookBase + extension.length = 0xff2970:=by
  have he:extension.length = 36016:=ext_len _ _ bytes_len WDp.Dual.lengths.2.1
  rw [he]; decide
private theorem split_data (a b:List Byte) (ha:a.length = 2048) (hb:b.length = 32936)
    {s:MachineState} (h:DataAt (a ++ b ++ List.replicate 1032 (0#8)) bookBase s) :
    DataAt a bookBase s ∧ DataAt b WDp.Dual.metaBase s:=by
  have e:=WDp.Dual.split_loaded (a:=a ++ b)
    (b:=List.replicate 1032 (0#8)) h (by rw [List.length_append,ha,hb])
  have d:=WDp.Dual.split_loaded (a:=a) (b:=b) e.1 (by rw [ha])
  rw [ha, size.2.2.1] at d
  exact d
theorem loaded {s:MachineState} (h:DataAt extension bookBase s) :
    DataAt dataBytes bookBase s ∧ DataAt WDp.Dual.tables WDp.Dual.metaBase s :=
  split_data _ _ bytes_len WDp.Dual.lengths.2.1 h
def slot (g:Item) (r:Nat) :=
  (weight g.c r - 8) * 256 + (midRank g.c r).val
theorem eight_nine (g:Item) (r:Nat) (hr:2 ≤ r ∧ r < 14) :
    weight g.c r = 8 ∨ weight g.c r = 9:=by
  rw [weight,if_pos hr, CodeW.Paired.energy]
  split <;> omega
theorem slot_lt (g:Item) (r:Nat) (hr:2 ≤ r ∧ r < 14) :
    slot g r < 512:=by
  have:=eight_nine g r hr
  unfold slot
  omega
private theorem row_at (f:Nat → List (List Nat)) (h:(f 8).length = 256)
    (k:Fin 256) (e:Nat) (he:e = 8 ∨ e = 9) :
    (f 8 ++ f 9).getD ((e-8)*256+k.val) [] = (f e).getD k.val []:=by
  rcases he with rfl|rfl
  · rw [List.getD_append _ _ _ _ (by omega), show (8-8)*256+k.val = k.val by omega]
  · rw [List.getD_append_right _ _ _ _ (by omega),h,
      show (9-8)*256+k.val-256 = k.val by omega]
theorem slot_row (g:Item) (r:Nat) (hr:2 ≤ r ∧ r < 14) :
    rows.getD (slot g r) [] = digits books g r:=by
  rw [digits,if_pos hr]
  exact row_at books.table books.eight.1 _ _ (eight_nine g r hr)
private theorem rankRows_byte (ws:List (List Nat)) {k j:Nat} (hk:k < ws.length) (hj:j < 4) :
    (ws.flatMap rankRow)[4*k+j]? = some (BitVec.ofNat 8 ((ws.getD k []).getD j 0)):=by
  induction ws generalizing k with
  | nil => simp at hk
  | cons d ws ih =>
    have len:(rankRow d).length = 4:=by simp [rankRow]
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
      simp [rankRow, List.getElem?_range hj]
    | succ k =>
      rw [List.getElem?_append_right (by omega), len, show 4*(k+1)+j-4 = 4*k+j by omega]
      exact ih (by simp at hk; omega)
theorem value_lt : ∀ a ∈ rows, ∀ j < 4, a.getD j 0 < 256:=by decide +kernel
theorem byte {s:MachineState} (h:DataAt dataBytes bookBase s) (k j:Nat)
    (hk:k < 512) (hj:j < 4) :
    (s.getByte (BitVec.ofNat 64 (bookBase + (4*k+j)))).zeroExtend 64 =
      BitVec.ofNat 64 ((rows.getD k []).getD j 0):=by
  have hi:4*k+j < dataBytes.length:=by rw [bytes_len]; omega
  have hl:k < rows.length:=by rw [rows_len]; exact hk
  have hm:rows.getD k [] ∈ rows:=by
    rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
  have hb:=value_lt _ hm j hj
  rw [h.byte (by decide) hi (by unfold bookBase; omega),
    dataBytes, rankRows_byte rows hl hj, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
theorem lookup {s:MachineState} (h:DataAt dataBytes bookBase s)
    (g:Item) (r:Nat) (hr:2 ≤ r ∧ r < 14) (j:Nat) (hj:j < 4) :
    (s.getByte (BitVec.ofNat 64 (bookBase + (4*slot g r+j)))).zeroExtend 64 =
      BitVec.ofNat 64 ((digits books g r).getD j 0):=by
  rw [byte h _ j (slot_lt g r hr) hj,slot_row g r hr]
end ShrincsGolfCandidate.S2769.Machine.Mid
-- Modified from Dig, DigCwModel and FtsOwnerSpec from PR 1008, 95b69c39d6fd
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open PairedVerify
open Survive (DataAt RO_F_R0 RO_F_R1_SYN RO_F_R1_RAW RO_F_R1_WIDE RO_F_R14)
structure BookMem (s:MachineState):Prop where
  edge:Survive.RodataAt s
  mid:DataAt dataBytes bookBase s
def index (gd:Item) (r:Nat) :=
  if 2 ≤ r ∧ r < 14 then slot gd r else edgeRank gd.c r
def width (r:Nat):=if 2 ≤ r ∧ r < 14 then 512 else CodeW.roundN r
def row (U ow r k:Nat) :=
  if 2 ≤ r ∧ r < 14 then rows.getD k [] else CodeW.digitsAt U ow r k
def ptr (U ow r:Nat) :=
  if r = 0 then RO_F_R0 else if r = 1 then
    if U = 16 then (if CodeW.lane1 ow < 3 then RO_F_R1_SYN else RO_F_R1_RAW) else RO_F_R1_WIDE
  else if r = 14 then RO_F_R14 else bookBase
theorem ptr_bounds (U ow r:Nat) :
    0x1260 ≤ ptr U ow r ∧ ptr U ow r + 2048 ≤ MEMORY_BYTES:=by
  unfold ptr
  split_ifs <;> decide
theorem index_lt (gd:Item) (r:Nat):index gd r < width r:=by
  by_cases h:2 ≤ r ∧ r < 14
  · rw [index,width,if_pos h,if_pos h]; exact slot_lt gd r h
  rw [index,width,if_neg h,if_neg h]
  unfold edgeRank CodeW.roundN
  split_ifs <;> omega
theorem width_le (r:Nat):width r ≤ 512:=by
  unfold width CodeW.roundN
  split_ifs <;> decide
theorem BookMem.load {s:MachineState} (mem:BookMem s)
    (U ow r k j:Nat) (hr:r < 15) (hk:k < width r) (hj:j < 4) :
    (s.getByte (BitVec.ofNat 64 (ptr U ow r + (4*k+j)))).zeroExtend 64 =
      BitVec.ofNat 64 ((row U ow r k).getD j 0):=by
  by_cases h:2 ≤ r ∧ r < 14
  · rw [width,if_pos h] at hk
    rw [row,if_pos h,ptr,if_neg (by omega:r ≠ 0),if_neg (by omega:r ≠ 1),
      if_neg (by omega:r ≠ 14)]
    exact byte mem.mid k j hk hj
  rw [width,if_neg h] at hk
  have hp:ptr U ow r = Survive.rankBase U ow r:=by
    rcases (show r = 0 ∨ r = 1 ∨ r = 14 by omega) with rfl|rfl|rfl <;> rfl
  rw [row,if_neg h,hp]
  exact mem.edge.rankDigit U ow r k j hr hk hj
def ownerDigits (gd:Item) (r ow:Nat):=atOwner gd.pos.U ow gd.c r
theorem index_owner (gd:Item) (r ow:Nat) :
    row gd.pos.U ow r (index gd r) = ownerDigits gd r ow:=by
  by_cases h:2 ≤ r ∧ r < 14
  · rw [row,index,if_pos h,if_pos h,slot_row gd r h,digits,if_pos h,
      ownerDigits,atOwner,if_pos h]
  rw [row,index,if_neg h,if_neg h,ownerDigits,atOwner,if_neg h]; rfl
theorem index_digits (gd:Item) (r:Nat) :
    row gd.pos.U (gd.owner r) r (index gd r) = digits books gd r :=
  index_owner gd r _
structure VfBookMem (s:MachineState):Prop where
  edge:Survive.VfRodataAt s
  mid:DataAt dataBytes bookBase s
theorem VfBookMem.keep {s t:MachineState} (h:VfBookMem s)
    (e : ∀ a:Word, bookBase ≤ a.toNat → a.toNat < MEMORY_BYTES → t.getMem a = s.getMem a) :
    VfBookMem t :=
  ⟨h.edge.keep fun a ha hb => e a (le_trans (by decide) ha) hb,
   h.mid.vfKeep le_rfl (by rw [bytes_len]; decide) e⟩
theorem VfBookMem.load {s:MachineState} (mem:VfBookMem s)
    (U ow r k j:Nat) (hr:r < 15) (hk:k < width r) (hj:j < 4) :
    (s.getByte (BitVec.ofNat 64 (ptr U ow r + (4*k+j)))).zeroExtend 64 =
      BitVec.ofNat 64 ((row U ow r k).getD j 0):=by
  by_cases h:2 ≤ r ∧ r < 14
  · rw [width, if_pos h] at hk
    rw [row, if_pos h, ptr, if_neg (by omega:r ≠ 0), if_neg (by omega:r ≠ 1), if_neg (by omega:r ≠ 14)]
    exact byte mem.mid k j hk hj
  rw [width, if_neg h] at hk
  have hp:ptr U ow r = Survive.rankBase U ow r:=by
    rcases (show r = 0 ∨ r = 1 ∨ r = 14 by omega) with rfl|rfl|rfl <;> rfl
  rw [row, if_neg h, hp]
  exact mem.edge.rankDigit U ow r k j hr hk hj
def RowPtr (s:MachineState) (sp:Word) (gd:Item) (r:Nat):Prop :=
  s.getMem (sp + 136#64) = BitVec.ofNat 64 (ptr gd.pos.U (gd.owner r) r + 4 * index gd r)
theorem RowPtr.byteAt {s:MachineState} {sp:Word} {gd:Item} {r d:Nat}
    (h:RowPtr s sp gd r) (b:VfBookMem s) (hr:r < 15) (hd:d < 4) :
    (s.getByte (s.getMem (sp + 136#64) + BitVec.ofNat 64 d)).zeroExtend 64 =
      BitVec.ofNat 64 ((digits books gd r).getD d 0):=by
  unfold RowPtr at h
  rw [h, ← BitVec.ofNat_add, Nat.add_assoc, ← index_digits]
  exact b.load _ _ _ _ _ hr (index_lt gd r) hd
theorem RowPtr.keep {s t:MachineState} {sp:Word} {gd:Item} {r:Nat}
    (h:RowPtr s sp gd r) (hm:t.getMem (sp + 136#64) = s.getMem (sp + 136#64)) :
    RowPtr t sp gd r :=
  hm.trans h
structure DigMem (s:MachineState) (gd:Item):Prop where
  pos:s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0:s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog:s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r:Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (index gd r.val)
def OwnerDigs (s:MachineState) (gd:Item) (r ow:Nat):Prop :=
  ∀ d < (ownerDigits gd r ow).length,
    s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8*d)) =
      BitVec.ofNat 64 ((ownerDigits gd r ow).getD d 0)
end ShrincsGolfCandidate.S2769.Machine.Mid
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Verify
open PairedVerify (Item digits books)
open Survive (VF_PC_rank_lookup rankCap vfRoundCap VF_RO_ROUNDS verifyData_length RO_FOLD_ODD)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8192
def rankCode:List (BitVec 32):=[0x04048663#32, 0x00100293#32, 0x04549863#32, 0x1181b303#32, 0x00400293#32, 0x02531263#32, 0x005b5293#32, 0x0032b293#32, 0x00ffe337#32, 0x00029663#32, 0x7b030313#32, 0x0140006f#32, 0xfa030313#32, 0x00c0006f#32, 0x00ffd337#32, 0x79030313#32, 0xff030293#32, 0x06513423#32, 0x02c0006f#32, 0x00fff337#32, 0xfb030313#32, 0x0200006f#32, 0x00e00293#32, 0x00548863#32, 0x00fea337#32, 0xcc030313#32, 0x00c0006f#32, 0x00ffd337#32, 0x38030313#32, 0x00259593#32, 0x00b30333#32, 0x08613423#32, 0x00008067#32]
abbrev At (im:Image):=CodeAt im VF_PC_rank_lookup rankCode
variable {im:Image}
private def rankPC (i:Nat):=VF_PC_rank_lookup + BitVec.ofNat 64 (4*(i-(if i > 3 then 1 else 0)))
private def rankCut (i n:Nat):=(rankCode.drop (i-(if i > 3 then 1 else 0))).take n
private theorem rank_code (site:At im) (i n:Nat) (h:i-(if i > 3 then 1 else 0)+n ≤ 33) :
    CodeAt im (rankPC i) (rankCut i n):=CodeAt.sub site (i-(if i > 3 then 1 else 0)) n h
shrincs_block rankB0  := symRun {} (rankCut 0 1)  (rankPC 0) 1
shrincs_block rankB1  := symRun {} (rankCut 1 2)  (rankPC 1) 2
shrincs_block rankB3  := symRun {} (rankCut 3 3)  (rankPC 3) 3
shrincs_block rankB7  := symRun {} (rankCut 7 4)  (rankPC 7) 4
shrincs_block rankB11:=symRun {} (rankCut 11 2) (rankPC 11) 2
shrincs_block rankB13:=symRun {} (rankCut 13 2) (rankPC 13) 2
shrincs_block rankB15:=symRun {} (rankCut 15 2) (rankPC 15) 2
shrincs_block rankB17:=symRun {} (rankCut 17 3) (rankPC 17) 3
shrincs_block rankB20:=symRun {} (rankCut 20 3) (rankPC 20) 3
shrincs_block rankB23:=symRun {} (rankCut 23 2) (rankPC 23) 2
shrincs_block rankB25:=symRun {} (rankCut 25 3) (rankPC 25) 3
shrincs_block rankB28:=symRun {} (rankCut 28 2) (rankPC 28) 2
shrincs_block rankB30:=symRun {} (rankCut 30 3) (rankPC 30) 3
def rankClob:List Reg:=[.x5,.x6,.x11]
private def selectClob:List Reg:=[.x5,.x6]
private def rankChoice (U ow r:Nat):Nat :=
  if r = 0 then 20
  else if r = 1 then if U = 16 then if CodeW.lane1 ow < 3 then 13 else 11 else 15
  else if r = 14 then 28 else 25
private theorem rank_eq {x y:Nat} (hx:x < 2^64) (hy:y < 2^64) :
    (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y:=by
  constructor
  · intro h; have:=congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy] at this
  · intro h; rw [h]
private theorem rank_select (site:At im) (s:MachineState) (u ow r:Nat) (hr:r < 15) (hu:4 ≤ u ∧ u ≤ 6)
    (ho:ow < CodeW.nOwners (2^u) r)
    (hp:s.pc = VF_PC_rank_lookup) (x3:s.getReg .x3 = 0x1000#64) (h9:s.getReg .x9 = BitVec.ofNat 64 r)
    (h22:s.getReg .x22 = BitVec.ofNat 64 ow) (huLog:s.getMem 0x1118#64 = BitVec.ofNat 64 u) :
    ∃ t n, n ≤ 11 ∧ Steps im s n n t ∧ t.pc = rankPC (rankChoice (2^u) ow r) ∧
      RegsPreserved selectClob s t ∧ t.getMem = s.getMem ∧
      (r = 1 → 2^u = 16 → t.getReg .x6 = 0xffe000#64):=by
  let a:=rankB0.res.toState s
  have ha:=symRun_sound rankB0 (rank_code site 0 1 (by decide)) s hp (by simp [Result.obligs, rankB0.res, Oblig.all])
  have pa:a.pc = if r = 0 then rankPC 20 else rankPC 1:=by
    change (if (s.getReg .x9 == 0#64) = true then rankPC 20 else rankPC 1) = _
    simp only [h9, beq_iff_eq, rank_eq (by omega:r < 2^64) (by decide:0 < 2^64)]
  by_cases h0:r = 0
  · rw [if_pos h0] at pa
    exact ⟨a, 1, by decide, ha, by rw [pa, rankChoice, if_pos h0], SymState.regsPreserved rfl s _, rfl, fun h _ => absurd h0 (by omega)⟩
  rw [if_neg h0] at pa
  let b:=rankB1.res.toState a
  have hb:=symRun_sound rankB1 (rank_code site 1 2 (by decide)) a pa (by simp [Result.obligs, rankB1.res, Oblig.all])
  have pb:b.pc = if r = 1 then rankPC 3 else rankPC 23:=by
    change (if (s.getReg .x9 != 1#64) = true then rankPC 23 else rankPC 3) = _
    simp only [h9, bne_iff_ne, ne_eq, rank_eq (by omega:r < 2^64) (by decide:1 < 2^64), ite_not]
  have ra:RegsPreserved selectClob s a:=SymState.regsPreserved rfl s _
  have rb:RegsPreserved selectClob s b :=
    ra.trans (SymState.regsPreserved (clob:=selectClob) rfl a _) (fun _ h => h) (fun _ h => h)
  by_cases h1:r = 1
  · rw [if_pos h1] at pb
    let c:=rankB3.res.toState b
    have hc:=symRun_sound rankB3 (rank_code site 3 3 (by decide)) b pb (by simp only [Result.obligs,rankB3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,(rb .x3 (by decide)).trans x3] <;> decide)
    have rc:RegsPreserved selectClob s c :=
      rb.trans (SymState.regsPreserved (clob:=selectClob) rfl b _) (fun _ h => h) (fun _ h => h)
    have pc:c.pc = if 2^u = 16 then rankPC 7 else rankPC 15:=by
      change (if (s.getMem (s.getReg .x3 + 280#64) != 4#64) = true then rankPC 15 else rankPC 7) = _
      rw [x3,show (0x1000#64:Word) + 280#64 = 0x1118#64 by decide,huLog]
      obtain ⟨hu₁, hu₂⟩:=hu
      interval_cases u <;> rfl
    rw [rankChoice, if_neg h0, if_pos h1]
    by_cases hn:2^u = 16
    · rw [if_pos hn] at pc ⊢
      let d:=rankB7.res.toState c
      have hd:=symRun_sound rankB7 (rank_code site 7 4 (by decide)) c pc (by simp [Result.obligs, rankB7.res, Oblig.all])
      have rd:RegsPreserved selectClob s d :=
        rc.trans (SymState.regsPreserved (clob:=selectClob) rfl c _) (fun _ h => h) (fun _ h => h)
      have bound:ow < 256:=by rw [hn,h1] at ho; exact ho
      have pd:d.pc = if CodeW.lane1 ow < 3 then rankPC 13 else rankPC 11:=by
        change (if ((if (s.getReg .x22 >>> 5).ult 3#64 then 1#64 else 0#64) != 0#64) = true
          then rankPC 13 else rankPC 11) = _
        rw [h22, bv_shr_ofNat_eq _ 5 (by omega), Dig.bv_ult_nat (by omega) (by decide)]
        unfold CodeW.lane1
        rw [Nat.mod_eq_of_lt (by omega:ow/32 < 8), show (2:Nat)^5 = 32 from rfl]
        by_cases hl:ow/32 < 3
        · rw [if_pos hl, if_pos (decide_eq_true hl)]; rfl
        · rw [if_neg hl, if_neg (by simpa using hl : ¬decide (ow/32 < 3) = true)]; rfl
      exact ⟨d, 10, by decide, ((ha.trans hb).trans hc).trans hd, by rw [apply_ite rankPC]; exact pd, rd, rfl, fun _ _ => rfl⟩
    · rw [if_neg hn] at pc ⊢
      exact ⟨c, 6, by decide, (ha.trans hb).trans hc, pc, rc, rfl, fun _ h => absurd h hn⟩
  rw [if_neg h1] at pb
  let c:=rankB23.res.toState b
  have hc:=symRun_sound rankB23 (rank_code site 23 2 (by decide)) b pb (by simp [Result.obligs, rankB23.res, Oblig.all])
  have rc:RegsPreserved selectClob s c :=
    rb.trans (SymState.regsPreserved (clob:=selectClob) rfl b _) (fun _ h => h) (fun _ h => h)
  have pc:c.pc = if r = 14 then rankPC 28 else rankPC 25:=by
    change (if (s.getReg .x9 == 14#64) = true then rankPC 28 else rankPC 25) = _
    simp only [h9, beq_iff_eq, rank_eq (by omega:r < 2^64) (by decide:14 < 2^64)]
  rw [rankChoice, if_neg h0, if_neg h1]
  exact ⟨c, 5, by decide, (ha.trans hb).trans hc, by rw [apply_ite rankPC]; exact pc, rc, rfl, fun h _ => absurd h h1⟩
private theorem rank_load (site:At im) (s:MachineState) (U ow r:Nat)
    (hp:s.pc = rankPC (rankChoice U ow r))
    (hv:accessValid (s.getReg .x2 + 104#64) 8 = true)
    (h6pre:r = 1 → U = 16 → s.getReg .x6 = 0xffe000#64) :
    ∃ t n, n ≤ 5 ∧ Steps im s n n t ∧ t.pc = rankPC 30 ∧
      RegsPreserved selectClob s t ∧ t.getReg .x6 = BitVec.ofNat 64 (ptr U ow r) ∧
      ∀ a, t.getMem a = if r = 1 ∧ a = s.getReg .x2 + 104#64
        then BitVec.ofNat 64 (rankCap U ow) else s.getMem a:=by
  by_cases h1:r = 1
  · subst r
    simp only [rankChoice, rankCap, Survive.rankBase, ptr, Nat.one_ne_zero, if_false, if_true, true_and] at hp ⊢
    have do_sd : ∀ (u:MachineState) (base cap:Nat),
        u.pc = rankPC 17 → u.getReg .x6 = BitVec.ofNat 64 base →
        BitVec.ofNat 64 base + 18446744073709551600#64 = BitVec.ofNat 64 cap →
        u.getReg .x2 = s.getReg .x2 → u.getMem = s.getMem →
        RegsPreserved selectClob s u →
        ∃ t, Steps im u 3 3 t ∧ t.pc = rankPC 30 ∧
          RegsPreserved selectClob s t ∧ t.getReg .x6 = BitVec.ofNat 64 base ∧
          ∀ a, t.getMem a = if a = s.getReg .x2 + 104#64 then BitVec.ofNat 64 cap else s.getMem a:=by
      intro u base cap up u6 hsub u2 um ru
      have hsd:=symRun_sound rankB17 (rank_code site 17 3 (by decide)) u up (by
        simp [Result.obligs, rankB17.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2, hv])
      refine ⟨_, hsd, rfl, ru.trans (SymState.regsPreserved (clob:=selectClob) rfl u _) (fun _ h => h) (fun _ h => h),
        by change u.getReg .x6 = _; exact u6, ?_⟩
      intro a
      change (if a = u.getReg .x2 + 104#64 then u.getReg .x6 + 18446744073709551600#64 else u.getMem a) = _
      rw [u2, u6, hsub, um]
    by_cases hu:U = 16
    · rw [if_pos hu] at hp ⊢
      have hx6:=h6pre rfl hu
      by_cases hl:CodeW.lane1 ow < 3
      · rw [if_pos hl] at hp ⊢
        have h13:=symRun_sound rankB13 (rank_code site 13 2 (by decide)) s hp (by simp [Result.obligs, rankB13.res, Oblig.all])
        let u:=rankB13.res.toState s
        obtain ⟨t, hsd, pt, rt, t6, mt⟩:=do_sd u 0xffdfa0 0xffdf90 rfl (by change s.getReg .x6 + 18446744073709551520#64 = _; rw [hx6]; decide) (by decide) rfl rfl (SymState.regsPreserved rfl s _)
        exact ⟨t, 5, le_rfl, h13.trans hsd, pt, rt, t6, mt⟩
      · rw [if_neg hl] at hp ⊢
        have h11:=symRun_sound rankB11 (rank_code site 11 2 (by decide)) s hp (by simp [Result.obligs, rankB11.res, Oblig.all])
        let u:=rankB11.res.toState s
        obtain ⟨t, hsd, pt, rt, t6, mt⟩:=do_sd u 0xffe7b0 0xffe7a0 rfl (by change s.getReg .x6 + 1968#64 = _; rw [hx6]; decide) (by decide) rfl rfl (SymState.regsPreserved rfl s _)
        exact ⟨t, 5, le_rfl, h11.trans hsd, pt, rt, t6, mt⟩
    · rw [if_neg hu] at hp ⊢
      have h15:=symRun_sound rankB15 (rank_code site 15 2 (by decide)) s hp (by simp [Result.obligs, rankB15.res, Oblig.all])
      let u:=rankB15.res.toState s
      obtain ⟨t, hsd, pt, rt, t6, mt⟩:=do_sd u 0xffd790 0xffd780 rfl rfl (by decide) rfl rfl (SymState.regsPreserved rfl s _)
      exact ⟨t, 5, le_rfl, h15.trans hsd, pt, rt, t6, mt⟩
  simp only [rankChoice, ptr, h1, false_and, if_false] at hp ⊢
  by_cases h0:r = 0
  · rw [if_pos h0] at hp ⊢
    have h:=symRun_sound rankB20 (rank_code site 20 3 (by decide)) s hp (by simp [Result.obligs, rankB20.res, Oblig.all])
    exact ⟨_, 3, by decide, h, rfl, SymState.regsPreserved rfl s _, rfl, fun _ => rfl⟩
  rw [if_neg h0] at hp ⊢
  by_cases h14:r = 14
  · rw [if_pos h14] at hp ⊢
    have h:=symRun_sound rankB28 (rank_code site 28 2 (by decide)) s hp (by simp [Result.obligs, rankB28.res, Oblig.all])
    exact ⟨_, 2, by decide, h, rfl, SymState.regsPreserved rfl s _, rfl, fun _ => rfl⟩
  · rw [if_neg h14] at hp ⊢
    have h:=symRun_sound rankB25 (rank_code site 25 3 (by decide)) s hp (by simp [Result.obligs, rankB25.res, Oblig.all])
    exact ⟨_, 3, by decide, h, rfl, SymState.regsPreserved rfl s _, rfl, fun _ => rfl⟩
theorem rankLookup_spec (site:At im) (s:MachineState) (u ow r k:Nat)
    (hr:r < 15) (hu:4 ≤ u ∧ u ≤ 6) (ho:ow < CodeW.nOwners (2^u) r) (hk:k < width r)
    (hp:s.pc = VF_PC_rank_lookup) (x3:s.getReg .x3 = 0x1000#64)
    (h9:s.getReg .x9 = BitVec.ofNat 64 r) (h22:s.getReg .x22 = BitVec.ofNat 64 ow)
    (huLog:s.getMem 0x1118#64 = BitVec.ofNat 64 u) (h11:s.getReg .x11 = BitVec.ofNat 64 k)
    (hsp:StackOK s 0) (hhi:(s.getReg .x2).toNat + 144 ≤ bookBase) :
    let a:=(s.getReg .x2).toNat + 104
    ∃ t n, n ≤ 20 ∧ Steps im s n n t ∧ Ret s t rankClob [(a,a+8),(a+32,a+40)] ∧
      t.getMem (s.getReg .x2 + 136#64) = BitVec.ofNat 64 (ptr (2^u) ow r + 4*k) ∧
      t.getMem (s.getReg .x2 + 104#64) = if r = 1 then BitVec.ofNat 64 (rankCap (2^u) ow)
        else s.getMem (s.getReg .x2 + 104#64):=by
  intro a
  obtain ⟨x, i, hi, st, px, rx, mx, x6pre⟩:=rank_select site s u ow r hr hu ho hp x3 h9 h22 huLog
  have eq:(s.getReg .x2 + 104#64).toNat = a:=by
    rw [BitVec.toNat_add, show (104#64:Word).toNat = 104 from rfl, Nat.mod_eq_of_lt]
    · unfold bookBase at hhi; omega
  have hv:accessValid (x.getReg .x2 + 104#64) 8 = true:=by
    rw [rx _ (by decide)]
    obtain ⟨ha, _, _⟩:=hsp
    apply accessValid_of_nat
    · rw [eq]; unfold bookBase MEMORY_BYTES a at *; omega
    · rw [eq]; unfold a; omega
  obtain ⟨y, j, hj, st', py, ry, y6, my⟩:=rank_load site x (2^u) ow r px hv x6pre
  have rsy:RegsPreserved selectClob s y:=rx.trans ry (fun _ h => h) (fun _ h => h)
  have read (z:Word):y.getMem z = if r = 1 ∧ z = s.getReg .x2 + 104#64
      then BitVec.ofNat 64 (rankCap (2^u) ow) else s.getMem z:=by
    rw [my, rx _ (by decide), show x.getMem z = s.getMem z from congrFun mx z]
  have e136:(s.getReg .x2 + 136#64).toNat = a+32:=by
    unfold bookBase at hhi; unfold a
    rw [BitVec.toNat_add, show (136#64:Word).toNat = 136 from rfl, Nat.mod_eq_of_lt] <;> omega
  have valid:accessValid (y.getReg .x2 + 136#64) 8 = true:=by
    have al:=hsp.1
    rw [rsy _ (by decide)]
    unfold bookBase at hhi
    apply accessValid_of_nat
    · rw [e136]; unfold MEMORY_BYTES a; omega
    · rw [e136]; unfold a; omega
  let z:=rankB30.res.toState y
  have step:Steps im y 3 3 z :=
    symRun_sound rankB30 (rank_code site 30 3 (by decide)) y py valid
  have rz:RegsPreserved rankClob y z:=SymState.regsPreserved rfl y _
  have val:y.getReg .x6 + (y.getReg .x11 <<< 2) = BitVec.ofNat 64 (ptr (2^u) ow r + 4*k):=by
    have bk:=lt_of_lt_of_le hk (width_le _)
    rw [y6, rsy .x11 (by decide), h11, bv_shl_ofNat_eq _ 2 (by decide) (by omega),
      bv_ofNat_add, Nat.mul_comm k, show (2:Nat)^2 = 4 from rfl]
  have mz (q:Word):z.getMem q =
      if q = s.getReg .x2 + 136#64 then BitVec.ofNat 64 (ptr (2^u) ow r + 4*k) else y.getMem q:=by
    change (if q = y.getReg .x2 + 136#64 then y.getReg .x6 + (y.getReg .x11 <<< 2) else y.getMem q) = _
    rw [val, rsy .x2 (by decide)]
  have ret:=Steps.of_ret site 32 rfl z rfl
  have rr:RegsPreserved rankClob s z:=rsy.trans rz (by decide) (fun _ h => h)
  refine ⟨_, i+j+3+1, by omega, ((st.trans st').trans step).trans ret, ⟨?_, rr, ?_⟩, ?_, ?_⟩
  · change z.getReg .x1 &&& ~~~1#64 = _; rw [rr _ (by decide)]
  · intro q hq
    have l:=hq (a,a+8) (by simp)
    have u:=hq (a+32,a+40) (by simp)
    change z.getMem q = _
    rw [mz, if_neg (by intro e; rw [e,e136] at u; simp at u <;> omega), read, if_neg]
    rintro ⟨_,e⟩; rw [e,eq] at l; simp at l <;> omega
  · change z.getMem _ = _; rw [mz, if_pos rfl]
  · change z.getMem _ = _
    have ne:s.getReg .x2 + 104#64 ≠ s.getReg .x2 + 136#64:=by
      intro e; have:=congrArg BitVec.toNat e; omega
    rw [mz, if_neg ne, read]; simp
theorem rankLookup_digest (site:At im) (s:MachineState) (gd:Item) (r:Fin 15)
    (hp:s.pc = VF_PC_rank_lookup) (x3:s.getReg .x3 = 0x1000#64)
    (h9:s.getReg .x9 = BitVec.ofNat 64 r.val)
    (h22:s.getReg .x22 = BitVec.ofNat 64 (gd.owner r.val))
    (huLog:s.getMem 0x1118#64 = BitVec.ofNat 64 gd.pos.uLog)
    (h11:s.getReg .x11 = BitVec.ofNat 64 (index gd r.val))
    (hsp:StackOK s 0) (hhi:(s.getReg .x2).toNat + 144 ≤ bookBase)
    (hsaved:r.val ≠ 1 → s.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 (VF_RO_ROUNDS + 8*r.val)) :
    let a:=(s.getReg .x2).toNat + 104
    ∃ t n, n ≤ 20 ∧ Steps im s n n t ∧
      Ret s t rankClob [(a,a+8),(a+32,a+40)] ∧
      RowPtr t (s.getReg .x2) gd r.val ∧
      t.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 (vfRoundCap gd.pos.U (gd.owner r.val) r.val):=by
  have hu:4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6:=by
    simp only [HTPos.uLog, HTPos.sh, S2769.shallow]; split_ifs <;> omega
  have hU:2 ^ gd.pos.uLog = gd.pos.U:=rfl
  have ho:gd.owner r.val < CodeW.nOwners (2 ^ gd.pos.uLog) r.val :=
    S2769.owner_lt_nOwners (Nat.two_pow_pos _) gd.ch r.val r.isLt
  obtain ⟨t, n, hn, st, ret, rowp, cap⟩ :=
    rankLookup_spec site s gd.pos.uLog (gd.owner r.val) r.val (index gd r.val) r.isLt hu
      ho (index_lt gd r.val) hp x3 h9 h22 huLog h11 hsp hhi
  refine ⟨t, n, hn, st, ret, ?_, ?_⟩
  · unfold RowPtr; rwa [hU] at rowp
  · rw [cap, vfRoundCap]
    by_cases h1:r.val = 1
    · rw [if_pos h1, if_pos h1, hU]
    · rw [if_neg h1, if_neg h1]; exact hsaved h1
end ShrincsGolfCandidate.S2769.Machine.Mid.Verify
