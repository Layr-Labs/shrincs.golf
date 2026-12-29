import ShrincsGolfCandidate.Match.Machine.RankCwInstall
import ShrincsGolfCandidate.Match.Machine.RankCwBlocks
namespace ShrincsGolfCandidate.S2769.Machine.RankVf.CwGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive RankBoot.CwGen
open RankBoot (Cell Frame put Stream serial serial_iff)
open DpBoot (split_data)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
private theorem add_small (a b:Nat):W a + W b = W (a + b):=by
  simp only [W, ← BitVec.ofNat_add]
private theorem W_congr {a b:Nat} (h:a = b):W a = W b:=congrArg W h
private theorem mem_toState_nil {st:SymState} (h:st.mem = []) (s:MachineState) (p:Word) :
    ∀ q, (st.toState s p).getMem q = s.getMem q:=fun _ => by
  simp [SymState.toState_getMem, h, memEval]
def vfRunD2W (wt:List Nat) (td:TabDesc) (d0 d1 rem2 d2:Nat):Nat → BitSt → List Cell × Nat × BitSt
  | 0, bs => ([], 0, bs)
  | n + 1, bs =>
    let (w, refSteps, bs1):=nextWtW wt td bs
    let word:=packWord d0 d1 d2 (rem2 - d2)
    let emitOut:=List.replicate w word
    let stepCost:=refSteps + 5 + 4 * w + (3 + (if td.c2 < d2 + 1 then 0 else 1))
    let (restOut, restSteps, bs2):=vfRunD2W wt td d0 d1 rem2 (d2 + 1) n bs1
    (emitOut ++ restOut, stepCost + restSteps, bs2)
def vfRunD1W (wt:List Nat) (td:TabDesc) (d0 rem1 d1:Nat):Nat → BitSt → List Cell × Nat × BitSt
  | 0, bs => ([], 0, bs)
  | n + 1, bs =>
    let rem2:=rem1 - d1
    let d2lo:=rem2 - td.c3
    let d2hi:=min td.c2 rem2
    let loCost:=if td.c3 ≤ rem2 then 3 else 4
    let hiCost:=0
    let (d2Out, d2Steps, bs1) :=
      if d2hi < d2lo then
        ([], 1, bs)
      else
        let (o, s, b):=vfRunD2W wt td d0 d1 rem2 d2lo (d2hi + 1 - d2lo) bs
        (o, 8 + s, b)
    let (restOut, restSteps, bs2):=vfRunD1W wt td d0 rem1 (d1 + 1) n bs1
    (d2Out ++ restOut, loCost + hiCost + d2Steps + (2 + (if td.c1 < d1 + 1 then 0 else 1)) + restSteps, bs2)
def vfRunD0W (wt:List Nat) (td:TabDesc) (d0:Nat):Nat → BitSt → List Cell × Nat × BitSt
  | 0, bs => ([], 0, bs)
  | n + 1, bs =>
    let rem1:=td.E - d0
    let d1max:=min td.c1 rem1
    let initCost:=2
    let (d1Out, d1Steps, bs1):=vfRunD1W wt td d0 rem1 0 (d1max + 1) bs
    let (restOut, restSteps, bs2):=vfRunD0W wt td (d0 + 1) n bs1
    (d1Out ++ restOut, initCost + d1Steps + 2 + restSteps, bs2)
def vfRunTabW (wt:List Nat) (w:Nat) (bs:BitSt):List Cell × Nat × BitSt :=
  let td:=decodeDesc w
  let capOut:=if td.flags % 2 = 1 then capCells td else []
  let capCost:=if td.flags % 2 = 1 then 21 else 13
  let d0max:=min td.c0 td.E
  let d0InitCost:=if td.c0 < td.E then 3 else 4
  let (d0Out, d0Steps, bs1):=vfRunD0W wt td 0 (d0max + 1) bs
  let padOut:=if (td.flags / 2) % 2 = 1 then [0#32] else []
  let padCost:=if (td.flags / 2) % 2 = 1 then 4 else 2
  (capOut ++ d0Out ++ padOut, capCost + d0InitCost + d0Steps + padCost + 2, bs1)
def vfRunTabsW (wt:List Nat):List Nat → BitSt → List Cell × Nat × BitSt
  | [], bs => ([], 0, bs)
  | w :: ws, bs =>
    let (o1, s1, bs1):=vfRunTabW wt w bs
    let (o2, s2, bs2):=vfRunTabsW wt ws bs1
    (o1 ++ o2, s1 + s2, bs2)
def vloop56:List (BitVec 32):=[0x00044d03#32, 0x00144783#32, 0x00244803#32, 0x00344883#32, 0x00444903#32, 0x00544983#32, 0x00644a03#32, 0x00744b03#32, 0x00100293#32, 0x01429ab3#32, 0xfffa8a93#32, 0x001b7293#32, 0x00028e63#32, 0x00046283#32, 0x0054a023#32, 0x050012b7#32, 0x90428293#32, 0x0054a223#32, 0x01048493#32, 0x00000b93#32, 0x41790e33#32, 0x00000c13#32, 0x418e0eb3#32, 0x411e8cb3#32, 0x000cd463#32, 0x00000c93#32, 0x07984263#32, 0x008c1293#32, 0x005bef33#32, 0x010c9293#32, 0x005f6f33#32, 0x419e82b3#32, 0x01829293#32, 0x005f6f33#32, 0x0146d863#32, 0x0005b603#32, 0x00858593#32, 0x04000693#32, 0x015672b3#32, 0x013282b3#32, 0x01465633#32, 0x414686b3#32, 0x00028a63#32, 0x01e4a023#32, 0x00448493#32, 0xfff28293#32, 0xfe029ae3#32, 0x01ff0f33#32, 0x001c8c93#32, 0x01984463#32, 0xfd9ed0e3#32, 0x001c0c13#32, 0x0187c463#32, 0xf98e52e3#32, 0x001b8b93#32, 0xf77d5ae3#32]
private def vc:=List.replicate 24 (0#32) ++ vloop56
private theorem vc_len:vc.length = 80:=rfl
private def vs (i n:Nat):=(vc.drop i).take n
shrincs_block bVM56:=symRun {} ((vloop56.drop 8).take 5) 0x1000#64 6
shrincs_block vD1A:=symRun {} (vs 44 2) 0x1000#64 3
shrincs_block vD2B:=symRun {} (vs 49 1) 0x1000#64 2
shrincs_block vD2E:=symRun {} (vs 50 1) 0x1000#64 2
shrincs_block vD2Next:=symRun {} (vs 71 3) 0x1000#64 4
shrincs_block vD2Ret:=symRun {} (vs 74 1) 0x1000#64 2
shrincs_block vD1Next:=symRun {} (vs 75 2) 0x1000#64 3
shrincs_block vD1Ret:=symRun {} (vs 77 1) 0x1000#64 2
shrincs_block vD0Next:=symRun {} (vs 78 2) 0x1000#64 3
private theorem add_neg1_of_pos {x:Nat} (hx:1 ≤ x) (hx2:x < 2 ^ 32) :
    W x + 0xffffffffffffffff#64 = W (x - 1):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
      show (0xffffffffffffffff#64:Word).toNat = 2 ^ 64 - 1 by decide,
      bv_ofNat_toNat_of_lt (by omega)]
  have:x + (2 ^ 64 - 1) = (x - 1) + 2 ^ 64:=by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private theorem getReg_setPC_setReg_eq (s:MachineState) (rd:Reg) (v p:Word) (h:rd ≠ .x0) :
    ((s.setReg rd v).setPC p).getReg rd = v:=by
  change (s.setReg rd v).getReg rd = v; exact MachineState.getReg_setReg_eq h
private theorem rp_setPC_setReg (s:MachineState) (rd:Reg) (v p:Word) :
    RegsPreserved [rd] s ((s.setReg rd v).setPC p):=by
  intro r hr; change (s.setReg rd v).getReg r = s.getReg r
  have hne:r ≠ rd:=by simpa using hr
  exact MachineState.getReg_setReg_ne s rd r v hne.symm
private theorem rel_pc (pc:Word) (i j:Nat) :
    (0x1000#64 + W (4 * j)) + ((pc + W (4 * i)) - 0x1000#64) = pc + W (4 * (i + j)):=by
  simp only [W, BitVec.ofNat_add, Nat.mul_add]
  bv_omega
private theorem rel_pc_sub (pc:Word) (i j k:Nat) (hk:k ≤ i + j) :
    (0x1000#64 + W (4 * j) - W (4 * k)) + ((pc + W (4 * i)) - 0x1000#64) = pc + W (4 * (i + j - k)):=by
  simp only [W]
  have h1:4 * (i + j - k) + 4 * k = 4 * i + 4 * j:=by omega
  have h2:BitVec.ofNat 64 (4 * (i + j - k)) + BitVec.ofNat 64 (4 * k) =
      BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j):=by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, h1]
  bv_omega
private theorem slt_ofNat {a b:Nat} (ha:a < 2 ^ 63) (hb:b < 2 ^ 63) :
    (W a).slt (W b) = decide (a < b):=by
  have ha':(W a).toNat = a:=bv_ofNat_toNat_of_lt (by omega)
  have hb':(W b).toNat = b:=bv_ofNat_toNat_of_lt (by omega)
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, ha', hb']
  rw [if_pos (by omega), if_pos (by omega)]
  simp only [Int.ofNat_lt]
private theorem slt_sub_zero {a b:Nat} (ha:a < 2 ^ 62) (hb:b < 2 ^ 62) :
    (W a - W b).slt 0#64 = decide (a < b):=by
  have ha':(W a).toNat = a:=bv_ofNat_toNat_of_lt (by omega)
  have hb':(W b).toNat = b:=bv_ofNat_toNat_of_lt (by omega)
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_zero,
      BitVec.toNat_sub, ha', hb']
  by_cases h:a < b
  · have hlt:(2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - b + a:=Nat.mod_eq_of_lt (by omega)
    rw [hlt, if_neg (by omega), decide_eq_true (by omega), decide_eq_true h]
  · have hge:(2 ^ 64 - b + a) % 2 ^ 64 = a - b:=by
      have:2 ^ 64 - b + a = (a - b) + 2 ^ 64:=by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hge, if_pos (by omega), decide_eq_false (by omega), decide_eq_false h]
private theorem packWord_step {d0 d1 d2 d3:Nat}
    (h0:d0 < 256) (h1:d1 < 256) (h2:d2 < 255) (h3:1 ≤ d3) (h3':d3 < 256) :
    (packWord d0 d1 d2 d3).zeroExtend 64 + (0xffffffffff010000#64:Word) =
      (packWord d0 d1 (d2 + 1) (d3 - 1)).zeroExtend 64:=by
  have h1':((packWord d0 d1 d2 d3).zeroExtend 64).toNat =
      d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24:=by
    simp only [packWord, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hl:d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 < 2 ^ 32:=by omega
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (lt_trans hl (by decide))]
  have h2':((packWord d0 d1 (d2 + 1) (d3 - 1)).zeroExtend 64).toNat =
      d0 + d1 * 2 ^ 8 + (d2 + 1) * 2 ^ 16 + (d3 - 1) * 2 ^ 24:=by
    simp only [packWord, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hl:d0 + d1 * 2 ^ 8 + (d2 + 1) * 2 ^ 16 + (d3 - 1) * 2 ^ 24 < 2 ^ 32:=by omega
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (lt_trans hl (by decide))]
  have hc:(0xffffffffff010000#64:Word).toNat = 2 ^ 64 - 2 ^ 24 + 2 ^ 16:=by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1', h2', hc]
  set x:=d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24
  have hx1:2 ^ 24 ≤ x:=by omega
  have hx2:x < 2 ^ 32:=by omega
  have hsum:x + (2 ^ 64 - 2 ^ 24 + 2 ^ 16) = (x - 2 ^ 24 + 2 ^ 16) + 2 ^ 64:=by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega
private theorem packWord_init {d0 d1 d2 rem2:Nat}
    (h0:d0 < 256) (h1:d1 < 256) (h2:d2 ≤ rem2) (hr:rem2 < 256) :
    (((W d0 ||| (W d1 <<< 8)) ||| (W d2 <<< 16)) ||| ((W rem2 - W d2) <<< 24)) =
      (packWord d0 d1 d2 (rem2 - d2)).zeroExtend 64:=by
  have hsub:W rem2 - W d2 = W (rem2 - d2):=by
    apply BitVec.eq_of_toNat_eq; simp only [W, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsub]
  have e1:W d0 ||| (W d1 <<< 8) = W (d0 + d1 * 2 ^ 8) :=
    bv_or_shift_eq_add (k:=8) (by omega) (by omega) (by omega)
  have e2:W (d0 + d1 * 2 ^ 8) ||| (W d2 <<< 16) = W (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16) :=
    bv_or_shift_eq_add (k:=16) (by omega) (by omega) (by omega)
  have e3:W (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16) ||| (W (rem2 - d2) <<< 24) =
      W (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + (rem2 - d2) * 2 ^ 24) :=
    bv_or_shift_eq_add (k:=24) (by omega) (by omega) (by omega)
  rw [e1, e2, e3]
  apply BitVec.eq_of_toNat_eq
  simp only [packWord, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W]
  have hlt:d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + (rem2 - d2) * 2 ^ 24 < 2 ^ 32:=by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega:_ < 2 ^ 64)]
private theorem rp_trans {r1 r2:List Reg} {s t u:MachineState}
    (h1:RegsPreserved r1 s t) (h2:RegsPreserved r2 t u) :
    RegsPreserved (r1 ++ r2) s u:=by
  intro r hr
  have h1':r ∉ r1:=fun m => hr (List.mem_append_left r2 m)
  have h2':r ∉ r2:=fun m => hr (List.mem_append_right r1 m)
  exact (h2 r h2').trans (h1 r h1')
private theorem rp_sub {r1 r2:List Reg} {s t:MachineState}
    (h:RegsPreserved r1 s t) (sub:r1.all (fun r => r ∈ r2) = true):RegsPreserved r2 s t:=by
  intro r hr; apply h r; intro hm
  exact hr (decide_eq_true_eq.mp ((List.all_eq_true.mp sub) r hm))
private theorem nextWt_idx_leW (wt:List Nat) (td:TabDesc) (bs:BitSt):bs.idx ≤ (nextWtW wt td bs).2.2.idx:=by
  by_cases h:bs.avail < td.bits <;> simp [nextWtW, h]
private theorem nextWt_avail_leW (wt:List Nat) (td:TabDesc) (bs:BitSt) (h:bs.avail ≤ 64) :
    (nextWtW wt td bs).2.2.avail ≤ 64:=by
  by_cases hlt:bs.avail < td.bits <;> simp [nextWtW, hlt] <;> omega
private theorem vfRunD2_idx_leW (wt:List Nat) (td:TabDesc) (d0 d1 rem2:Nat) :
    ∀ n d2 bs, bs.idx ≤ (vfRunD2W wt td d0 d1 rem2 d2 n bs).2.2.idx
  | 0, _, _ => le_refl _
  | n + 1, d2, bs => by
    unfold vfRunD2W; dsimp
    exact le_trans (nextWt_idx_leW wt td bs) (vfRunD2_idx_leW wt td d0 d1 rem2 n (d2 + 1) _)
private theorem vfRunD2_avail_leW (wt:List Nat) (td:TabDesc) (d0 d1 rem2:Nat) :
    ∀ n d2 bs, bs.avail ≤ 64 → (vfRunD2W wt td d0 d1 rem2 d2 n bs).2.2.avail ≤ 64
  | 0, _, _, h => h
  | n + 1, d2, bs, h => by
    unfold vfRunD2W; dsimp
    exact vfRunD2_avail_leW wt td d0 d1 rem2 n (d2 + 1) _ (nextWt_avail_leW wt td bs h)
private theorem vfRunD1_idx_leW (wt:List Nat) (td:TabDesc) (d0 rem1:Nat) :
    ∀ n d1 bs, bs.idx ≤ (vfRunD1W wt td d0 rem1 d1 n bs).2.2.idx
  | 0, _, _ => le_refl _
  | n + 1, d1, bs => by
    unfold vfRunD1W; dsimp
    split
    · exact vfRunD1_idx_leW wt td d0 rem1 n (d1 + 1) bs
    · exact le_trans (vfRunD2_idx_leW wt td d0 d1 (rem1 - d1) _ _ bs) (vfRunD1_idx_leW wt td d0 rem1 n (d1 + 1) _)
private theorem vfRunD1_avail_leW (wt:List Nat) (td:TabDesc) (d0 rem1:Nat) :
    ∀ n d1 bs, bs.avail ≤ 64 → (vfRunD1W wt td d0 rem1 d1 n bs).2.2.avail ≤ 64
  | 0, _, _, h => h
  | n + 1, d1, bs, h => by
    unfold vfRunD1W; dsimp
    split
    · exact vfRunD1_avail_leW wt td d0 rem1 n (d1 + 1) bs h
    · exact vfRunD1_avail_leW wt td d0 rem1 n (d1 + 1) _ (vfRunD2_avail_leW wt td d0 d1 (rem1 - d1) _ _ bs h)
private theorem vfRunD0_idx_leW (wt:List Nat) (td:TabDesc) :
    ∀ n d0 bs, bs.idx ≤ (vfRunD0W wt td d0 n bs).2.2.idx
  | 0, _, _ => le_refl _
  | n + 1, d0, bs => by
    unfold vfRunD0W; dsimp
    exact le_trans (vfRunD1_idx_leW wt td d0 (td.E - d0) (min td.c1 (td.E - d0) + 1) 0 bs) (vfRunD0_idx_leW wt td n (d0 + 1) _)
private theorem vfRunD0_avail_leW (wt:List Nat) (td:TabDesc) :
    ∀ n d0 bs, bs.avail ≤ 64 → (vfRunD0W wt td d0 n bs).2.2.avail ≤ 64
  | 0, _, _, h => h
  | n + 1, d0, bs, h => by
    unfold vfRunD0W; dsimp
    exact vfRunD0_avail_leW wt td n (d0 + 1) _ (vfRunD1_avail_leW wt td d0 (td.E - d0) (min td.c1 (td.E - d0) + 1) 0 bs h)
private theorem vfRunTab_idx_leW (wt:List Nat) (w:Nat) (bs:BitSt):bs.idx ≤ (vfRunTabW wt w bs).2.2.idx:=by
  unfold vfRunTabW; dsimp; exact vfRunD0_idx_leW wt (decodeDesc w) (min (decodeDesc w).c0 (decodeDesc w).E + 1) 0 bs
theorem vfRunTab_avail_leW (wt:List Nat) (w:Nat) (bs:BitSt) (h:bs.avail ≤ 64) :
    (vfRunTabW wt w bs).2.2.avail ≤ 64:=by
  unfold vfRunTabW; dsimp; exact vfRunD0_avail_leW wt (decodeDesc w) (min (decodeDesc w).c0 (decodeDesc w).E + 1) 0 bs h
theorem vfRunTabs_idx_leW (wt:List Nat) : ∀ ws bs, bs.idx ≤ (vfRunTabsW wt ws bs).2.2.idx
  | [], _ => le_refl _
  | w :: ws, bs => by
    unfold vfRunTabsW; dsimp
    exact le_trans (vfRunTab_idx_leW wt w bs) (vfRunTabs_idx_leW wt ws _)
private theorem decodeDesc_packWord (w:Nat) :
    let td:=decodeDesc w
    BitVec.ofNat 32 w = packWord td.c0 td.c1 td.c2 td.c3:=by
  dsimp only [decodeDesc, packWord]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega
private theorem bv_and_mask (x:Word) (k:Nat) (hk:k ≤ 8) :
    x &&& W (2 ^ k - 1) = W (x.toNat % 2 ^ k):=by
  apply BitVec.eq_of_toNat_eq
  have h1:(W (2 ^ k - 1)).toNat = 2 ^ k - 1:=by
    have:2 ^ k ≤ 2 ^ 8:=Nat.pow_le_pow_right (by decide) hk
    exact bv_ofNat_toNat_of_lt (by omega)
  rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
  have:x.toNat % 2 ^ k < 2 ^ 64:=lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (by
    have:2 ^ k ≤ 2 ^ 8:=Nat.pow_le_pow_right (by decide) hk; omega)
  exact (bv_ofNat_toNat_of_lt this).symm
private theorem bv_ushiftRight_w (x:Word) (k:Nat) (hk:k < 64) :
    x >>> ((W k).toNat % 64) = x >>> k:=by
  rw [bv_ofNat_toNat_of_lt (by omega:k < 2 ^ 64), Nat.mod_eq_of_lt hk]
private theorem bv_sll_one_sub (k:Nat) (hk:1 ≤ k) (hk2:k ≤ 8) :
    (1#64 <<< ((W k).toNat % 64)) + 0xffffffffffffffff#64 = W (2 ^ k - 1):=by
  have hklt:k < 64:=by omega
  rw [bv_ofNat_toNat_of_lt (by omega:k < 2 ^ 64), Nat.mod_eq_of_lt hklt]
  have hpow:2 ^ k ≤ 2 ^ 8:=Nat.pow_le_pow_right (by decide) hk2
  have hpos:1 ≤ 2 ^ k:=Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega)]
  have hmod:2 ^ k % 2 ^ 64 = 2 ^ k:=Nat.mod_eq_of_lt (by omega)
  rw [show (0xffffffffffffffff#64:Word).toNat = 2 ^ 64 - 1 by decide,
      Nat.one_shiftLeft, hmod]
  have:2 ^ k + (2 ^ 64 - 1) = (2 ^ k - 1) + 2 ^ 64:=by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact (bv_ofNat_toNat_of_lt (by omega)).symm
private theorem inner_sub {im:Image} {pc:Word} (hc:CodeAt im (pc + W (4 * 44)) (vs 44 36))
    (i n:Nat) (h:i + n ≤ 80) (hlo:44 ≤ i:=by decide) :
    CodeAt im (pc + W (4 * i)) (vs i n):=by
  have h1:=CodeAt.sub hc (i - 44) n (by simp only [vs, List.length_take, List.length_drop, vc_len]; omega)
  have hpc:pc + W (4 * 44) + BitVec.ofNat 64 (4 * (i - 44)) = pc + W (4 * i):=by
    simp only [W, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hsl:((vs 44 36).drop (i - 44)).take n = vs i n:=by
    simp only [vs, List.drop_take, List.drop_drop, List.take_take]
    rw [show 44 + (i - 44) = i by omega, min_eq_left (by omega)]
  rwa [hpc, hsl] at h1
private theorem inner_fetch {im:Image} {pc:Word} (hc:CodeAt im (pc + W (4 * 44)) (vs 44 36))
    {s:MachineState} (i:Nat) (hi:i < 80) (hpc:s.pc = pc + W (4 * i))
    (hlo:44 ≤ i:=by decide) :
    fetch im s = decodeInstruction (vc[i]'(by rw [vc_len]; omega)):=by
  have hsub:=inner_sub hc i 1 (by omega) hlo
  have heq:vs i 1 = [vc[i]'(by rw [vc_len]; omega)]:=by
    simp only [vs]
    rw [List.drop_eq_getElem_cons (by rw [vc_len]; omega)]; rfl
  rw [heq] at hsub
  exact (CodeAt.fetch_at hsub 0 _ rfl s (by simpa [BitVec.add_zero] using hpc))
private theorem emit_run {im:Image} {pc:Word} (hc:CodeAt im (pc + W (4 * 44)) (vs 44 36)) :
    ∀ (w dst:Nat) (cell:Cell) (s:MachineState),
      1 ≤ w → w < 2 ^ 32 → dst % 4 = 0 → dst + 4 * w ≤ MEMORY_BYTES →
      s.pc = pc + W (4 * 67) →
      s.getReg .x5 = W w → s.getReg .x9 = W dst → s.getReg .x30 = cell.zeroExtend 64 →
      ∃ t, Steps im s (4 * w) (4 * w) t ∧ t.pc = pc + W (4 * 71) ∧
        Emitted s t dst (List.replicate w cell) ∧
        t.getReg .x9 = W (dst + 4 * w) ∧
        RegsPreserved [.x5, .x9] s t:=by
  have hm:MEMORY_BYTES = 2 ^ 24:=rfl
  intro w
  induction w with
  | zero => intro _ _ _ hw; omega
  | succ w ih =>
    intro dst cell s _ hw hd hz hpc hx5 hx9 hx30
    have hf67:fetch im s = some (.base (.SW .x9 .x30 0#12)):=(inner_fetch hc 67 (by decide) hpc).trans rfl
    have hs1:=step_sw hf67 (a:=dst) (by rw [hx9]; simp [signExtend12, W]) hd (by omega)
    set u1:=(s.setWord32 (W dst) ((s.getReg .x30).truncate 32)).setPC (s.pc + 4)
    have htrunc:(s.getReg .x30).truncate 32 = cell:=by
      rw [hx30]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
    have he1:Emitted s u1 dst [cell]:=by
      have e:=Emitted.one s cell hd (by omega)
      exact e.congr2 (fun _ => rfl) (fun q => by change (s.setWord32 (W dst) ((s.getReg .x30).truncate 32)).getMem q = (s.setWord32 (W dst) cell).getMem q; rw [htrunc])
    have hu1_pc:u1.pc = pc + W (4 * 68):=by
      simp only [u1, MachineState.setPC, hpc, W]; bv_omega
    have hu1_x5:u1.getReg .x5 = W (w + 1):=hx5
    have hu1_x9:u1.getReg .x9 = W dst:=hx9
    have hcA:=inner_sub hc 68 3 (by decide)
    let p2:=bEmitAdv.res.pc.eval u1 + ((pc + W (4 * 68)) - 0x1000#64)
    let u2:=bEmitAdv.res.st.toState u1 p2
    have hs2:Steps im u1 3 3 u2:=symRun_reloc bEmitAdv rfl hcA u1 hu1_pc trivial
    have hu2_mem : ∀ q, u2.getMem q = u1.getMem q:=mem_toState_nil rfl u1 p2
    have hu2_rp:RegsPreserved [.x5, .x9] u1 u2:=SymState.regsPreserved rfl u1 _
    have hu2_x5:u2.getReg .x5 = W w:=by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bEmitAdv.res, E.eval, hu1_x5]
      exact (add_neg1_of_pos (by omega) (by omega)).trans (W_congr (by omega))
    have hu2_x9:u2.getReg .x9 = W (dst + 4):=by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bEmitAdv.res, E.eval, hu1_x9]
      exact add_small dst 4
    have hu2_x5_cond:(u1.getReg .x5 + 0xffffffffffffffff#64 == 0#64) = decide (w = 0):=by
      have h:u1.getReg .x5 + 0xffffffffffffffff#64 = W w:=by
        simpa [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bEmitAdv.res, E.eval] using hu2_x5
      rw [h]
      by_cases h0:w = 0
      · subst h0; decide
      · rw [decide_eq_false h0, beq_eq_false_iff_ne]
        intro eq
        have:=congrArg BitVec.toNat eq
        rw [bv_ofNat_toNat_of_lt (by omega)] at this
        exact h0 this
    cases w with
    | zero =>
      have hu2_pc:u2.pc = pc + W (4 * 71):=by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bEmitAdv.res, E.eval, hu2_x5_cond]
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 68 3
      refine ⟨u2, hs1.trans hs2, hu2_pc, he1.congr hu2_mem, ?_, ?_⟩
      · simpa using hu2_x9
      · exact fun r hr => hu2_rp r hr
    | succ w' =>
      have hu2_pc:u2.pc = pc + W (4 * 67):=by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bEmitAdv.res, E.eval, hu2_x5_cond]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        have h:=rel_pc_sub pc 68 2 3 (by decide)
        simpa [W] using h
      have hu2_x30:u2.getReg .x30 = cell.zeroExtend 64:=(hu2_rp .x30 (by decide)).trans hx30
      obtain ⟨t, ht, htp, hte, htx9, htrp⟩ :=
        ih (dst + 4) cell u2 (by omega) (by omega) (by omega) (by omega) hu2_pc hu2_x5 hu2_x9 hu2_x30
      have htot:Steps im s (4 * (w' + 1 + 1)) (4 * (w' + 1 + 1)) t:=by
        have h:=(hs1.trans hs2).trans ht
        rw [show 1 + 3 + 4 * (w' + 1) = 4 * (w' + 1 + 1) by omega] at h
        exact h
      refine ⟨t, htot, htp, ?_, ?_, fun r hr => (htrp r hr).trans (hu2_rp r hr)⟩
      · have he:=(he1.congr hu2_mem).append hte hd (by simp; omega)
        simpa [List.replicate_succ] using he
      · rw [htx9]; exact W_congr (by omega)
private theorem d2_run (wt:List Nat) (off:Nat) (hw:wt.length ≤ 38) (ho:off ≤ 48) (oa:off % 8 = 0) {im:Image} {pc:Word} (hc:CodeAt im (pc + W (4 * 44)) (vs 44 36))
    {src:Nat} (hsrc_al:src % 8 = 0) (hsrc_lo:0xfff7b0 ≤ src) (hsrc_hi:src + 352 ≤ MEMORY_BYTES)
    {td:TabDesc} (hvd:ValidDesc td) :
    ∀ (n d0 d1 rem2 d2 dst:Nat) (bs:BitSt) (s:MachineState),
      1 ≤ n → d0 < 256 → d1 < 256 → rem2 < 256 → d2 + n - 1 ≤ rem2 →
      bs.avail ≤ 64 → dst % 4 = 0 →
      (vfRunD2W wt td d0 d1 rem2 d2 n bs).2.2.idx ≤ wt.length →
      dst + 4 * (vfRunD2W wt td d0 d1 rem2 d2 n bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE wt) (src + off) s →
      s.pc = pc + W (4 * 58) →
      d2 + n - 1 = min td.c2 rem2 →
      s.getReg .x16 = W td.c2 → s.getReg .x29 = W rem2 →
      s.getReg .x9 = W dst →
      s.getReg .x11 = W (src + off + 8 * bs.idx) →
      (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) →
      s.getReg .x13 = W bs.avail →
      s.getReg .x19 = W td.bw →
      s.getReg .x20 = W td.bits →
      s.getReg .x21 = W (2 ^ td.bits - 1) →
      s.getReg .x25 = W d2 →
      s.getReg .x30 = (packWord d0 d1 d2 (rem2 - d2)).zeroExtend 64 →
      s.getReg .x31 = 0xffffffffff010000#64 →
      let res:=vfRunD2W wt td d0 d1 rem2 d2 n bs
      ∃ t, Steps im s res.2.1 res.2.1 t ∧ t.pc = pc + W (4 * 75) ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + off + 8 * res.2.2.idx) ∧
        (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
        t.getReg .x13 = W res.2.2.avail ∧
        RegsPreserved [.x5, .x9, .x11, .x12, .x13, .x25, .x30] s t:=by
  have hm:MEMORY_BYTES = 2 ^ 24:=rfl
  obtain ⟨_, _, hcap, _, _, hbw, hbits1, hbits8, _⟩:=hvd
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro d0 d1 rem2 d2 dst bs s _ hd0 hd1 hrem hd2le hav hd hidx hdst hwt
      hpc hmin hx16 hx29 hx9 hx11 hx12 hx13 hx19 hx20 hx21 hx25 hx30 hx31
    dsimp only [vfRunD2W] at hidx hdst ⊢
    set nw:=nextWtW wt td bs
    set w:=nw.1
    set refSteps:=nw.2.1
    set bs1:=nw.2.2
    set word:=packWord d0 d1 d2 (rem2 - d2)
    set rest:=vfRunD2W wt td d0 d1 rem2 (d2 + 1) n bs1
    have hidx1:bs1.idx ≤ wt.length:=le_trans (vfRunD2_idx_leW wt td d0 d1 rem2 n (d2 + 1) bs1) hidx
    have hcRC:=inner_sub hc 58 1 (by decide)
    let p1:=bRefChk.res.pc.eval s + ((pc + W (4 * 58)) - 0x1000#64)
    let u1:=bRefChk.res.st.toState s p1
    have hs1:Steps im s 1 1 u1:=symRun_reloc bRefChk rfl hcRC s hpc trivial
    have hu1_mem : ∀ q, u1.getMem q = s.getMem q:=mem_toState_nil rfl s p1
    have hu1_reg : ∀ r, u1.getReg r = s.getReg r:=fun r => (show RegsPreserved [] s u1 from SymState.regsPreserved rfl s p1) r (by simp)
    have hchk:(s.getReg .x13).slt (s.getReg .x20) = decide (bs.avail < td.bits):=by
      rw [hx13, hx20]; exact slt_ofNat (by omega) (by omega)
    have hphase1 :
        ∃ u2, Steps im s refSteps refSteps u2 ∧ u2.pc = pc + W (4 * 62) ∧
          (∀ q, u2.getMem q = s.getMem q) ∧
          u2.getReg .x11 = W (src + off + 8 * bs1.idx) ∧
          u2.getReg .x12 = (if bs.avail < td.bits then W (wt.getD bs.idx 0) else bs.buf) ∧
          u2.getReg .x13 = W (if bs.avail < td.bits then 64 else bs.avail) ∧
          RegsPreserved [.x11, .x12, .x13] s u2:=by
      by_cases hlt:bs.avail < td.bits
      · have href:refSteps = 4:=by simp [refSteps, nw, nextWtW, hlt]
        have hbs1i:bs1.idx = bs.idx + 1:=by simp [bs1, nw, nextWtW, hlt]
        have hu1_pc:u1.pc = pc + W (4 * 59):=by
          simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bRefChk.res, E.eval, hchk, decide_eq_true hlt,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact rel_pc pc 58 1
        have hcRD:=inner_sub hc 59 3 (by decide)
        have hidxlt:bs.idx < wt.length:=by omega
        have hob:bRefDo.res.obligs u1:=by
          simp only [bRefDo.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_reg, hx11, BinOp.eval, BitVec.add_zero]
          apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
        let p2:=bRefDo.res.pc.eval u1 + ((pc + W (4 * 59)) - 0x1000#64)
        let u2:=bRefDo.res.st.toState u1 p2
        have hs2:Steps im u1 3 3 u2:=symRun_reloc bRefDo rfl hcRD u1 hu1_pc hob
        have hu2_pc:u2.pc = pc + W (4 * 62):=by
          simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bRefDo.res, E.eval]
          exact rel_pc pc 59 3
        refine ⟨u2, by rw [href]; exact hs1.trans hs2, hu2_pc, fun q => (mem_toState_nil rfl u1 p2 q).trans (hu1_mem q), ?_, ?_, ?_, ?_⟩
        · simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bRefDo.res, E.eval, hu1_reg, hx11, hbs1i]
          exact (add_small _ 8).trans (W_congr (by omega))
        · rw [if_pos hlt]
          simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bRefDo.res, E.eval, hu1_reg, hx11, hu1_mem]
          exact dataAt_word hwt hidxlt
        · rw [if_pos hlt]
          simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bRefDo.res, E.eval, W]
        · have hru:RegsPreserved [.x11, .x12, .x13] u1 u2:=SymState.regsPreserved rfl u1 _
          exact fun r hr => (hru r hr).trans (hu1_reg r)
      · have href:refSteps = 1:=by simp [refSteps, nw, nextWtW, hlt]
        have hbs1i:bs1.idx = bs.idx:=by simp [bs1, nw, nextWtW, hlt]
        have hu1_pc:u1.pc = pc + W (4 * 62):=by
          simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bRefChk.res, E.eval, hchk, decide_eq_false hlt,
            Bool.not_false, ↓reduceIte]
          exact rel_pc pc 58 4
        refine ⟨u1, by rw [href]; exact hs1, hu1_pc, hu1_mem, ?_, ?_, ?_, ?_⟩
        · rw [hu1_reg, hx11, hbs1i]
        · rw [if_neg hlt, hu1_reg, hx12 (by omega)]
        · rw [if_neg hlt, hu1_reg, hx13]
        · intro r _; exact hu1_reg r
    obtain ⟨u2, hsu2, hu2_pc, hu2_mem, hu2_x11, hu2_x12, hu2_x13, hu2_rp⟩:=hphase1
    have hcRW:=inner_sub hc 62 5 (by decide)
    let p3:=bReadWt.res.pc.eval u2 + ((pc + W (4 * 62)) - 0x1000#64)
    let u3:=bReadWt.res.st.toState u2 p3
    have hs3:Steps im u2 5 5 u3:=symRun_reloc bReadWt rfl hcRW u2 hu2_pc trivial
    have hu3_mem : ∀ q, u3.getMem q = s.getMem q:=fun q => (mem_toState_nil rfl u2 p3 q).trans (hu2_mem q)
    have hu2_x19:u2.getReg .x19 = W td.bw:=(hu2_rp .x19 (by decide)).trans hx19
    have hu2_x20:u2.getReg .x20 = W td.bits:=(hu2_rp .x20 (by decide)).trans hx20
    have hu2_x21:u2.getReg .x21 = W (2 ^ td.bits - 1):=(hu2_rp .x21 (by decide)).trans hx21
    have hw_lt:w < 2 ^ 32:=by
      have:2 ^ td.bits ≤ 2 ^ 8:=Nat.pow_le_pow_right (by decide) hbits8
      have hpos:0 < 2 ^ td.bits:=Nat.two_pow_pos _
      have hsub:2 ^ td.bits - 1 + 1 = 2 ^ td.bits:=Nat.sub_add_cancel (Nat.one_le_two_pow)
      simp only [w, nw, nextWtW]; split <;> dsimp
      · rw [hsub]; have:=Nat.mod_lt (W (wt.getD bs.idx 0)).toNat hpos; omega
      · rw [hsub]; have:=Nat.mod_lt bs.buf.toNat hpos; omega
    have hu3_x5:u3.getReg .x5 = W w:=by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval, hu2_x12, hu2_x19, hu2_x21]
      rw [bv_and_mask _ td.bits hbits8]
      simp only [W, ← BitVec.ofNat_add]
      congr 1
      have hpos:1 ≤ 2 ^ td.bits:=Nat.one_le_two_pow
      simp only [w, nw, nextWtW]; split <;> dsimp <;> rw [Nat.sub_add_cancel hpos]
    have hu3_x12:u3.getReg .x12 = bs1.buf:=by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval, hu2_x12, hu2_x20]
      rw [bv_ushiftRight_w _ td.bits (by omega)]
      simp only [bs1, nw, nextWtW]; split <;> rfl
    have hav1_ge:td.bits ≤ (if bs.avail < td.bits then 64 else bs.avail):=by split <;> omega
    have hav1_le:(if bs.avail < td.bits then 64 else bs.avail) ≤ 64:=by split <;> omega
    have hu3_x13:u3.getReg .x13 = W bs1.avail:=by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval, hu2_x13, hu2_x20]
      have hbs1a:bs1.avail = (if bs.avail < td.bits then 64 else bs.avail) - td.bits:=by
        simp only [bs1, nw, nextWtW]; split <;> rfl
      rw [hbs1a]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
      have:2 ^ 64 - td.bits + (if bs.avail < td.bits then 64 else bs.avail) =
          ((if bs.avail < td.bits then 64 else bs.avail) - td.bits) + 2 ^ 64:=by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hu3_rp:RegsPreserved [.x5, .x12, .x13] u2 u3:=SymState.regsPreserved rfl u2 _
    have hu3_rps:RegsPreserved [.x5, .x11, .x12, .x13] s u3 :=
      rp_sub (rp_trans hu2_rp hu3_rp) (by decide)
    have hbeq:((u2.getReg .x12 &&& u2.getReg .x21) + u2.getReg .x19 == 0#64) = decide (w = 0):=by
      have h:(u2.getReg .x12 &&& u2.getReg .x21) + u2.getReg .x19 = W w:=by
        simpa [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval] using hu3_x5
      rw [h]
      by_cases hw0:w = 0
      · rw [hw0]; decide
      · rw [decide_eq_false hw0, beq_eq_false_iff_ne]
        intro eq; have:=congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hw0 this
    have hphase3 :
        ∃ u4, Steps im u3 (4 * w) (4 * w) u4 ∧ u4.pc = pc + W (4 * 71) ∧
          Emitted s u4 dst (List.replicate w word) ∧
          u4.getReg .x9 = W (dst + 4 * w) ∧
          RegsPreserved [.x5, .x9] u3 u4:=by
      by_cases hw0:w = 0
      · have hu3_pc:u3.pc = pc + W (4 * 71):=by
          simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bReadWt.res, E.eval, hbeq, decide_eq_true hw0, ↓reduceIte]
          exact rel_pc pc 62 9
        refine ⟨u3, by rw [hw0]; exact Steps.refl _, hu3_pc, ?_, ?_, fun _ _ => rfl⟩
        · rw [hw0]; exact (Emitted.nil s dst).congr hu3_mem
        · rw [hw0, Nat.mul_zero, Nat.add_zero]; exact (hu3_rps .x9 (by decide)).trans hx9
      · have hu3_pc:u3.pc = pc + W (4 * 67):=by
          simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bReadWt.res, E.eval, hbeq, decide_eq_false hw0,
            Bool.false_eq_true, ↓reduceIte]
          exact rel_pc pc 62 5
        have hdstw:dst + 4 * w ≤ MEMORY_BYTES:=by
          simp only [List.length_append, List.length_replicate] at hdst; omega
        obtain ⟨u4, hsu4, hu4_pc, he4, hu4_x9, hu4_rp⟩ :=
          emit_run hc w dst word u3 (by omega) hw_lt hd hdstw hu3_pc hu3_x5
            ((hu3_rps .x9 (by decide)).trans hx9) ((hu3_rps .x30 (by decide)).trans hx30)
        refine ⟨u4, hsu4, hu4_pc, ?_, hu4_x9, hu4_rp⟩
        exact ⟨he4.1, ⟨fun i ha hi ho => (he4.2.slot i ha hi ho).trans (by simp [RankBoot.read, MachineState.getWord32, hu3_mem]),
          fun q hq => (he4.2.mem q hq).trans (hu3_mem q)⟩⟩
    obtain ⟨u4, hsu4, hu4_pc, he4, hu4_x9, hu4_rp⟩:=hphase3
    have hu4_rps:RegsPreserved [.x5, .x9, .x11, .x12, .x13] s u4 :=
      rp_sub (rp_trans hu3_rps hu4_rp) (by decide)
    have hcDN:=inner_sub hc 71 3 (by decide)
    let p5:=vD2Next.res.pc.eval u4 + ((pc + W (4 * 71)) - 0x1000#64)
    let w5:=vD2Next.res.st.toState u4 p5
    have hw5:Steps im u4 3 3 w5:=symRun_reloc vD2Next rfl hcDN u4 hu4_pc trivial
    have hw5_mem : ∀ q, w5.getMem q = u4.getMem q:=mem_toState_nil rfl u4 p5
    have hw5_rp:RegsPreserved [.x25, .x30] u4 w5:=SymState.regsPreserved rfl u4 _
    have hw5_rps:RegsPreserved [.x5, .x9, .x11, .x12, .x13, .x25, .x30] s w5 :=
      rp_sub (rp_trans hu4_rps hw5_rp) (by decide)
    have hu4_x25:u4.getReg .x25 = W d2:=(hu4_rps .x25 (by decide)).trans hx25
    have hw5_x25:w5.getReg .x25 = W (d2 + 1):=by
      simp only [w5, SymState.toState_getReg, RegFile.get, BinOp.eval, vD2Next.res, E.eval, hu4_x25]
      exact add_small d2 1
    have ha:u4.getReg .x16 = W td.c2:=(hu4_rps .x16 (by decide)).trans hx16
    have hb:u4.getReg .x29 = W rem2:=(hu4_rps .x29 (by decide)).trans hx29
    have test:(u4.getReg .x16).slt (u4.getReg .x25 + 1#64) = decide (td.c2 < d2 + 1):=by
      rw [ha, hu4_x25, add_small d2 1, slt_ofNat (by omega) (by omega)]
    have dual : ∃ u, Steps im u4 (3 + (if td.c2 < d2 + 1 then 0 else 1)) (3 + (if td.c2 < d2 + 1 then 0 else 1)) u ∧
        u.pc = (if n = 0 then pc + W (4 * 75) else pc + W (4 * 58)) ∧
        (∀ q, u.getMem q = w5.getMem q) ∧ (∀ r, u.getReg r = w5.getReg r):=by
      by_cases h:td.c2 < d2 + 1
      · rw [if_pos h, if_pos (show n = 0 by omega)]
        refine ⟨w5, hw5, ?_, fun _ => rfl, fun _ => rfl⟩
        simp only [w5,p5,SymState.toState_pc,CmpOp.eval,BinOp.eval,vD2Next.res,E.eval,test,decide_eq_true h,↓reduceIte]
        exact rel_pc pc 71 4
      · rw [if_neg h]
        have hp:w5.pc = pc + W (4 * 74):=by
          simp only [w5,p5,SymState.toState_pc,CmpOp.eval,BinOp.eval,vD2Next.res,E.eval,test,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
          exact rel_pc pc 71 3
        let pp:=vD2Ret.res.pc.eval w5 + ((pc + W (4 * 74)) - 0x1000#64)
        let z:=vD2Ret.res.st.toState w5 pp
        have hz:Steps im w5 1 1 z:=symRun_reloc vD2Ret rfl (inner_sub hc 74 1 (by decide)) w5 hp trivial
        have hreg:RegsPreserved [] w5 z:=SymState.regsPreserved rfl w5 _
        refine ⟨z, hw5.trans hz, ?_, mem_toState_nil rfl w5 pp, fun r => hreg r (by simp)⟩
        have ht:(w5.getReg .x29).slt (w5.getReg .x25) = decide (n = 0):=by
          rw [(hw5_rp .x29 (by decide)).trans hb, hw5_x25, slt_ofNat (by omega) (by omega)]
          exact decide_eq_decide.mpr (by omega)
        simp only [z,pp,SymState.toState_pc,CmpOp.eval,BinOp.eval,vD2Ret.res,E.eval,ht]
        by_cases hn:n = 0
        · simp only [if_pos hn,decide_eq_true hn,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          exact rel_pc pc 74 1
        · simp only [if_neg hn,decide_eq_false hn,Bool.not_false,↓reduceIte]
          have e:=rel_pc_sub pc 74 0 16 (by decide)
          simpa [W] using e
    obtain ⟨u5, hs5, hnext, hm', hr'⟩:=dual
    have hu5_mem : ∀ q, u5.getMem q = u4.getMem q:=fun q => (hm' q).trans (hw5_mem q)
    have hu5_rp:RegsPreserved [.x25, .x30] u4 u5:=fun r h => (hr' r).trans (hw5_rp r h)
    have hu5_x25:=(hr' .x25).trans hw5_x25
    have hu5_rps:RegsPreserved [.x5, .x9, .x11, .x12, .x13, .x25, .x30] s u5 :=
      rp_sub (rp_trans hu4_rps hu5_rp) (by decide)
    have hstep1:Steps im s (refSteps + 5 + 4 * w + (3 + (if td.c2 < d2 + 1 then 0 else 1))) (refSteps + 5 + 4 * w + (3 + (if td.c2 < d2 + 1 then 0 else 1))) u5:=by
      have h:=((hsu2.trans hs3).trans hsu4).trans hs5
      simpa [Nat.add_assoc] using h
    have hu5_x11:u5.getReg .x11 = W (src + off + 8 * bs1.idx) :=
      (hu5_rp .x11 (by decide)).trans ((hu4_rp .x11 (by decide)).trans ((hu3_rp .x11 (by decide)).trans hu2_x11))
    have hu5_x12:u5.getReg .x12 = bs1.buf :=
      (hu5_rp .x12 (by decide)).trans ((hu4_rp .x12 (by decide)).trans hu3_x12)
    have hu5_x13:u5.getReg .x13 = W bs1.avail :=
      (hu5_rp .x13 (by decide)).trans ((hu4_rp .x13 (by decide)).trans hu3_x13)
    have hu5_x9:u5.getReg .x9 = W (dst + 4 * w):=(hu5_rp .x9 (by decide)).trans hu4_x9
    cases n with
    | zero =>
      have hu5_pc:u5.pc = pc + W (4 * 75):=by simpa using hnext
      refine ⟨u5, by simpa [rest, vfRunD2W] using hstep1, hu5_pc, ?_, ?_, hu5_x11, fun _ => hu5_x12, hu5_x13, hu5_rps⟩
      · simpa [rest, vfRunD2W] using he4.congr hu5_mem
      · simpa [rest, vfRunD2W] using hu5_x9
    | succ n' =>
      have hu5_pc:u5.pc = pc + W (4 * 58):=by simpa using hnext
      have hu5_x30:u5.getReg .x30 = (packWord d0 d1 (d2 + 1) (rem2 - (d2 + 1))).zeroExtend 64:=by
        simp only [hr', w5, SymState.toState_getReg, RegFile.get, BinOp.eval, vD2Next.res, E.eval,
          (hu4_rps .x30 (by decide)).trans hx30, (hu4_rps .x31 (by decide)).trans hx31]
        rw [show rem2 - (d2 + 1) = rem2 - d2 - 1 by omega]
        exact packWord_step (d2:=d2) (d3:=rem2 - d2) hd0 hd1 (by omega) (by omega) (by omega)
      have hdst1:dst + 4 * w + 4 * rest.1.length ≤ 0xfff7b0:=by
        simp only [List.length_append, List.length_replicate] at hdst; omega
      have hwt5:DataAt (wordsLE wt) (src + off) u5 :=
        (he4.congr hu5_mem).keep_data hwt (by simp; omega) (by rw [wordsLE_length]; omega)
      have hbs1av:bs1.avail ≤ 64:=nextWt_avail_leW wt td bs hav
      obtain ⟨t, ht, htp, hte, htx9, htx11, htx12, htx13, htrp⟩ :=
        ih d0 d1 rem2 (d2 + 1) (dst + 4 * w) bs1 u5 (by omega) hd0 hd1 hrem (by omega) hbs1av
          (by omega) hidx hdst1 hwt5 hu5_pc
          (by omega) ((hu5_rps .x16 (by decide)).trans hx16) ((hu5_rps .x29 (by decide)).trans hx29)
          hu5_x9 hu5_x11 (fun _ => hu5_x12) hu5_x13
          ((hu5_rps .x19 (by decide)).trans hx19)
          ((hu5_rps .x20 (by decide)).trans hx20)
          ((hu5_rps .x21 (by decide)).trans hx21)
          hu5_x25 hu5_x30 ((hu5_rps .x31 (by decide)).trans hx31)
      have he_all:Emitted s t dst (List.replicate w word ++ rest.1) :=
        (he4.congr hu5_mem).append (by simpa [List.length_replicate] using hte) hd (by simp; omega)
      change t.getReg .x9 = W (dst + 4 * w + 4 * rest.1.length) at htx9
      refine ⟨t, hstep1.trans ht, htp, he_all, ?_, htx11, htx12, htx13,
        rp_sub (rp_trans hu5_rps htrp) (by decide)⟩
      · rw [htx9, List.length_append, List.length_replicate]; exact W_congr (by omega)
private theorem d1_run (wt:List Nat) (off:Nat) (hw:wt.length ≤ 38) (ho:off ≤ 48) (oa:off % 8 = 0) {im:Image} {pc:Word} (hc:CodeAt im (pc + W (4 * 44)) (vs 44 36))
    {src:Nat} (hsrc_al:src % 8 = 0) (hsrc_lo:0xfff7b0 ≤ src) (hsrc_hi:src + 352 ≤ MEMORY_BYTES)
    {td:TabDesc} (hvd:ValidDesc td) :
    ∀ (n d0 rem1 d1 dst:Nat) (bs:BitSt) (s:MachineState),
      1 ≤ n → d0 < 256 → rem1 < 256 → d1 + n - 1 ≤ rem1 →
      bs.avail ≤ 64 → dst % 4 = 0 →
      (vfRunD1W wt td d0 rem1 d1 n bs).2.2.idx ≤ wt.length →
      dst + 4 * (vfRunD1W wt td d0 rem1 d1 n bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE wt) (src + off) s →
      s.pc = pc + W (4 * 46) →
      s.getReg .x9 = W dst →
      s.getReg .x11 = W (src + off + 8 * bs.idx) →
      (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) →
      s.getReg .x13 = W bs.avail →
      s.getReg .x16 = W td.c2 →
      s.getReg .x17 = W td.c3 →
      s.getReg .x19 = W td.bw →
      s.getReg .x20 = W td.bits →
      s.getReg .x21 = W (2 ^ td.bits - 1) →
      s.getReg .x23 = W d0 →
      s.getReg .x24 = W d1 →
      d1 + n - 1 = min td.c1 rem1 → s.getReg .x15 = W td.c1 →
      s.getReg .x28 = W rem1 →
      s.getReg .x31 = 0xffffffffff010000#64 →
      let res:=vfRunD1W wt td d0 rem1 d1 n bs
      ∃ t, Steps im s res.2.1 res.2.1 t ∧ t.pc = pc + W (4 * 78) ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + off + 8 * res.2.2.idx) ∧
        (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
        t.getReg .x13 = W res.2.2.avail ∧
        RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x24, .x25, .x29, .x30] s t:=by
  have hm:MEMORY_BYTES = 2 ^ 24:=rfl
  have hvd':=hvd
  obtain ⟨_, hcap, hc2, hc3, _, hcap, _, hcap, _⟩:=hvd
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro d0 rem1 d1 dst bs s _ hd0 hrem hd1le hav hd hidx hdst hwt
      hpc hx9 hx11 hx12 hx13 hx16 hx17 hx19 hx20 hx21 hx23 hx24 hmin hx15 hx28 hx31
    dsimp only [vfRunD1W] at hidx hdst ⊢
    set rem2:=rem1 - d1
    set d2lo:=rem2 - td.c3
    set d2hi:=min td.c2 rem2
    set loCost:=if td.c3 ≤ rem2 then 3 else 4
    set hiCost:=(0:Nat)
    have hpre :
        ∃ u2, Steps im s (loCost + hiCost + 1) (loCost + hiCost + 1) u2 ∧
          u2.pc = (if d2hi < d2lo then pc + W (4 * 75) else pc + W (4 * 51)) ∧
          (∀ q, u2.getMem q = s.getMem q) ∧
          u2.getReg .x29 = W rem2 ∧ u2.getReg .x25 = W d2lo ∧
          RegsPreserved [.x7, .x25, .x29] s u2:=by
      have hc2A:=inner_sub hc 46 3 (by decide)
      let p1:=bD2A.res.pc.eval s + ((pc + W (4 * 46)) - 0x1000#64)
      let u1:=bD2A.res.st.toState s p1
      have hs1:Steps im s 3 3 u1:=symRun_reloc bD2A rfl hc2A s hpc trivial
      have hu1_x29:u1.getReg .x29 = W rem2:=by
        simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2A.res, E.eval, hx28, hx24]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega)]
        have:2 ^ 64 - d1 + rem1 = (rem1 - d1) + 2 ^ 64:=by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hrem2_sub:s.getReg .x28 - s.getReg .x24 = W rem2:=by
        simpa [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2A.res, E.eval] using hu1_x29
      have hslt_lo:(s.getReg .x28 - s.getReg .x24 - s.getReg .x17).slt 0#64 = decide (rem2 < td.c3):=by
        rw [hrem2_sub, hx17]; exact slt_sub_zero (by omega) (by omega)
      have hu1_rp:RegsPreserved [.x25, .x29] s u1:=SymState.regsPreserved rfl s _
      have hmid : ∃ um, Steps im s loCost loCost um ∧
          um.pc = pc + W (4 * 50) ∧
          (∀ q, um.getMem q = s.getMem q) ∧
          um.getReg .x29 = W rem2 ∧ um.getReg .x25 = W d2lo ∧
          RegsPreserved [.x7, .x25, .x29] s um:=by
        by_cases hle:td.c3 ≤ rem2
        · have hlo:loCost = 3:=if_pos hle
          have hu1_pc:u1.pc = pc + W (4 * 50):=by
            simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2A.res, E.eval, hslt_lo,
              decide_eq_false (by omega : ¬(rem2 < td.c3)), Bool.not_false, ↓reduceIte]
            exact rel_pc pc 46 4
          have hu1_x25:u1.getReg .x25 = W d2lo:=by
            simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2A.res, E.eval, hrem2_sub, hx17]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
                bv_ofNat_toNat_of_lt (by omega)]
            have:2 ^ 64 - td.c3 + rem2 = (rem2 - td.c3) + 2 ^ 64:=by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact ⟨u1, by rw [hlo]; exact hs1, hu1_pc, mem_toState_nil rfl s p1, hu1_x29, hu1_x25, rp_sub hu1_rp (by decide)⟩
        · have hlo:loCost = 4:=if_neg hle
          have hd2lo0:d2lo = 0:=by omega
          have hu1_pc:u1.pc = pc + W (4 * 49):=by
            simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2A.res, E.eval, hslt_lo,
              decide_eq_true (by omega:rem2 < td.c3), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact rel_pc pc 46 3
          have hc2B:=inner_sub hc 49 1 (by decide)
          let pm:=vD2B.res.pc.eval u1 + ((pc + W (4 * 49)) - 0x1000#64)
          let um:=vD2B.res.st.toState u1 pm
          have hsm:Steps im u1 1 1 um:=symRun_reloc vD2B rfl hc2B u1 hu1_pc trivial
          have hum_pc:um.pc = pc + W (4 * 50):=by
            simp only [um,pm,SymState.toState_pc,vD2B.res,E.eval]
            exact rel_pc pc 49 1
          have hum_rp:RegsPreserved [.x7, .x25] u1 um:=SymState.regsPreserved rfl u1 _
          refine ⟨um, by rw [hlo]; exact hs1.trans hsm, hum_pc, fun q => (mem_toState_nil rfl u1 pm q).trans (mem_toState_nil rfl s p1 q),
            (hum_rp .x29 (by decide)).trans hu1_x29,
            by rw [hd2lo0]; rfl,
            rp_sub (rp_trans hu1_rp hum_rp) (by decide)⟩
      obtain ⟨um, hsum, hum_pc, hum_mem, hum_x29, hum_x25, hum_rp⟩:=hmid
      have hc2E:=inner_sub hc 50 1 (by decide)
      let p2:=vD2E.res.pc.eval um + ((pc + W (4 * 50)) - 0x1000#64)
      let u2:=vD2E.res.st.toState um p2
      have hs2:Steps im um 1 1 u2:=symRun_reloc vD2E rfl hc2E um hum_pc trivial
      have hu2_reg : ∀ r, u2.getReg r = um.getReg r:=fun r => (show RegsPreserved [] um u2 from SymState.regsPreserved rfl um p2) r (by simp)
      have hslt_e:(um.getReg .x16).slt (um.getReg .x25) = decide (d2hi < d2lo):=by
        rw [(hum_rp .x16 (by decide)).trans hx16, hum_x25, slt_ofNat (by omega) (by omega)]
        exact decide_eq_decide.mpr (by omega)
      have hu2_pc:u2.pc = if d2hi < d2lo then pc + W (4 * 75) else pc + W (4 * 51):=by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, vD2E.res, E.eval, hslt_e]
        by_cases hlt:d2hi < d2lo
        · rw [if_pos hlt, decide_eq_true hlt]; simp only [↓reduceIte]; exact rel_pc pc 50 25
        · rw [if_neg hlt, decide_eq_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 50 1
      refine ⟨u2,  hsum.trans hs2, hu2_pc, fun q => (mem_toState_nil rfl um p2 q).trans (hum_mem q),
        (hu2_reg .x29).trans hum_x29, (hu2_reg .x25).trans hum_x25,
        fun r hr => (hu2_reg r).trans (hum_rp r hr)⟩
    obtain ⟨u2, hsu2, hu2_pc, hu2_mem, hu2_x29, hu2_x25, hu2_rp⟩:=hpre
    set d2Res:=if d2hi < d2lo then ([], 1, bs) else
      let r:=vfRunD2W wt td d0 d1 rem2 d2lo (d2hi + 1 - d2lo) bs; (r.1, 8 + r.2.1, r.2.2)
    set d2Out:=d2Res.1
    set d2Steps:=d2Res.2.1
    set bs1:=d2Res.2.2
    have hbody :
        ∃ u3, Steps im s (loCost + hiCost + d2Steps) (loCost + hiCost + d2Steps) u3 ∧
          u3.pc = pc + W (4 * 75) ∧ Emitted s u3 dst d2Out ∧
          u3.getReg .x9 = W (dst + 4 * d2Out.length) ∧
          u3.getReg .x11 = W (src + off + 8 * bs1.idx) ∧
          (bs1.avail ≠ 0 → u3.getReg .x12 = bs1.buf) ∧ u3.getReg .x13 = W bs1.avail ∧
          RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x25, .x29, .x30] s u3:=by
      by_cases hlt:d2hi < d2lo
      · rw [if_pos hlt] at hu2_pc
        have hr:d2Out = [] ∧ d2Steps = 1 ∧ bs1 = bs:=by simp [d2Out, d2Steps, bs1, d2Res, hlt]
        obtain ⟨ho, hs, hb⟩:=hr
        rw [ho, hs, hb]
        refine ⟨u2, hsu2, hu2_pc, (Emitted.nil s dst).congr hu2_mem, ?_, ?_, ?_, ?_,
          rp_sub hu2_rp (by decide)⟩
        · simpa using (hu2_rp .x9 (by decide)).trans hx9
        · exact (hu2_rp .x11 (by decide)).trans hx11
        · exact fun h => (hu2_rp .x12 (by decide)).trans (hx12 h)
        · exact (hu2_rp .x13 (by decide)).trans hx13
      · rw [if_neg hlt] at hu2_pc
        set r2:=vfRunD2W wt td d0 d1 rem2 d2lo (d2hi + 1 - d2lo) bs
        have hr:d2Out = r2.1 ∧ d2Steps = 8 + r2.2.1 ∧ bs1 = r2.2.2:=by
          simp [d2Out, d2Steps, bs1, d2Res, r2, hlt]
        obtain ⟨hd2o, hs, hb⟩:=hr
        have hcW:=inner_sub hc 51 7 (by decide)
        let pw:=bD2Word.res.pc.eval u2 + ((pc + W (4 * 51)) - 0x1000#64)
        let uw:=bD2Word.res.st.toState u2 pw
        have hsw:Steps im u2 7 7 uw:=symRun_reloc bD2Word rfl hcW u2 hu2_pc trivial
        have huw_pc:uw.pc = pc + W (4 * 58):=by
          simp only [uw, pw, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2Word.res, E.eval]
          exact rel_pc pc 51 7
        have huw_rp:RegsPreserved [.x5, .x30] u2 uw:=SymState.regsPreserved rfl u2 _
        have huw_rps:RegsPreserved [.x5, .x7, .x25, .x29, .x30] s uw :=
          rp_sub (rp_trans hu2_rp huw_rp) (by decide)
        have huw_x30:uw.getReg .x30 = (packWord d0 d1 d2lo (rem2 - d2lo)).zeroExtend 64:=by
          simp only [uw, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2Word.res, E.eval,
            (hu2_rp .x23 (by decide)).trans hx23, (hu2_rp .x24 (by decide)).trans hx24, hu2_x25, hu2_x29]
          have hsh8:(W d1 <<< ((8#64:Word).toNat % 64)) = W d1 <<< 8:=rfl
          have hsh16:(W d2lo <<< ((16#64:Word).toNat % 64)) = W d2lo <<< 16:=rfl
          have hsh24:((W rem2 - W d2lo) <<< ((24#64:Word).toNat % 64)) = (W rem2 - W d2lo) <<< 24:=rfl
          rw [hsh8, hsh16, hsh24]
          exact packWord_init hd0 (by omega) (by omega) (by omega)
        have hidx2:r2.2.2.idx ≤ wt.length:=by
          have h1:=vfRunD1_idx_leW wt td d0 rem1 n (d1 + 1) r2.2.2
          rw [hb] at hidx; exact le_trans h1 hidx
        have hdst2:dst + 4 * r2.1.length ≤ 0xfff7b0:=by
          rw [hd2o, List.length_append] at hdst; omega
        have huw_mem : ∀ q, uw.getMem q = s.getMem q:=fun q => (mem_toState_nil rfl u2 pw q).trans (hu2_mem q)
        have hwt_uw:DataAt (wordsLE wt) (src + off) uw:=by
          apply DpBoot.keep_data hwt (fun q _ _ => huw_mem q) (by rw [wordsLE_length]; omega)
        obtain ⟨u3, hsu3, hu3_pc, he3, hu3_x9, hu3_x11, hu3_x12, hu3_x13, hu3_rp⟩ :=
          d2_run wt off hw ho oa hc hsrc_al hsrc_lo hsrc_hi hvd' (d2hi + 1 - d2lo) d0 d1 rem2 d2lo dst bs uw
            (by omega) hd0 (by omega) (by omega) (by omega) hav hd hidx2 hdst2 hwt_uw huw_pc
            (by omega) ((huw_rps .x16 (by decide)).trans hx16) ((huw_rp .x29 (by decide)).trans hu2_x29)
            ((huw_rps .x9 (by decide)).trans hx9)
            ((huw_rps .x11 (by decide)).trans hx11)
            (fun h => (huw_rps .x12 (by decide)).trans (hx12 h))
            ((huw_rps .x13 (by decide)).trans hx13)
            ((huw_rps .x19 (by decide)).trans hx19)
            ((huw_rps .x20 (by decide)).trans hx20)
            ((huw_rps .x21 (by decide)).trans hx21)
            ((huw_rp .x25 (by decide)).trans hu2_x25)
            huw_x30
            ((huw_rps .x31 (by decide)).trans hx31)
        have htot:Steps im s (loCost + hiCost + (8 + r2.2.1)) (loCost + hiCost + (8 + r2.2.1)) u3:=by
          have h:=(hsu2.trans hsw).trans hsu3
          rw [show loCost + hiCost + 1 + 7 + r2.2.1 = loCost + hiCost + (8 + r2.2.1) by omega] at h
          exact h
        rw [hd2o, hs, hb]
        refine ⟨u3, htot, hu3_pc, ?_, hu3_x9, hu3_x11, hu3_x12, hu3_x13,
          rp_sub (rp_trans huw_rps hu3_rp) (by decide)⟩
        exact ⟨he3.1, ⟨fun i ha hi ho => (he3.2.slot i ha hi ho).trans (by simp [RankBoot.read, MachineState.getWord32, huw_mem]),
          fun q hq => (he3.2.mem q hq).trans (huw_mem q)⟩⟩
    obtain ⟨u3, hsu3, hu3_pc, he3, hu3_x9, hu3_x11, hu3_x12, hu3_x13, hu3_rp⟩:=hbody
    have hc1N:=inner_sub hc 75 2 (by decide)
    let p4:=vD1Next.res.pc.eval u3 + ((pc + W (4 * 75)) - 0x1000#64)
    let w4:=vD1Next.res.st.toState u3 p4
    have hw4:Steps im u3 2 2 w4:=symRun_reloc vD1Next rfl hc1N u3 hu3_pc trivial
    have hw4_mem : ∀ q, w4.getMem q = u3.getMem q:=mem_toState_nil rfl u3 p4
    have hw4_rp:RegsPreserved [.x24] u3 w4:=SymState.regsPreserved rfl u3 _
    have hw4_rps:RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x24, .x25, .x29, .x30] s w4 :=
      rp_sub (rp_trans hu3_rp hw4_rp) (by decide)
    have hu3_x24:u3.getReg .x24 = W d1:=(hu3_rp .x24 (by decide)).trans hx24
    have hw4_x24:w4.getReg .x24 = W (d1 + 1):=by
      simp only [w4, SymState.toState_getReg, RegFile.get, BinOp.eval, vD1Next.res, E.eval, hu3_x24]
      exact add_small d1 1
    have ha:u3.getReg .x15 = W td.c1:=(hu3_rp .x15 (by decide)).trans hx15
    have hb:u3.getReg .x28 = W rem1:=(hu3_rp .x28 (by decide)).trans hx28
    have test:(u3.getReg .x15).slt (u3.getReg .x24 + 1#64) = decide (td.c1 < d1 + 1):=by
      rw [ha, hu3_x24, add_small d1 1, slt_ofNat (by omega) (by omega)]
    have dual : ∃ u, Steps im u3 (2 + (if td.c1 < d1 + 1 then 0 else 1)) (2 + (if td.c1 < d1 + 1 then 0 else 1)) u ∧
        u.pc = (if n = 0 then pc + W (4 * 78) else pc + W (4 * 46)) ∧
        (∀ q, u.getMem q = w4.getMem q) ∧ (∀ r, u.getReg r = w4.getReg r):=by
      by_cases h:td.c1 < d1 + 1
      · rw [if_pos h, if_pos (show n = 0 by omega)]
        refine ⟨w4, hw4, ?_, fun _ => rfl, fun _ => rfl⟩
        simp only [w4,p4,SymState.toState_pc,CmpOp.eval,BinOp.eval,vD1Next.res,E.eval,test,decide_eq_true h,↓reduceIte]
        exact rel_pc pc 75 3
      · rw [if_neg h]
        have hp:w4.pc = pc + W (4 * 77):=by
          simp only [w4,p4,SymState.toState_pc,CmpOp.eval,BinOp.eval,vD1Next.res,E.eval,test,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
          exact rel_pc pc 75 2
        let pp:=vD1Ret.res.pc.eval w4 + ((pc + W (4 * 77)) - 0x1000#64)
        let z:=vD1Ret.res.st.toState w4 pp
        have hz:Steps im w4 1 1 z:=symRun_reloc vD1Ret rfl (inner_sub hc 77 1 (by decide)) w4 hp trivial
        have hreg:RegsPreserved [] w4 z:=SymState.regsPreserved rfl w4 _
        refine ⟨z, hw4.trans hz, ?_, mem_toState_nil rfl w4 pp, fun r => hreg r (by simp)⟩
        have ht:(w4.getReg .x28).slt (w4.getReg .x24) = decide (n = 0):=by
          rw [(hw4_rp .x28 (by decide)).trans hb, hw4_x24, slt_ofNat (by omega) (by omega)]
          exact decide_eq_decide.mpr (by omega)
        simp only [z,pp,SymState.toState_pc,CmpOp.eval,BinOp.eval,vD1Ret.res,E.eval,ht]
        by_cases hn:n = 0
        · simp only [if_pos hn,decide_eq_true hn,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          exact rel_pc pc 77 1
        · simp only [if_neg hn,decide_eq_false hn,Bool.not_false,↓reduceIte]
          have e:=rel_pc_sub pc 77 0 31 (by decide)
          simpa [W] using e
    obtain ⟨u4, hs4, hnext, hm', hr'⟩:=dual
    have hu4_mem : ∀ q, u4.getMem q = u3.getMem q:=fun q => (hm' q).trans (hw4_mem q)
    have hu4_rp:RegsPreserved [.x24] u3 u4:=fun r h => (hr' r).trans (hw4_rp r h)
    have hu4_x24:=(hr' .x24).trans hw4_x24
    have hu4_rps:RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x24, .x25, .x29, .x30] s u4 :=
      rp_sub (rp_trans hu3_rp hu4_rp) (by decide)
    have hu4_x9:u4.getReg .x9 = W (dst + 4 * d2Out.length):=(hu4_rp .x9 (by decide)).trans hu3_x9
    have hu4_x11:u4.getReg .x11 = W (src + off + 8 * bs1.idx):=(hu4_rp .x11 (by decide)).trans hu3_x11
    have hu4_x12:bs1.avail ≠ 0 → u4.getReg .x12 = bs1.buf:=fun h => (hu4_rp .x12 (by decide)).trans (hu3_x12 h)
    have hu4_x13:u4.getReg .x13 = W bs1.avail:=(hu4_rp .x13 (by decide)).trans hu3_x13
    cases n with
    | zero =>
      have hu4_pc:u4.pc = pc + W (4 * 78):=by simpa using hnext
      refine ⟨u4, by simpa [vfRunD1W, d2Out, d2Steps, bs1, d2Res, loCost, hiCost] using hsu3.trans hs4,
        hu4_pc, by simpa [vfRunD1W, d2Out, d2Res] using he3.congr hu4_mem,
        by simpa [vfRunD1W, d2Out, d2Res] using hu4_x9,
        hu4_x11, hu4_x12, hu4_x13, hu4_rps⟩
    | succ n' =>
      have hu4_pc:u4.pc = pc + W (4 * 46):=by simpa using hnext
      have hbs1av:bs1.avail ≤ 64:=by
        simp only [bs1, d2Res]; split
        · exact hav
        · exact vfRunD2_avail_leW wt td d0 d1 rem2 _ _ bs hav
      have hdst1:dst + 4 * d2Out.length + 4 * (vfRunD1W wt td d0 rem1 (d1 + 1) (n' + 1) bs1).1.length ≤ 0xfff7b0:=by
        have h:=hdst; simp only [List.length_append] at h; omega
      have hwt4:DataAt (wordsLE wt) (src + off) u4 :=
        (he3.congr hu4_mem).keep_data hwt (by omega) (by rw [wordsLE_length]; omega)
      obtain ⟨t, ht, htp, hte, htx9, htx11, htx12, htx13, htrp⟩ :=
        ih d0 rem1 (d1 + 1) (dst + 4 * d2Out.length) bs1 u4 (by omega) hd0 hrem (by omega) hbs1av
          (by omega) hidx hdst1 hwt4 hu4_pc hu4_x9 hu4_x11 hu4_x12 hu4_x13
          ((hu4_rps .x16 (by decide)).trans hx16)
          ((hu4_rps .x17 (by decide)).trans hx17)
          ((hu4_rps .x19 (by decide)).trans hx19)
          ((hu4_rps .x20 (by decide)).trans hx20)
          ((hu4_rps .x21 (by decide)).trans hx21)
          ((hu4_rps .x23 (by decide)).trans hx23)
          hu4_x24
          (by omega) ((hu4_rps .x15 (by decide)).trans hx15)
          ((hu4_rps .x28 (by decide)).trans hx28)
          ((hu4_rps .x31 (by decide)).trans hx31)
      have he_all:Emitted s t dst (d2Out ++ (vfRunD1W wt td d0 rem1 (d1 + 1) (n' + 1) bs1).1) :=
        (he3.congr hu4_mem).append hte hd (by omega)
      refine ⟨t, by simpa [Nat.add_assoc] using (hsu3.trans hs4).trans ht, htp, he_all, ?_,
        htx11, htx12, htx13,
        rp_sub (rp_trans hu4_rps htrp) (by decide)⟩
      · rw [htx9, List.length_append]; exact W_congr (by omega)
private theorem d0_run (wt:List Nat) (off:Nat) (hw:wt.length ≤ 38) (ho:off ≤ 48) (oa:off % 8 = 0) {im:Image} {pc:Word} (hc:CodeAt im (pc + W (4 * 44)) (vs 44 36))
    {src:Nat} (hsrc_al:src % 8 = 0) (hsrc_lo:0xfff7b0 ≤ src) (hsrc_hi:src + 352 ≤ MEMORY_BYTES)
    {td:TabDesc} (hvd:ValidDesc td) :
    ∀ (n d0 dst:Nat) (bs:BitSt) (s:MachineState),
      1 ≤ n → d0 + n - 1 ≤ td.E →
      bs.avail ≤ 64 → dst % 4 = 0 →
      (vfRunD0W wt td d0 n bs).2.2.idx ≤ wt.length →
      dst + 4 * (vfRunD0W wt td d0 n bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE wt) (src + off) s →
      s.pc = pc + W (4 * 44) →
      s.getReg .x9 = W dst →
      s.getReg .x11 = W (src + off + 8 * bs.idx) →
      (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) →
      s.getReg .x13 = W bs.avail →
      s.getReg .x15 = W td.c1 →
      s.getReg .x16 = W td.c2 →
      s.getReg .x17 = W td.c3 →
      s.getReg .x18 = W td.E →
      s.getReg .x19 = W td.bw →
      s.getReg .x20 = W td.bits →
      s.getReg .x21 = W (2 ^ td.bits - 1) →
      s.getReg .x23 = W d0 →
      s.getReg .x26 = W (d0 + n - 1) →
      s.getReg .x31 = 0xffffffffff010000#64 →
      let res:=vfRunD0W wt td d0 n bs
      ∃ t, Steps im s res.2.1 res.2.1 t ∧ t.pc = pc + W (4 * 80) ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + off + 8 * res.2.2.idx) ∧
        (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
        t.getReg .x13 = W res.2.2.avail ∧
        RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x23, .x24, .x25, .x27, .x28, .x29, .x30] s t:=by
  have hm:MEMORY_BYTES = 2 ^ 24:=rfl
  have hvd':=hvd
  obtain ⟨_, hc1, _, _, hE, _, _, _, _⟩:=hvd
  intro n
  induction n with
  | zero => intro _ _ _ _ hn; omega
  | succ n ih =>
    intro d0 dst bs s _ hd0le hav hd hidx hdst hwt
      hpc hx9 hx11 hx12 hx13 hx15 hx16 hx17 hx18 hx19 hx20 hx21 hx23 hx26 hx31
    dsimp only [vfRunD0W] at hidx hdst ⊢
    set rem1:=td.E - d0
    set d1max:=min td.c1 rem1
    set initCost:=(2:Nat)
    have hpre :
        ∃ u1, Steps im s initCost initCost u1 ∧ u1.pc = pc + W (4 * 46) ∧
          (∀ q, u1.getMem q = s.getMem q) ∧
          u1.getReg .x28 = W rem1 ∧ u1.getReg .x24 = W 0 ∧
          RegsPreserved [.x24, .x27, .x28] s u1:=by
      have hc1A:=inner_sub hc 44 2 (by decide)
      let pa:=vD1A.res.pc.eval s + ((pc + W (4 * 44)) - 0x1000#64)
      let ua:=vD1A.res.st.toState s pa
      have hsa:Steps im s 2 2 ua:=symRun_reloc vD1A rfl hc1A s hpc trivial
      have hua_x28:ua.getReg .x28 = W rem1:=by
        simp only [ua, SymState.toState_getReg, RegFile.get, BinOp.eval, vD1A.res, E.eval, hx18, hx23]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega)]
        have:2 ^ 64 - d0 + td.E = (td.E - d0) + 2 ^ 64:=by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨ua, hsa, ?_, mem_toState_nil rfl s pa, hua_x28, rfl, SymState.regsPreserved rfl s _⟩
      simp only [ua,pa,SymState.toState_pc,vD1A.res,E.eval]
      exact rel_pc pc 44 2
    obtain ⟨u1, hsu1, hu1_pc, hu1_mem, hu1_x28, hu1_x24, hu1_rp⟩:=hpre
    set r1:=vfRunD1W wt td d0 rem1 0 (d1max + 1) bs
    have hidx1:r1.2.2.idx ≤ wt.length:=le_trans (vfRunD0_idx_leW wt td n (d0 + 1) r1.2.2) hidx
    have hdst1:dst + 4 * r1.1.length ≤ 0xfff7b0:=by simp only [List.length_append] at hdst; omega
    have hwt1:DataAt (wordsLE wt) (src + off) u1 :=
      DpBoot.keep_data hwt (fun q _ _ => hu1_mem q) (by rw [wordsLE_length]; omega)
    obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x11, hu2_x12, hu2_x13, hu2_rp⟩ :=
      d1_run wt off hw ho oa hc hsrc_al hsrc_lo hsrc_hi hvd' (d1max + 1) d0 rem1 0 dst bs u1
        (by omega) (by omega) (by omega) (by omega) hav hd hidx1 hdst1 hwt1 hu1_pc
        ((hu1_rp .x9 (by decide)).trans hx9)
        ((hu1_rp .x11 (by decide)).trans hx11)
        (fun h => (hu1_rp .x12 (by decide)).trans (hx12 h))
        ((hu1_rp .x13 (by decide)).trans hx13)
        ((hu1_rp .x16 (by decide)).trans hx16)
        ((hu1_rp .x17 (by decide)).trans hx17)
        ((hu1_rp .x19 (by decide)).trans hx19)
        ((hu1_rp .x20 (by decide)).trans hx20)
        ((hu1_rp .x21 (by decide)).trans hx21)
        ((hu1_rp .x23 (by decide)).trans hx23)
        hu1_x24 (by omega) ((hu1_rp .x15 (by decide)).trans hx15) hu1_x28
        ((hu1_rp .x31 (by decide)).trans hx31)
    have hu2_rps:RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x24, .x25, .x27, .x28, .x29, .x30] s u2 :=
      rp_sub (rp_trans hu1_rp hu2_rp) (by decide)
    have he2s:Emitted s u2 dst r1.1 :=
      ⟨he2.1, ⟨fun i ha hi ho => (he2.2.slot i ha hi ho).trans (by simp [RankBoot.read, MachineState.getWord32, hu1_mem]),
        fun q hq => (he2.2.mem q hq).trans (hu1_mem q)⟩⟩
    have hc0N:=inner_sub hc 78 2 (by decide)
    let p3:=vD0Next.res.pc.eval u2 + ((pc + W (4 * 78)) - 0x1000#64)
    let u3:=vD0Next.res.st.toState u2 p3
    have hs3:Steps im u2 2 2 u3:=symRun_reloc vD0Next rfl hc0N u2 hu2_pc trivial
    have hu3_mem : ∀ q, u3.getMem q = u2.getMem q:=mem_toState_nil rfl u2 p3
    have hu3_rp:RegsPreserved [.x23] u2 u3:=SymState.regsPreserved rfl u2 _
    have hu3_rps:RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x23, .x24, .x25, .x27, .x28, .x29, .x30] s u3 :=
      rp_sub (rp_trans hu2_rps hu3_rp) (by decide)
    have hu2_x23:u2.getReg .x23 = W d0:=(hu2_rps .x23 (by decide)).trans hx23
    have hu2_x26:u2.getReg .x26 = W (d0 + (n + 1) - 1):=(hu2_rps .x26 (by decide)).trans hx26
    have hu3_x23:u3.getReg .x23 = W (d0 + 1):=by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, vD0Next.res, E.eval, hu2_x23]
      exact add_small d0 1
    have hslt_d0:(u2.getReg .x26).slt (u2.getReg .x23 + 1#64) = decide (n = 0):=by
      have h:u2.getReg .x23 + 1#64 = W (d0 + 1):=by
        simpa [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, vD0Next.res, E.eval] using hu3_x23
      rw [hu2_x26, h, slt_ofNat (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    have hu3_x9:u3.getReg .x9 = W (dst + 4 * r1.1.length):=(hu3_rp .x9 (by decide)).trans hu2_x9
    have hu3_x11:u3.getReg .x11 = W (src + off + 8 * r1.2.2.idx):=(hu3_rp .x11 (by decide)).trans hu2_x11
    have hu3_x12:r1.2.2.avail ≠ 0 → u3.getReg .x12 = r1.2.2.buf:=fun h => (hu3_rp .x12 (by decide)).trans (hu2_x12 h)
    have hu3_x13:u3.getReg .x13 = W r1.2.2.avail:=(hu3_rp .x13 (by decide)).trans hu2_x13
    cases n with
    | zero =>
      have hu3_pc:u3.pc = pc + W (4 * 80):=by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, vD0Next.res, E.eval, hslt_d0, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 78 2
      refine ⟨u3, by simpa [vfRunD0W, r1, initCost] using (hsu1.trans hsu2).trans hs3, hu3_pc,
        by simpa [vfRunD0W, r1] using he2s.congr hu3_mem,
        by simpa [vfRunD0W, r1] using hu3_x9, hu3_x11, hu3_x12, hu3_x13, hu3_rps⟩
    | succ n' =>
      have hu3_pc:u3.pc = pc + W (4 * 44):=by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, vD0Next.res, E.eval, hslt_d0,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        have h:=rel_pc_sub pc 78 1 35 (by decide)
        simpa [W] using h
      have hdst2:dst + 4 * r1.1.length + 4 * (vfRunD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length ≤ 0xfff7b0:=by
        change dst + 4 * (r1.1 ++ (vfRunD0W wt td (d0 + 1) (n' + 1) r1.2.2).1).length ≤ 0xfff7b0 at hdst
        rw [List.length_append] at hdst; omega
      have hwt3:DataAt (wordsLE wt) (src + off) u3 :=
        (he2s.congr hu3_mem).keep_data hwt (by omega) (by rw [wordsLE_length]; omega)
      have hbs1av:r1.2.2.avail ≤ 64:=vfRunD1_avail_leW wt td d0 rem1 _ 0 bs hav
      obtain ⟨t, ht, htp, hte, htx9, htx11, htx12, htx13, htrp⟩ :=
        ih (d0 + 1) (dst + 4 * r1.1.length) r1.2.2 u3 (by omega) (by omega) hbs1av
          (by omega) hidx hdst2 hwt3 hu3_pc hu3_x9 hu3_x11 hu3_x12 hu3_x13
          ((hu3_rps .x15 (by decide)).trans hx15)
          ((hu3_rps .x16 (by decide)).trans hx16)
          ((hu3_rps .x17 (by decide)).trans hx17)
          ((hu3_rps .x18 (by decide)).trans hx18)
          ((hu3_rps .x19 (by decide)).trans hx19)
          ((hu3_rps .x20 (by decide)).trans hx20)
          ((hu3_rps .x21 (by decide)).trans hx21)
          hu3_x23
          (by rw [(hu3_rps .x26 (by decide)).trans hx26]; exact W_congr (by omega))
          ((hu3_rps .x31 (by decide)).trans hx31)
      have he_all:Emitted s t dst (r1.1 ++ (vfRunD0W wt td (d0 + 1) (n' + 1) r1.2.2).1) :=
        (he2s.congr hu3_mem).append hte hd (by omega)
      change t.getReg .x9 = W (dst + 4 * r1.1.length + 4 * (vfRunD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length) at htx9
      refine ⟨t, by simpa [Nat.add_assoc] using ((hsu1.trans hsu2).trans hs3).trans ht, htp, he_all, ?_,
        htx11, htx12, htx13,
        rp_sub (rp_trans hu3_rps htrp) (by decide)⟩
      · rw [htx9, List.length_append]
        change W (dst + 4 * r1.1.length + 4 * (vfRunD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length) =
               W (dst + 4 * (r1.1.length + (vfRunD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length))
        exact W_congr (by omega)
private theorem vloop56_fetch {im:Image} {pcL:Word} (hc:CodeAt im pcL vloop56)
    {s:MachineState} (i:Nat) (hi:i < 31) (hpc:s.pc = (pcL - W (4 * 13)) + W (4 * i))
    (hlo:14 ≤ i:=by decide) (hn:i ≠ 25:=by decide) :
    fetch im s = decodeInstruction (code[i]'(by rw [code_len]; omega)):=by
  have e : ∀ j < 31, 14 ≤ j → j ≠ 25 → vloop56[j - 13]? = code[j]? := by decide +kernel
  have look:=(e i hi hlo hn).trans (List.getElem?_eq_getElem (by rw [code_len]; omega))
  apply CodeAt.fetch_at hc (i - 13) _ look s
  rw [hpc]
  have h1:(pcL - W (4 * 13)) + W (4 * i) = pcL + BitVec.ofNat 64 (4 * (i - 13)):=by
    simp only [W]; bv_omega
  exact h1
theorem vprefix56W (ds:List Nat) (wt:List Nat) (off:Nat) (hw:wt.length ≤ 38) (ho:off ≤ 48) (oa:off % 8 = 0)
    (hdlen:ds.length ≤ 6)
    (vd : ∀ j < ds.length, ValidDesc (decodeDesc (ds.getD j 0)))
    (ord : ∀ j < ds.length, (decodeDesc (ds.getD j 0)).c0 ≤ (decodeDesc (ds.getD j 0)).E)
    {im:Image} {pcL:Word} (hc:CodeAt im pcL vloop56)
    {src:Nat} (hsrc_al:src % 8 = 0) (hsrc_lo:0xfff7b0 ≤ src) (hsrc_hi:src + 352 ≤ MEMORY_BYTES)
    {ti dst:Nat} {bs:BitSt} {s:MachineState}
    (hti:ti < ds.length) (hav:bs.avail ≤ 64) (hd:dst % 4 = 0)
    (hidx:(vfRunTabW wt (ds.getD ti 0) bs).2.2.idx ≤ wt.length)
    (hdst:dst + 4 * (vfRunTabW wt (ds.getD ti 0) bs).1.length ≤ 0xfff7b0)
    (hdesc:DataAt (wordsLE ds) src s)
    (hwt:DataAt (wordsLE wt) (src + off) s)
    (blank:(decodeDesc (ds.getD ti 0)).flags % 2 = 1 → Clean s dst) (hpc:s.pc = pcL)
    (hx8:s.getReg .x8 = W (src + 8 * ti))
    (hx9:s.getReg .x9 = W dst)
    (hx10:s.getReg .x10 = W (src + off))
    (hx11:s.getReg .x11 = W (src + off + 8 * bs.idx))
    (hx12:bs.avail ≠ 0 → s.getReg .x12 = bs.buf)
    (hx13:s.getReg .x13 = W bs.avail)
    (hx31:s.getReg .x31 = 0xffffffffff010000#64) :
    let w:=ds.getD ti 0
    let td:=decodeDesc w
    let capOut:=if td.flags % 2 = 1 then capCells td else []
    let capCost:=if td.flags % 2 = 1 then 19 else 13
    let d0max:=min td.c0 td.E
    let r0:=vfRunD0W wt td 0 (d0max + 1) bs
    let cost:=capCost + 1 + r0.2.1
    ∃ u, Steps im s cost cost u ∧ u.pc = pcL + 224#64 ∧
      Emitted s u dst (capOut ++ r0.1) ∧
      u.getReg .x9 = W (dst + 4 * capOut.length + 4 * r0.1.length) ∧
      u.getReg .x11 = W (src + off + 8 * r0.2.2.idx) ∧
      (r0.2.2.avail ≠ 0 → u.getReg .x12 = r0.2.2.buf) ∧
      u.getReg .x13 = W r0.2.2.avail ∧
      u.getReg .x8 = W (src + 8 * ti) ∧
      u.getReg .x10 = W (src + off) ∧
      u.getReg .x31 = 0xffffffffff010000#64 ∧
      u.getReg .x22 = W td.flags ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x17 = W td.c3:=by
  let pc:=pcL - W (4 * 13)
  have hpcL:pc + W (4 * 13) = pcL:=by simp only [pc, W]; bv_omega
  have hpc':s.pc = pc + W (4 * 13):=hpc.trans hpcL.symm
  have hm:MEMORY_BYTES = 2 ^ 24:=rfl
  set w:=ds.getD ti 0
  set td:=decodeDesc w
  have hvd:ValidDesc td:=vd ti hti
  have hvd':=hvd
  obtain ⟨hc0, hc1, hc2, hc3, hE, hbw, hbits1, hbits8, hfl⟩:=hvd
  have h8lbu :
      ∃ u1, Steps im s 8 8 u1 ∧ u1.pc = pc + W (4 * 21) ∧
        (∀ q, u1.getMem q = s.getMem q) ∧
        u1.getReg .x26 = W td.c0 ∧ u1.getReg .x15 = W td.c1 ∧
        u1.getReg .x16 = W td.c2 ∧ u1.getReg .x17 = W td.c3 ∧
        u1.getReg .x18 = W td.E ∧ u1.getReg .x19 = W td.bw ∧
        u1.getReg .x20 = W td.bits ∧ u1.getReg .x22 = W td.flags ∧
        RegsPreserved [.x26, .x15, .x16, .x17, .x18, .x19, .x20, .x22] s u1:=by
    have hb:=fun j (hj:j < 8) =>
      dataAt_byte hdesc hsrc_al (i:=ti) (j:=j) hti hj (by omega)
    have hf0:fetch im s = some (.base (.LBU .x26 .x8 0#12)):=by
      rw [CodeAt.fetch_at hc 0 0x00044d03#32 rfl s (by rw [hpc]; simp)]; rfl
    have ha0:s.getReg .x8 + signExtend12 0#12 = W (src + 8 * ti + 0):=by
      rw [hx8]; simp [signExtend12, W]
    have hs0_st:=step_lbu hf0 ha0 (by omega)
    set st1:=(s.setReg .x26 ((s.getByte (W (src + 8 * ti + 0))).zeroExtend 64)).setPC (s.pc + 4)
    have s0_pc:st1.pc = pc + W (4 * 14):=by simp only [st1, MachineState.setPC, hpc', W]; bv_omega
    have s0_m : ∀ q, st1.getMem q = s.getMem q:=fun _ => rfl
    have s0_r26:st1.getReg .x26 = W ((w / 2 ^ (8 * 0)) % 256):=by
      rw [getReg_setPC_setReg_eq s .x26 _ _ (by decide)]; exact hb 0 (by decide)
    have s0_ne : ∀ r, r ≠ .x26 → st1.getReg r = s.getReg r:=fun r hne =>
      MachineState.getReg_setReg_ne s .x26 r _ hne.symm
    have hstep (k:Nat) (rd:Reg) (off:BitVec 12) (j:Nat) (st:MachineState)
        (hrd:rd ≠ .x0) (hk:k < 21) (hlo:14 ≤ k)
        (hdec:decodeInstruction (code[k]'(by rw [code_len]; exact Nat.lt_trans hk (by decide:21 < 85))) = some (.base (.LBU rd .x8 off)))
        (hj:j < 8) (hoff:signExtend12 off = W j)
        (hstp:st.pc = pc + W (4 * k)) (hst8:st.getReg .x8 = W (src + 8 * ti))
        (hstm : ∀ q, st.getMem q = s.getMem q) :
        let st':=(st.setReg rd ((st.getByte (W (src + 8 * ti + j))).zeroExtend 64)).setPC (st.pc + 4)
        Steps im st 1 1 st' ∧ st'.pc = pc + W (4 * (k + 1)) ∧
          (∀ q, st'.getMem q = s.getMem q) ∧
          st'.getReg rd = W ((w / 2 ^ (8 * j)) % 256) ∧
          (∀ r, r ≠ rd → st'.getReg r = st.getReg r):=by
      have hf:fetch im st = some (.base (.LBU rd .x8 off)):=by
        rw [vloop56_fetch hc k (by omega) hstp hlo (by omega), hdec]
      have haddr:st.getReg .x8 + signExtend12 off = W (src + 8 * ti + j):=by
        rw [hst8, hoff]; simp only [W, ← BitVec.ofNat_add]
      have h1:=step_lbu hf haddr (by omega)
      refine ⟨h1, ?_, fun q => by simpa [MachineState.setPC, MachineState.setReg, MachineState.getMem] using hstm q, ?_, ?_⟩
      · simp only [MachineState.setPC, hstp, W]; bv_omega
      · rw [getReg_setPC_setReg_eq st rd _ _ hrd,
          show st.getByte (W (src + 8 * ti + j)) = s.getByte (W (src + 8 * ti + j)) by
            simp [MachineState.getByte, hstm]]
        exact hb j hj
      · intro r hne; change (st.setReg rd _).getReg r = st.getReg r
        exact MachineState.getReg_setReg_ne st rd r _ hne.symm
    have s1:=hstep 14 .x15 1#12 1 st1 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s0_pc (by rw [s0_ne _ (by decide)]; exact hx8) s0_m
    set st2:=_
    have s2:=hstep 15 .x16 2#12 2 st2 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s1.2.1 (by rw [s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s1.2.2.1
    set st3:=_
    have s3:=hstep 16 .x17 3#12 3 st3 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s2.2.1 (by rw [s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s2.2.2.1
    set st4:=_
    have s4:=hstep 17 .x18 4#12 4 st4 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s3.2.1 (by rw [s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s3.2.2.1
    set st5:=_
    have s5:=hstep 18 .x19 5#12 5 st5 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s4.2.1 (by rw [s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s4.2.2.1
    set st6:=_
    have s6:=hstep 19 .x20 6#12 6 st6 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s5.2.1 (by rw [s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s5.2.2.1
    set st7:=_
    have s7:=hstep 20 .x22 7#12 7 st7 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s6.2.1 (by rw [s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s6.2.2.1
    set st8:=_
    refine ⟨st8, ((((((hs0_st.trans s1.1).trans s2.1).trans s3.1).trans s4.1).trans s5.1).trans s6.1).trans s7.1,
      s7.2.1, s7.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_r26]; simp [td, decodeDesc]
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.1]; rfl
    · exact s7.2.2.2.1
    · intro r hr
      have hn:r ≠ .x26 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x22:=by simp at hr; exact hr
      rw [s7.2.2.2.2 r hn.2.2.2.2.2.2.2, s6.2.2.2.2 r hn.2.2.2.2.2.2.1, s5.2.2.2.2 r hn.2.2.2.2.2.1,
          s4.2.2.2.2 r hn.2.2.2.2.1, s3.2.2.2.2 r hn.2.2.2.1, s2.2.2.2.2 r hn.2.2.1,
          s1.2.2.2.2 r hn.2.1, s0_ne r hn.1]
  obtain ⟨u1, hsu1, hu1_pc, hu1_mem, hu1_26, hu1_15, hu1_16, hu1_17, hu1_18, hu1_19, hu1_20, hu1_22, hu1_rp⟩:=h8lbu
  set capOut:=if td.flags % 2 = 1 then capCells td else []
  set capCost:=if td.flags % 2 = 1 then 19 else 13
  have hcap :
      ∃ u2, Steps im s capCost capCost u2 ∧ u2.pc = pc + W (4 * 32) ∧
        Emitted s u2 dst capOut ∧
        u2.getReg .x9 = W (dst + 4 * capOut.length) ∧
        u2.getReg .x21 = W (2 ^ td.bits - 1) ∧
        RegsPreserved [.x5, .x9, .x21] u1 u2:=by
    have hcM:CodeAt im (pc + W (4 * 21)) ((vloop56.drop 8).take 5):=by
      have h:=CodeAt.sub hc 8 5 (by decide)
      rwa [show pcL + BitVec.ofNat 64 (4 * 8) = pc + W (4 * 21) by simp only [pc, W]; bv_omega] at h
    let pm:=bVM56.res.pc.eval u1 + ((pc + W (4 * 21)) - 0x1000#64)
    let um:=bVM56.res.st.toState u1 pm
    have hsm:Steps im u1 5 5 um:=symRun_reloc bVM56 rfl hcM u1 hu1_pc trivial
    have hum_mem : ∀ q, um.getMem q = s.getMem q:=fun q => (mem_toState_nil rfl u1 pm q).trans (hu1_mem q)
    have hum_x21:um.getReg .x21 = W (2 ^ td.bits - 1):=by
      simp only [um, SymState.toState_getReg, RegFile.get, BinOp.eval, bVM56.res, E.eval, hu1_20]
      exact bv_sll_one_sub td.bits hbits1 hbits8
    have hum_rp:RegsPreserved [.x5, .x21] u1 um:=SymState.regsPreserved rfl u1 _
    have hand1:(u1.getReg .x22 &&& 1#64 == 0#64) = decide (td.flags % 2 = 0):=by
      rw [hu1_22, show (1#64:Word) = W (2 ^ 1 - 1) from rfl, bv_and_mask _ 1 (by decide),
          bv_ofNat_toNat_of_lt (by omega)]
      rw [show (2:Nat) ^ 1 = 2 from rfl]; rcases (by omega:td.flags % 2 = 0 ∨ td.flags % 2 = 1) with h | h <;> rw [h] <;> decide
    by_cases hfl1:td.flags % 2 = 1
    · have hco:capOut = capCells td:=if_pos hfl1
      have hcc:capCost = 19:=if_pos hfl1
      have hum_pc:um.pc = pc + W (4 * 26):=by
        simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVM56.res, E.eval, hand1,
          decide_eq_false (by omega : ¬(td.flags % 2 = 0)), Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 21 5
      have hum_x8:um.getReg .x8 = W (src + 8 * ti) :=
        (hum_rp .x8 (by decide)).trans ((hu1_rp .x8 (by decide)).trans hx8)
      have hum_x9:um.getReg .x9 = W dst :=
        (hum_rp .x9 (by decide)).trans ((hu1_rp .x9 (by decide)).trans hx9)
      have hdstc:dst + 16 ≤ MEMORY_BYTES:=by
        simp only [vfRunTabW, if_pos hfl1, List.length_append, capCells] at hdst; omega
      have hf26:fetch im um = some (.base (.LWU .x5 .x8 0#12)):=(vloop56_fetch hc 26 (by decide) hum_pc).trans rfl
      have hs26:=step_lwu hf26 (a:=src + 8 * ti) (by rw [hum_x8]; simp [signExtend12, W]) (by omega) (by omega)
      set c1:=(um.setReg .x5 ((RankBoot.read um (src + 8 * ti)).zeroExtend 64)).setPC (um.pc + 4)
      have hc1_x5:c1.getReg .x5 = (packWord td.c0 td.c1 td.c2 td.c3).zeroExtend 64:=by
        rw [getReg_setPC_setReg_eq um .x5 _ _ (by decide)]
        have hr:RankBoot.read um (src + 8 * ti) = RankBoot.read s (src + 8 * ti):=by
          simp [RankBoot.read, MachineState.getWord32, hum_mem]
        rw [hr, dataAt_low32 hdesc hsrc_al hti (by omega), decodeDesc_packWord w]
      have hc1_pc:c1.pc = pc + W (4 * 27):=by simp only [c1, MachineState.setPC, hum_pc, W]; bv_omega
      have hf27:fetch im c1 = some (.base (.SW .x9 .x5 0#12)):=(vloop56_fetch hc 27 (by decide) hc1_pc).trans rfl
      have hs27:=step_sw hf27 (a:=dst) (by rw [show c1.getReg .x9 = W dst from hum_x9]; simp [signExtend12, W]) hd (by omega)
      set c2:=(c1.setWord32 (W dst) ((c1.getReg .x5).truncate 32)).setPC (c1.pc + 4)
      have hc2_pc:c2.pc = pc + W (4 * 28):=by simp only [c2, MachineState.setPC, hc1_pc, W]; bv_omega
      have he_c2:Emitted s c2 dst [packWord td.c0 td.c1 td.c2 td.c3]:=by
        have ht:(c1.getReg .x5).truncate 32 = packWord td.c0 td.c1 td.c2 td.c3:=by
          rw [hc1_x5]; apply BitVec.eq_of_toNat_eq; simp
        have e:=Emitted.one c1 (dst:=dst) (packWord td.c0 td.c1 td.c2 td.c3) hd (by omega)
        exact e.congr2 (fun q => (hum_mem q).symm)
          (fun q => by simp [c2, MachineState.setPC, MachineState.getMem, ht])
      have hcCM:CodeAt im (pc + W (4 * 28)) (sl 28 2):=by
        have h:=CodeAt.sub hc 15 2 (by decide)
        rw [show (vloop56.drop 15).take 2 = sl 28 2 by decide,
            show pcL + BitVec.ofNat 64 (4 * 15) = pc + W (4 * 28) by simp only [pc, W]; bv_omega] at h
        exact h
      let pc3:=bCapMid.res.pc.eval c2 + ((pc + W (4 * 28)) - 0x1000#64)
      let c3:=bCapMid.res.st.toState c2 pc3
      have hs28:Steps im c2 2 2 c3:=symRun_reloc bCapMid rfl hcCM c2 hc2_pc trivial
      have hc3_pc:c3.pc = pc + W (4 * 30):=by
        simp only [c3, pc3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCapMid.res, E.eval]; exact rel_pc pc 28 2
      have hc3_x5:c3.getReg .x5 = 0x05000904#64:=by
        simp only [c3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCapMid.res, E.eval]
      have hc3_rp:RegsPreserved [.x5] um c3:=by
        have h1:RegsPreserved [.x5] c2 c3:=SymState.regsPreserved rfl c2 _
        intro r hr; have hne:r ≠ .x5:=by simp at hr; exact hr
        exact (h1 r hr).trans (MachineState.getReg_setReg_ne um .x5 r _ hne.symm)
      have hf30:fetch im c3 = some (.base (.SW .x9 .x5 4#12)):=(vloop56_fetch hc 30 (by decide) hc3_pc).trans rfl
      have hs30:=step_sw hf30 (a:=dst + 4) (by
        rw [(hc3_rp .x9 (by decide)).trans hum_x9]; simp [signExtend12, W, ← BitVec.ofNat_add]) (by omega) (by omega)
      set c4:=(c3.setWord32 (W (dst + 4)) ((c3.getReg .x5).truncate 32)).setPC (c3.pc + 4)
      have hc4_pc:c4.pc = pc + W (4 * 31):=by simp only [c4, MachineState.setPC, hc3_pc, W]; bv_omega
      have hcCE:CodeAt im (pc + W (4 * 31)) (sl 33 1):=by
        have h:=CodeAt.sub hc 18 1 (by decide)
        rw [show (vloop56.drop 18).take 1 = sl 33 1 by decide,
            show pcL + BitVec.ofNat 64 (4 * 18) = pc + W (4 * 31) by simp only [pc, W]; bv_omega] at h
        exact h
      let p2:=bCapEnd.res.pc.eval c4 + ((pc + W (4 * 31)) - 0x1000#64)
      let u2:=bCapEnd.res.st.toState c4 p2
      have hs33:Steps im c4 1 1 u2:=symRun_reloc bCapEnd rfl hcCE c4 hc4_pc trivial
      have hu2_pc:u2.pc = pc + W (4 * 32):=by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCapEnd.res, E.eval]; exact rel_pc pc 31 1
      have he_all:Emitted s u2 dst (capCells td):=by
        have e2:Emitted c3 c4 (dst + 4) [0x05000904#32]:=by
          have ht:(c3.getReg .x5).truncate 32 = 0x05000904#32:=by rw [hc3_x5]; rfl
          have e:=Emitted.one c3 (dst:=dst + 4) 0x05000904#32 (by omega) (by omega)
          exact e.congr2 (fun _ => rfl) (fun q => by simp [c4, MachineState.setPC, MachineState.getMem, ht])
        have e12:=(he_c2.congr (mem_toState_nil rfl c2 pc3)).append e2 hd (by simp; omega)
        have pad:Emitted c4 c4 (dst + 8) [0#32, 0#32]:=by
          refine ⟨?_, ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩
          intro i hi
          rw [List.length_cons, List.length_cons, List.length_nil] at hi
          have hbound:dst + 16 ≤ 0xfff7b0:=by
            change dst + 4 * ((capOut ++ _) ++ _).length ≤ 0xfff7b0 at hdst
            rw [hco, List.length_append, List.length_append] at hdst
            simp only [capCells, List.length_cons, List.length_nil] at hdst; omega
          have hh:=e12.2.slot (dst + 8 + 4 * i) (by omega) (by omega) (Or.inr (by simp))
          rw [hh, blank hfl1 _ (by omega) (by omega) (by omega)]
          rcases (by omega:i = 0 ∨ i = 1) with rfl | rfl <;> rfl
        exact (e12.append pad hd (by simp; omega)).congr (mem_toState_nil rfl c4 p2)
      have hu2_rp:RegsPreserved [.x5, .x9, .x21] u1 u2:=by
        have ha:RegsPreserved [.x9] c4 u2:=SymState.regsPreserved rfl c4 _
        intro r hr; have hne:r ≠ .x5 ∧ r ≠ .x9 ∧ r ≠ .x21:=by simp at hr; exact hr
        exact (ha r (by simp [hne.2.1])).trans ((hc3_rp r (by simp [hne.1])).trans (hum_rp r (by simp [hne.1, hne.2.2])))
      have hu2_x9:u2.getReg .x9 = W (dst + 16):=by
        simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bCapEnd.res, E.eval]
        rw [show c4.getReg .x9 = W dst from (hc3_rp .x9 (by decide)).trans hum_x9]
        exact add_small dst 16
      have hu2_x21:u2.getReg .x21 = W (2 ^ td.bits - 1):=by
        have ha:RegsPreserved [.x9] c4 u2:=SymState.regsPreserved rfl c4 _
        exact (ha .x21 (by decide)).trans ((hc3_rp .x21 (by decide)).trans hum_x21)
      rw [hco, hcc]
      refine ⟨u2, (((((hsu1.trans hsm).trans hs26).trans hs27).trans hs28).trans hs30).trans hs33,
        hu2_pc, he_all, by simpa [capCells] using hu2_x9, hu2_x21, hu2_rp⟩
    · have hco:capOut = []:=if_neg hfl1
      have hcc:capCost = 13:=if_neg hfl1
      have hum_pc:um.pc = pc + W (4 * 32):=by
        simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVM56.res, E.eval, hand1,
          decide_eq_true (by omega:td.flags % 2 = 0), ↓reduceIte]
        exact rel_pc pc 21 11
      rw [hco, hcc]
      refine ⟨um, hsu1.trans hsm, hum_pc, (Emitted.nil s dst).congr hum_mem, ?_, hum_x21,
        rp_sub hum_rp (by decide)⟩
      · simpa using (hum_rp .x9 (by decide)).trans ((hu1_rp .x9 (by decide)).trans hx9)
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x21, hu2_rp⟩:=hcap
  set d0max:=min td.c0 td.E
  have hd0i :
      ∃ u3, Steps im u2 1 1 u3 ∧ u3.pc = (pcL - W (4 * 24)) + W (4 * 44) ∧
        (∀ q, u3.getMem q = u2.getMem q) ∧
        u3.getReg .x26 = W d0max ∧ u3.getReg .x23 = W 0 ∧
        RegsPreserved [.x23] u2 u3:=by
    have hc0A:CodeAt im (pc + W (4 * 32)) dInit60:=by
      have h:=CodeAt.sub hc 19 1 (by decide)
      rw [show (vloop56.drop 19).take 1 = dInit60 by decide,
          show pcL + BitVec.ofNat 64 (4 * 19) = pc + W (4 * 32) by simp only [pc, W]; bv_omega] at h
      exact h
    let p3:=bVI60.res.pc.eval u2 + ((pc + W (4 * 32)) - 0x1000#64)
    let u3:=bVI60.res.st.toState u2 p3
    have hs:Steps im u2 1 1 u3:=symRun_reloc bVI60 rfl hc0A u2 hu2_pc trivial
    have hu3_rp:RegsPreserved [.x23] u2 u3:=SymState.regsPreserved rfl u2 _
    have hu2_26:u2.getReg .x26 = W td.c0:=(hu2_rp .x26 (by decide)).trans hu1_26
    have hlt:td.c0 ≤ td.E:=ord ti hti
    refine ⟨u3, hs, ?_, fun q => mem_toState_nil rfl u2 p3 q, ?_, rfl, hu3_rp⟩
    · simp only [u3, p3, SymState.toState_pc, bVI60.res, E.eval, pc, W]; bv_omega
    · rw [hu3_rp .x26 (by decide), show d0max = td.c0 from Nat.min_eq_left hlt]; exact hu2_26
  obtain ⟨u3, hsu3, hu3_pc, hu3_mem, hu3_x26, hu3_x23, hu3_rp⟩:=hd0i
  set r0:=vfRunD0W wt td 0 (d0max + 1) bs
  have hdst0:dst + 4 * capOut.length + 4 * r0.1.length ≤ 0xfff7b0:=by
    change dst + 4 * ((capOut ++ r0.1) ++ (if (td.flags / 2) % 2 = 1 then [0#32] else [])).length ≤ 0xfff7b0 at hdst
    simp only [List.length_append] at hdst; omega
  have hwt3:DataAt (wordsLE wt) (src + off) u3 :=
    (he2.congr hu3_mem).keep_data hwt (by omega) (by rw [wordsLE_length]; omega)
  have hu3_14_22:RegsPreserved [.x5, .x9, .x21, .x23] u1 u3 :=
    rp_sub (rp_trans hu2_rp hu3_rp) (by decide)
  have hu3_s:RegsPreserved [.x5, .x9, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x26] s u3 :=
    rp_sub (rp_trans hu1_rp hu3_14_22) (by decide)
  have hcD0:CodeAt im ((pcL - W (4 * 24)) + W (4 * 44)) (vs 44 36):=by
    have h:=CodeAt.sub hc 20 36 (by decide)
    rw [show (vloop56.drop 20).take 36 = vs 44 36 by decide,
        show pcL + BitVec.ofNat 64 (4 * 20) = (pcL - W (4 * 24)) + W (4 * 44) by simp only [W]; bv_omega] at h
    exact h
  obtain ⟨u4, hsu4, hu4_pc, he4, hu4_x9, hu4_x11, hu4_x12, hu4_x13, hu4_rp⟩ :=
    d0_run wt off hw ho oa (pc:=pcL - W (4 * 24)) hcD0 hsrc_al hsrc_lo hsrc_hi hvd' (d0max + 1) 0 (dst + 4 * capOut.length) bs u3
      (by omega) (by omega) hav (by omega) hidx hdst0 hwt3 hu3_pc
      ((hu3_rp .x9 (by decide)).trans hu2_x9)
      ((hu3_s .x11 (by decide)).trans hx11)
      (fun h => (hu3_s .x12 (by decide)).trans (hx12 h))
      ((hu3_s .x13 (by decide)).trans hx13)
      ((hu3_14_22 .x15 (by decide)).trans hu1_15)
      ((hu3_14_22 .x16 (by decide)).trans hu1_16)
      ((hu3_14_22 .x17 (by decide)).trans hu1_17)
      ((hu3_14_22 .x18 (by decide)).trans hu1_18)
      ((hu3_14_22 .x19 (by decide)).trans hu1_19)
      ((hu3_14_22 .x20 (by decide)).trans hu1_20)
      ((hu3_rp .x21 (by decide)).trans hu2_x21)
      hu3_x23 (by simpa using hu3_x26)
      ((hu3_s .x31 (by decide)).trans hx31)
  have hu4_pc':u4.pc = pcL + 224#64:=by
    rw [hu4_pc]; simp only [W]; bv_omega
  have he24:Emitted s u4 dst (capOut ++ r0.1):=(he2.congr hu3_mem).append he4 hd (by omega)
  have hu4_x22:u4.getReg .x22 = W td.flags :=
    (hu4_rp .x22 (by decide)).trans ((hu3_14_22 .x22 (by decide)).trans hu1_22)
  have hu4_x8:u4.getReg .x8 = W (src + 8 * ti) :=
    (hu4_rp .x8 (by decide)).trans ((hu3_s .x8 (by decide)).trans hx8)
  have hu4_x10:u4.getReg .x10 = W (src + off) :=
    (hu4_rp .x10 (by decide)).trans ((hu3_s .x10 (by decide)).trans hx10)
  have hu4_x31:u4.getReg .x31 = 0xffffffffff010000#64 :=
    (hu4_rp .x31 (by decide)).trans ((hu3_s .x31 (by decide)).trans hx31)
  exact ⟨u4, (hsu2.trans hsu3).trans hsu4, hu4_pc', he24, hu4_x9, hu4_x11, hu4_x12, hu4_x13,
    hu4_x8, hu4_x10, hu4_x31, hu4_x22,
    (hu4_rp .x2 (by decide)).trans (hu3_s .x2 (by decide)),
    (hu4_rp .x17 (by decide)).trans ((hu3_14_22 .x17 (by decide)).trans hu1_17)⟩
private def regV:=vfRunTabsW weightWords descWords ⟨0,0#64,0⟩
private def pairV:=vfRunTabsW pw pd ⟨0,0#64,0⟩
private theorem regStats:regV.1.length = 2572 ∧ regV.2.1 = 23350 ∧ regV.2.2.idx = 38:=by decide +kernel
private theorem pairStats:pairV.1.length = 512 ∧ pairV.2.1 = 4368 ∧ pairV.2.2.idx = 6:=by decide +kernel
private theorem regEq:regV.1 = expectedCells:=by decide +kernel
private theorem pairEq:pairV.1 = pr.1:=by decide +kernel
def ds (p:Bool):=if p then pd else descWords
def wsV (p:Bool):=if p then pw else weightWords
def num (p:Bool):=if p then 2 else 6
def save (p:Bool) (i:Nat):=if p then 1-i else if i < 5 then 2 else 0
def leftCost (p:Bool) (i:Nat):=(if p then 1-i else (5-i)*2)+(num p-i)
theorem dl (p:Bool):(ds p).length = num p:=by cases p <;> decide +kernel
theorem wl (p:Bool):(wsV p).length ≤ 38:=by cases p <;> decide +kernel
def tdV (p:Bool) (i:Nat):=decodeDesc ((ds p).getD i 0)
theorem facts (p:Bool) : ∀ i < num p,
    let d:=tdV p i
    ValidDesc d ∧ d.c0 ≤ d.E ∧ d.flags < 4 ∧
    (d.flags % 2 = 1 → p = false) ∧
    ((d.flags / 2) % 2 = 1 → p = false) ∧
    ((if d.flags % 2 = 1 then 21 else 13) +
      (if d.c0 < d.E then 3 else 4) +
      (if (d.flags / 2) % 2 = 1 then 4 else 2) =
      (if d.flags % 2 = 1 then 19 else 13) + 5 + save p i) ∧
    (i+1 = num p → W d.c3 = if p then 0#64 else 8#64):=by
  cases p <;> decide +kernel
private theorem flags_pad_add (f:Nat) (hf:f < 4) :
    ((W f &&& 2#64) <<< ((1#64:Word).toNat % 64)) = W (if (f / 2) % 2 = 1 then 4 else 0):=by
  rcases (by omega:f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> decide
private theorem clean_after_emitted {s u:MachineState} {dst:Nat} {cs:List Cell}
    (he:Emitted s u dst cs) (hclean:Clean s dst) :
    Clean u (dst + 4 * cs.length) :=
  fun i ha hlo hhi =>
    (he.2.slot i ha (by change i + 4 ≤ 2 ^ 24; omega) (.inr hlo)).trans (hclean i ha (by omega) hhi)
def vend:List (BitVec 32):=[0x00129293#32, 0x005484b3#32, 0x00840413#32, 0xf0a418e3#32, 0xee0880e3#32]
def vcheck:List (BitVec 32):=[0x002b7293#32]
shrincs_block bVCheck:=symRun {} vcheck 0x23d8#64 1
shrincs_block bVPadAdd:=symRun {} (vend.take 2) 0x23dc#64 2
shrincs_block bVNext:=symRun {} ((vend.drop 2).take 2) 0x23e4#64 2
shrincs_block bSel:=symRun {} ((vend.drop 4).take 1) 0x23ec#64 1
private theorem vtab_run (p:Bool) {im:Image} (hc:CodeAt im 0x22f8 vloop56)
    (hchk:CodeAt im 0x23d8 vcheck) (hend:CodeAt im 0x23dc vend)
    {src:Nat} (hsrc_al:src % 8 = 0) (hsrc_lo:0xfff7b0 ≤ src) (hsrc_hi:src + 352 ≤ MEMORY_BYTES)
    {ti dst:Nat} {bs:BitSt} {s:MachineState}
    (hti:ti < num p) (hav:bs.avail ≤ 64) (hd:dst % 4 = 0)
    (hidx:(vfRunTabW (wsV p) ((ds p).getD ti 0) bs).2.2.idx ≤ (wsV p).length)
    (hdst:dst + 4 * (vfRunTabW (wsV p) ((ds p).getD ti 0) bs).1.length ≤ 0xfff7b0)
    (hdesc:DataAt (wordsLE (ds p)) src s)
    (hwt:DataAt (wordsLE (wsV p)) (src + 8 * num p) s)
    (blank:p = false → Clean s dst) (hpc:s.pc = 0x22f8)
    (hx8:s.getReg .x8 = W (src + 8 * ti))
    (hx9:s.getReg .x9 = W dst)
    (hx10:s.getReg .x10 = W (src + 8 * num p))
    (hx11:s.getReg .x11 = W (src + 8 * num p + 8 * bs.idx))
    (hx12:bs.avail ≠ 0 → s.getReg .x12 = bs.buf)
    (hx13:s.getReg .x13 = W bs.avail)
    (hx31:s.getReg .x31 = 0xffffffffff010000#64) :
    let res:=vfRunTabW (wsV p) ((ds p).getD ti 0) bs
    ∃ t, Steps im s (res.2.1 - 3 - save p ti) (res.2.1 - 3 - save p ti) t ∧ t.pc = 0x23e4 ∧
      Emitted s t dst res.1 ∧
      t.getReg .x8 = W (src + 8 * ti) ∧
      t.getReg .x9 = W (dst + 4 * res.1.length) ∧
      t.getReg .x10 = W (src + 8 * num p) ∧
      t.getReg .x11 = W (src + 8 * num p + 8 * res.2.2.idx) ∧
      (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
      t.getReg .x13 = W res.2.2.avail ∧
      t.getReg .x31 = 0xffffffffff010000#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x17 = W (tdV p ti).c3:=by
  have hm:MEMORY_BYTES = 2 ^ 24:=rfl
  have hwV:=wl p
  have hnV:num p ≤ 6:=by cases p <;> decide
  obtain ⟨_, _, hfl, hcap, hpadF, hbill, _⟩:=facts p ti hti
  obtain ⟨u4, hsu4, hu4_pc, he24, hu4_x9, hu4_x11, hu4_x12, hu4_x13, hu4_x8, hu4_x10, hu4_x31, hu4_x22, hu4_x2, hu4_x17⟩ :=
    vprefix56W (ds p) (wsV p) (8 * num p) hwV (by omega) (by omega) (by rw [dl]; omega)
      (fun j hj => (facts p j (by rwa [dl] at hj)).1)
      (fun j hj => (facts p j (by rwa [dl] at hj)).2.1)
      hc hsrc_al hsrc_lo hsrc_hi (ti:=ti) (bs:=bs) (by rw [dl]; exact hti) hav hd hidx hdst
      hdesc hwt (fun h => blank (hcap h)) hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
  set w:=(ds p).getD ti 0
  set td:=decodeDesc w
  set capOut:=if td.flags % 2 = 1 then capCells td else []
  set capCost:=if td.flags % 2 = 1 then 19 else 13
  set d0max:=min td.c0 td.E
  set r0:=vfRunD0W (wsV p) td 0 (d0max + 1) bs
  set padOut:=if (td.flags / 2) % 2 = 1 then [0#32] else []
  have hu4_pc':u4.pc = 0x23d8#64:=hu4_pc
  let u:=bVCheck.res.toState u4
  have hs1:Steps im u4 1 1 u:=symRun_sound bVCheck hchk u4 hu4_pc' trivial
  have ur:RegsPreserved [.x5] u4 u:=SymState.regsPreserved rfl u4 _
  have um : ∀ q, u.getMem q = u4.getMem q:=fun _ => rfl
  have hu_pc:u.pc = 0x23dc#64:=rfl
  have hu_x5:u.getReg .x5 = W td.flags &&& 2#64:=by
    simp only [u, Result.toState_getReg, RegFile.get, BinOp.eval, bVCheck.res, E.eval, hu4_x22]
  have hu_x9:u.getReg .x9 = W (dst + 4 * capOut.length + 4 * r0.1.length) :=
    (ur .x9 (by decide)).trans hu4_x9
  let t:=bVPadAdd.res.toState u
  have hs2:Steps im u 2 2 t:=symRun_sound bVPadAdd (CodeAt.sub hend 0 2 (by decide)) u hu_pc trivial
  have tr:RegsPreserved [.x5, .x9] u t:=SymState.regsPreserved rfl u _
  have tm : ∀ q, t.getMem q = u4.getMem q:=fun q => (show t.getMem q = u.getMem q from rfl).trans (um q)
  have htrp:RegsPreserved [.x5, .x9] u4 t:=ur.trans tr (by decide) (fun _ h => h)
  have ht_x9:t.getReg .x9 = W (dst + 4 * ((capOut ++ r0.1) ++ padOut).length):=by
    simp only [t, Result.toState_getReg, RegFile.get, BinOp.eval, bVPadAdd.res, E.eval, hu_x9, hu_x5]
    change W (dst + 4 * capOut.length + 4 * r0.1.length) + (W td.flags &&& 2#64) <<< ((1#64:Word).toNat % 64) = _
    rw [flags_pad_add td.flags hfl, add_small, List.length_append, List.length_append]
    apply W_congr; simp only [padOut]; split_ifs <;> simp <;> omega
  have he_t:Emitted s t dst ((capOut ++ r0.1) ++ padOut):=by
    by_cases hp1:(td.flags / 2) % 2 = 1
    · have hcl:Clean u4 (dst + 4 * (capOut ++ r0.1).length):=clean_after_emitted he24 (blank (hpadF hp1))
      have hpo:padOut = [0#32]:=if_pos hp1
      have hpad:Emitted u4 u4 (dst + 4 * (capOut ++ r0.1).length) [0#32]:=by
        refine ⟨fun i hi => ?_, ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩
        rw [List.length_singleton] at hi; obtain rfl:i = 0:=by omega
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
        have hlen_c:dst + 4 * (capOut ++ r0.1).length + 4 ≤ 0xfff7b0:=by
          change dst + 4 * ((capOut ++ r0.1) ++ padOut).length ≤ 0xfff7b0 at hdst
          rw [hpo, List.length_append, List.length_singleton] at hdst; omega
        exact hcl _ (by omega) (le_refl _) hlen_c
      have hlen_c:dst + 4 * (capOut ++ r0.1).length + 4 * 1 ≤ MEMORY_BYTES:=by
        change dst + 4 * ((capOut ++ r0.1) ++ padOut).length ≤ 0xfff7b0 at hdst
        rw [hpo, List.length_append, List.length_singleton] at hdst; omega
      rw [hpo]; exact (he24.append hpad hd hlen_c).congr tm
    · have hpo:padOut = []:=if_neg hp1
      rw [hpo, List.append_nil]; exact he24.congr tm
  have hsteps_eq:(capCost + 1 + r0.2.1) + 1 + 2 = (vfRunTabW (wsV p) w bs).2.1 - 3 - save p ti:=by
    change _ = ((if td.flags % 2 = 1 then 21 else 13) + (if td.c0 < td.E then 3 else 4) + r0.2.1 +
        (if (td.flags / 2) % 2 = 1 then 4 else 2) + 2) - 3 - save p ti
    change ((if td.flags % 2 = 1 then 21 else 13) + (if td.c0 < td.E then 3 else 4) +
        (if (td.flags / 2) % 2 = 1 then 4 else 2)) = capCost + 5 + save p ti at hbill
    omega
  refine ⟨t, by rw [← hsteps_eq]; exact (hsu4.trans hs1).trans hs2, rfl, he_t,
    (htrp .x8 (by decide)).trans hu4_x8, ht_x9,
    (htrp .x10 (by decide)).trans hu4_x10,
    (htrp .x11 (by decide)).trans hu4_x11,
    fun h => (htrp .x12 (by decide)).trans (hu4_x12 h),
    (htrp .x13 (by decide)).trans hu4_x13,
    (htrp .x31 (by decide)).trans hu4_x31,
    (htrp .x2 (by decide)).trans hu4_x2,
    (htrp .x17 (by decide)).trans hu4_x17⟩
private theorem vtabs_run (p:Bool) {im:Image} (hc:CodeAt im 0x22f8 vloop56)
    (hchk:CodeAt im 0x23d8 vcheck) (hend:CodeAt im 0x23dc vend)
    {src:Nat} (hsrc_al:src % 8 = 0) (hsrc_lo:0xfff7b0 ≤ src) (hsrc_hi:src + 352 ≤ MEMORY_BYTES) :
    ∀ (k ti dst:Nat) (bs:BitSt) (s:MachineState),
      1 ≤ k → ti + k = num p → bs.avail ≤ 64 → dst % 4 = 0 →
      (vfRunTabsW (wsV p) ((ds p).drop ti) bs).2.2.idx ≤ (wsV p).length →
      dst + 4 * (vfRunTabsW (wsV p) ((ds p).drop ti) bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE (ds p)) src s →
      DataAt (wordsLE (wsV p)) (src + 8 * num p) s →
      (p = false → Clean s dst) → s.pc = 0x22f8 →
      s.getReg .x8 = W (src + 8 * ti) →
      s.getReg .x9 = W dst →
      s.getReg .x10 = W (src + 8 * num p) →
      s.getReg .x11 = W (src + 8 * num p + 8 * bs.idx) →
      (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) →
      s.getReg .x13 = W bs.avail →
      s.getReg .x31 = 0xffffffffff010000#64 →
      let res:=vfRunTabsW (wsV p) ((ds p).drop ti) bs
      ∃ t, Steps im s (res.2.1 - leftCost p ti) (res.2.1 - leftCost p ti) t ∧ t.pc = 0x23ec ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + 8 * num p + 8 * res.2.2.idx) ∧
        t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x17 = (if p then 0#64 else 8#64):=by
  have hm:MEMORY_BYTES = 2 ^ 24:=rfl
  have hwV:=wl p
  have hnV:num p ≤ 6:=by cases p <;> decide
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro ti dst bs s _ htik hav hd hidx hdst hdesc hwt blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    have hti:ti < num p:=by omega
    have hdrop:(ds p).drop ti = (ds p).getD ti 0 :: (ds p).drop (ti + 1):=by
      have hlen:ti < (ds p).length:=by rw [dl]; exact hti
      rw [List.drop_eq_getElem_cons hlen, List.getD_eq_getElem _ _ hlen]
    rw [hdrop]; dsimp only [vfRunTabsW]
    set rt:=vfRunTabW (wsV p) ((ds p).getD ti 0) bs
    set rest:=vfRunTabsW (wsV p) ((ds p).drop (ti + 1)) rt.2.2
    have hidx1:rt.2.2.idx ≤ (wsV p).length:=by
      rw [hdrop] at hidx; exact le_trans (vfRunTabs_idx_leW (wsV p) ((ds p).drop (ti + 1)) rt.2.2) hidx
    have hdst_all:dst + 4 * rt.1.length + 4 * rest.1.length ≤ 0xfff7b0:=by
      rw [hdrop] at hdst
      change dst + 4 * (rt.1 ++ rest.1).length ≤ 0xfff7b0 at hdst
      rw [List.length_append] at hdst; omega
    have hdst1:dst + 4 * rt.1.length ≤ 0xfff7b0:=by omega
    obtain ⟨u1, hsu1, hu1_pc, he1, hu1_x8, hu1_x9, hu1_x10, hu1_x11, hu1_x12, hu1_x13, hu1_x31, hu1_x2, hu1_x17⟩ :=
      vtab_run p hc hchk hend hsrc_al hsrc_lo hsrc_hi hti hav hd hidx1 hdst1 hdesc hwt blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    change Emitted s u1 dst rt.1 at he1
    change u1.getReg .x9 = W (dst + 4 * rt.1.length) at hu1_x9
    change u1.getReg .x11 = W (src + 8 * num p + 8 * rt.2.2.idx) at hu1_x11
    change (rt.2.2.avail ≠ 0 → u1.getReg .x12 = rt.2.2.buf) at hu1_x12
    change u1.getReg .x13 = W rt.2.2.avail at hu1_x13
    let p2:=bVNext.res.pc.eval u1
    let u2:=bVNext.res.st.toState u1 p2
    have hs2:Steps im u1 2 2 u2:=symRun_sound bVNext (CodeAt.sub hend 2 2 (by decide)) u1 hu1_pc trivial
    have hu2_rp:RegsPreserved [.x8] u1 u2:=SymState.regsPreserved rfl u1 _
    have hu2_x8:u2.getReg .x8 = W (src + 8 * (ti + 1)):=by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bVNext.res, E.eval, hu1_x8]
      exact (add_small _ 8).trans (W_congr (by omega))
    have hbeq:(u1.getReg .x8 + 8#64 == u1.getReg .x10) = decide (k = 0):=by
      have h:u1.getReg .x8 + 8#64 = W (src + 8 * (ti + 1)):=by
        rw [hu1_x8]; exact (add_small _ 8).trans (W_congr (by omega))
      rw [h, hu1_x10]
      by_cases hk0:k = 0
      · rw [decide_eq_true hk0]; have:ti + 1 = num p:=by omega
        rw [this, beq_iff_eq]
      · rw [decide_eq_false hk0, beq_eq_false_iff_ne]
        intro heq
        have:=congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega
    have he2:Emitted s u2 dst rt.1:=he1.congr (mem_toState_nil rfl u1 p2)
    have hrt_cost:10 ≤ rt.2.1:=by
      have h1:10 ≤ (if (decodeDesc ((ds p).getD ti 0)).flags % 2 = 1 then 21 else 13):=by split_ifs <;> omega
      change 10 ≤ (if (decodeDesc ((ds p).getD ti 0)).flags % 2 = 1 then 21 else 13) + _ + _ + _ + 2
      omega
    cases k with
    | zero =>
      have hdrop_nil:(ds p).drop (ti + 1) = []:=List.drop_eq_nil_of_le (by rw [dl]; omega)
      have hu2_pc:u2.pc = 0x23ec#64:=by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVNext.res, E.eval, hbeq, decide_true]
        rfl
      have hsteps:rt.2.1 - 3 - save p ti + 2 = (rt.2.1 + 0) - leftCost p ti:=by
        cases p <;> simp only [num, save, leftCost, Bool.false_eq_true, ↓reduceIte] at htik ⊢ <;> (try split_ifs) <;> omega
      have hrest0:rest = ([], 0, rt.2.2):=by simp only [rest, hdrop_nil, vfRunTabsW]
      have hlast:=(facts p ti hti).2.2.2.2.2.2 (by omega)
      refine ⟨u2, ?_, hu2_pc, ?_, ?_, ?_, (hu2_rp .x2 (by decide)).trans hu1_x2, ?_⟩
      · rw [hrest0]; exact Steps.of_eq (hsu1.trans hs2) hsteps hsteps
      · rw [hrest0, List.append_nil]; exact he2
      · rw [hrest0, List.append_nil]; exact (hu2_rp .x9 (by decide)).trans hu1_x9
      · rw [hrest0]; exact (hu2_rp .x11 (by decide)).trans hu1_x11
      · exact ((hu2_rp .x17 (by decide)).trans hu1_x17).trans hlast
    | succ k' =>
      have hu2_pc:u2.pc = 0x22f8#64:=by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVNext.res, E.eval, hbeq,
          decide_eq_false (Nat.succ_ne_zero k'), Bool.not_false, ↓reduceIte]
      have hdesc2:DataAt (wordsLE (ds p)) src u2 :=
        he2.keep_data hdesc (by omega) (by rw [wordsLE_length, dl]; omega)
      have hwt2:DataAt (wordsLE (wsV p)) (src + 8 * num p) u2 :=
        he2.keep_data hwt (by omega) (by rw [wordsLE_length]; omega)
      have blank2:p = false → Clean u2 (dst + 4 * rt.1.length) :=
        fun h => clean_after_emitted he2 (blank h)
      have hav2:rt.2.2.avail ≤ 64:=vfRunTab_avail_leW (wsV p) ((ds p).getD ti 0) bs hav
      obtain ⟨t, hst, htpc, het, htx9, htx11, htx2, htx17⟩ :=
        ih (ti + 1) (dst + 4 * rt.1.length) rt.2.2 u2 (by omega) (by omega) hav2 (by omega)
          (by rw [hdrop] at hidx; exact hidx) hdst_all hdesc2 hwt2 blank2 hu2_pc hu2_x8
          ((hu2_rp .x9 (by decide)).trans hu1_x9)
          ((hu2_rp .x10 (by decide)).trans hu1_x10)
          ((hu2_rp .x11 (by decide)).trans hu1_x11)
          (fun h => (hu2_rp .x12 (by decide)).trans (hu1_x12 h))
          ((hu2_rp .x13 (by decide)).trans hu1_x13)
          ((hu2_rp .x31 (by decide)).trans hu1_x31)
      have hrest_ge:leftCost p (ti + 1) ≤ rest.2.1:=by
        have hlen:((ds p).drop (ti + 1)).length = k' + 1:=by rw [List.length_drop, dl]; omega
        have hge : ∀ (l:List Nat) (b:BitSt), 10 * l.length ≤ (vfRunTabsW (wsV p) l b).2.1:=by
          intro l; induction l with
          | nil => intro _; simp [vfRunTabsW]
          | cons a as ihl =>
            intro b
            have h1:10 ≤ (vfRunTabW (wsV p) a b).2.1:=by
              have hc:10 ≤ (if (decodeDesc a).flags % 2 = 1 then 21 else 13):=by split_ifs <;> omega
              change 10 ≤ (if (decodeDesc a).flags % 2 = 1 then 21 else 13) + _ + _ + _ + 2; omega
            have h2:=ihl (vfRunTabW (wsV p) a b).2.2
            change 10 * (as.length + 1) ≤ (vfRunTabW (wsV p) a b).2.1 + (vfRunTabsW (wsV p) as (vfRunTabW (wsV p) a b).2.2).2.1
            omega
        have hrest_lb:10 * ((ds p).drop (ti + 1)).length ≤ rest.2.1:=hge ((ds p).drop (ti + 1)) rt.2.2
        cases p <;> simp only [num, leftCost, Bool.false_eq_true, ↓reduceIte] at htik hlen ⊢ <;> omega
      have hsteps:rt.2.1 - 3 - save p ti + 2 + (rest.2.1 - leftCost p (ti + 1)) =
          (rt.2.1 + rest.2.1) - leftCost p ti:=by
        cases p <;> simp only [num, save, leftCost, Bool.false_eq_true, ↓reduceIte] at htik hrest_ge ⊢ <;> (try split_ifs) <;> omega
      refine ⟨t, Steps.of_eq ((hsu1.trans hs2).trans hst) hsteps hsteps, htpc,
        he2.append het hd (by change dst + 4 * (rt.1.length + rest.1.length) ≤ 2 ^ 24; omega), ?_, htx11,
        htx2.trans ((hu2_rp .x2 (by decide)).trans hu1_x2), htx17⟩
      rw [htx9, List.length_append]
      change W (dst + 4 * rt.1.length + 4 * rest.1.length) = W (dst + 4 * (rt.1.length + rest.1.length))
      exact W_congr (by omega)
def vload:List (BitVec 32):=[0xd7c10413#32, 0x00ffd4b7#32, 0xf8048493#32, 0x03040513#32, 0x03040593#32, 0x00000693#32, 0xff010fb7#32]
shrincs_block bLoad:=symRun {} vload 0x22dc#64 7
def coreCode:List (BitVec 32):=vload ++ vloop56 ++ vcheck
theorem coreCode_len:coreCode.length = 64:=rfl
theorem cw_install_core {im:Image} {s:MachineState}
    (hc:CodeAt im 0x22dc coreCode) (hend:CodeAt im 0x23dc vend) (hp:s.pc = 0x22dc)
    (hx2:s.getReg .x2 = 0xffffc4#64)
    (blank:Clean s 0xffcf80)
    (hpkt:DataAt packet 0xfffd40 s) :
    ∃ t, Steps im s 23342 23342 t ∧ t.pc = 0x23f0 ∧
      DataAt (serial expectedCells) 0xffcf80 t ∧
      MemEqOutside [(0xffcf70, 0xfff7b0)] s t ∧
      t.getReg .x11 = W (0xfffd40 + 352) ∧ t.getReg .x9 = W 0xfff7b0:=by
  have hm_mem:MEMORY_BYTES = 2 ^ 24:=rfl
  let src:Nat:=0xfffd40
  have hsrc_al:src % 8 = 0:=by unfold src; decide
  have hsrc_lo:0xfff7b0 ≤ src:=by unfold src; decide
  have hsrc_hi:src + 352 ≤ MEMORY_BYTES:=by unfold src; decide
  change DataAt packet src s at hpkt
  have hcE:CodeAt im 0x22dc vload:=CodeAt.sub hc 0 7 (by decide)
  have hcLoop:CodeAt im 0x22f8 vloop56:=CodeAt.sub hc 7 56 (by decide)
  have hcChk:CodeAt im 0x23d8 vcheck:=CodeAt.sub hc 63 1 (by decide)
  have hob:bLoad.res.obligs s:=by trivial
  let u1:=bLoad.res.toState s
  have hs1:Steps im s 7 7 u1:=symRun_sound bLoad hcE s hp hob
  have hu1_out:MemEqOutside [(0xffcf70, 0xffcf80)] s u1:=fun _ _ => rfl
  have blank1:Clean u1 0xffcf80:=by
    intro i ha hb hz
    rw [← blank i ha hb hz]
    unfold RankBoot.read MachineState.getWord32
    rw [hu1_out _ (by simp only [List.forall_mem_singleton,alignToDword_toNat,W,bv_ofNat_toNat_of_lt (show i < 2^64 by omega)];omega)]
  have hpkt_eq:packet = wordsLE descWords ++ wordsLE weightWords:=by
    simp only [packet, descWords, weightWords, wordsLE, ← List.flatMap_append, List.take_append_drop]
  rw [hpkt_eq] at hpkt
  obtain ⟨hd0, hw0⟩:=split_data (b:=src + 48) hpkt (by rw [wordsLE_length, descWords_len]) (by rw [wordsLE_length, descWords_len])
  have hdesc1:DataAt (wordsLE descWords) src u1 :=
    DpBoot.keep_data hd0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, descWords_len]; omega)
  have hwt1:DataAt (wordsLE weightWords) (src + 48) u1 :=
    DpBoot.keep_data hw0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, weightWords_len]; omega)
  have hu1_x8:u1.getReg .x8 = W (src + 8 * 0):=by
    simp only [u1, Result.toState_getReg, RegFile.get, BinOp.eval, bLoad.res, E.eval, hx2]; unfold src; decide
  have hu1_x10:u1.getReg .x10 = W (src + 48):=by
    simp only [u1, Result.toState_getReg, RegFile.get, BinOp.eval, bLoad.res, E.eval, hx2]; unfold src; decide
  have hu1_x11:u1.getReg .x11 = W (src + 48 + 8 * 0):=hu1_x10
  have hstats:=regStats
  have hdrop0:(ds false).drop 0 = descWords:=rfl
  have hws0:wsV false = weightWords:=rfl
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x11, _, hu2_x17⟩ :=
    vtabs_run false hcLoop hcChk hend (src:=src) hsrc_al hsrc_lo hsrc_hi
      6 0 0xffcf80 ⟨0, 0#64, 0⟩ u1 (by decide) rfl (by decide) (by decide)
      (by rw [hdrop0, hws0]; exact hstats.2.2.le)
      (by rw [hdrop0, hws0]; change 0xffcf80 + 4 * regV.1.length ≤ 0xfff7b0; rw [hstats.1])
      hdesc1 hwt1 (fun _ => blank1) rfl hu1_x8
      (by simp only [u1,Result.toState_getReg,RegFile.get,BinOp.eval,bLoad.res,E.eval,hx2])
      hu1_x10 hu1_x11
      (by intro h; exact absurd rfl h)
      (by simp only [u1,Result.toState_getReg,RegFile.get,BinOp.eval,bLoad.res,E.eval,hx2])
      rfl
  let u3:=bSel.res.toState u2
  have hsSel:Steps im u2 1 1 u3:=symRun_sound bSel (CodeAt.sub hend 4 1 (by decide)) u2 hu2_pc trivial
  have hu3_pc:u3.pc = 0x23f0#64:=by
    simp only [u3, Result.toState_pc, bSel.res, E.eval, CmpOp.eval, hu2_x17]; rfl
  let t:=u3
  have ht_pc:=hu3_pc
  have ht_mem : ∀ q, t.getMem q = u2.getMem q:=fun _ => rfl
  have htot:Steps im s 23342 23342 t:=by
    have h:=(hs1.trans hsu2).trans hsSel
    rw [hdrop0, hws0] at h
    have hlc0:leftCost false 0 = 16:=rfl
    rw [hlc0] at h
    change Steps im s (7 + (regV.2.1 - 16) + 1) (7 + (regV.2.1 - 16) + 1) t at h
    rw [hstats.2.1] at h
    exact h
  rw [hdrop0, hws0] at he2
  have he2t:Emitted u1 t 0xffcf80 regV.1:=he2.congr ht_mem
  have ht_ranks:DataAt (serial regV.1) 0xffcf80 t :=
    (serial_iff regV.1 (by decide) (by rw [hstats.1]; decide) (by rw [hstats.1])).mpr he2t.1
  have hf_ranks:MemEqOutside [(0xffcf80, 0xfff7b0)] u1 t:=by
    have h:=he2t.2
    rw [hstats.1] at h
    exact h.outside (by decide)
  have ht_out:MemEqOutside [(0xffcf70, 0xfff7b0)] s t:=by
    intro q hq
    simp at hq
    exact (hf_ranks q (by simp; omega)).trans (hu1_out q (by simp; omega))
  have ht_x8:t.getReg .x11 = W (src + 352):=by
    change u2.getReg .x11 = _
    rw [hu2_x11, hdrop0, hws0]
    change W (src + 48 + 8 * regV.2.2.idx) = W (src + 352)
    rw [hstats.2.2]
  have ht_x9:t.getReg .x9 = W 0xfff7b0:=by
    have h:t.getReg .x9 = u2.getReg .x9:=rfl
    rw [h, hu2_x9, hdrop0, hws0]
    change W (0xffcf80 + 4 * regV.1.length) = W 0xfff7b0
    rw [hstats.1]
  exact ⟨t, htot, ht_pc, by rw [← regEq]; exact ht_ranks, ht_out, ht_x8, ht_x9⟩
shrincs_block initP:=symRun {} ((coreCode.drop 5).take 2) 0x22f0#64 2
theorem pair_run {im:Image} {s:MachineState}
    (hc:CodeAt im 0x22dc coreCode)
    (he:CodeAt im 0x23dc vend)
    (hp:s.pc = 0x22f0)
    (h8:s.getReg .x8 = W 0xfffd00)
    (h9:s.getReg .x9 = W 0xfe9cc0)
    (h10:s.getReg .x10 = W 0xfffd10)
    (h11:s.getReg .x11 = W 0xfffd10)
    (hd:DataAt pairPacket 0xfffd00 s) :
    ∃ t, Steps im s 4368 4368 t ∧
      t.pc = 0x22cc ∧
      t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x9 = W 0xfea4c0 ∧
      DataAt PairedDisk.dataBytes 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0xfea4c0)] s t:=by
  let u:=initP.res.toState s
  have su:Steps im s 2 2 u :=
    symRun_sound initP (CodeAt.sub hc 5 2 (by decide)) s hp trivial
  unfold pairPacket at hd
  obtain ⟨d, w⟩:=split_data (b:=0xfffd10) hd (by decide +kernel) (by decide +kernel)
  obtain ⟨v, uv, pv, ev, v9, _, v2, v17⟩ :=
    vtabs_run true (CodeAt.sub hc 7 56 (by decide)) (CodeAt.sub hc 63 1 (by decide)) he
      (src:=0xfffd00) (by decide) (by decide) (by decide)
      2 0 0xfe9cc0 ⟨0, 0#64, 0⟩ u (by decide) rfl (by decide) (by decide)
      (show pairV.2.2.idx ≤ 6 from pairStats.2.2.le)
      (show 0xfe9cc0 + 4 * pairV.1.length ≤ 0xfff7b0 by rw [pairStats.1]; decide)
      (fun i h => d i h) (fun i h => w i h)
      (by simp) rfl h8 h9 h10 h11 (fun h => absurd rfl h) rfl rfl
  change Steps im u (pairV.2.1 - 3) (pairV.2.1 - 3) v at uv
  rw [pairStats.2.1] at uv
  change Emitted u v 0xfe9cc0 pairV.1 at ev
  change v.getReg .x9 = W (0xfe9cc0 + 4 * pairV.1.length) at v9
  rw [pairStats.1] at v9
  let t:=bSel.res.toState v
  have vt:=symRun_sound bSel (CodeAt.sub he 4 1 (by decide)) v pv trivial
  have pc:t.pc = 0x22cc:=by
    simp only [t, Result.toState_pc, bSel.res, E.eval, CmpOp.eval, v17]; rfl
  have fm:=ev.2
  rw [pairStats.1] at fm
  rw [← paired_data, ← pairEq]
  have data:=(serial_iff pairV.1 (a:=0xfe9cc0) (by decide) (by rw [pairStats.1]; decide) (by rw [pairStats.1])).mpr ev.1
  exact ⟨t, (su.trans uv).trans vt, pc, v2, v9, fun i hi => data i hi, fm.outside (by decide)⟩
end ShrincsGolfCandidate.S2769.Machine.RankVf.CwGen
namespace ShrincsGolfCandidate.S2769.Machine.RankVf.Tail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (read_away)
open RankBoot (part serial size serial_iff read)
open RankBoot.Tail (limit divCells layout hlimit htop hwide output_eq keep merge infoBlock rounds hmeta hrnd div_value)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {im:Image} {s t:MachineState} {i:Nat}
def vlateCode:List (BitVec 32):=[0x02858413#32, 0x2c048493#32, 0x00300e93#32, 0x038e9e93#32, 0xfa300f13#32, 0x27848f93#32, 0x00000293#32, 0x00840383#32, 0x00140413#32, 0x00729293#32, 0x007282b3#32, 0xfe03d8e3#32, 0x05c28e13#32, 0x007e6c63#32, 0x003e1e13#32, 0x009e0e33#32, 0x000e3e03#32, 0x01e39463#32, 0x01de0e33#32, 0x01c4b023#32, 0x00848493#32, 0xfdf4e2e3#32]
shrincs_block setupV:=symRun {} ((vlateCode.drop 0).take 6) 0x23f0#64 6
shrincs_block resetV:=symRun {} ((vlateCode.drop 6).take 1) 0x2408#64 1
shrincs_block digitV:=symRun {} ((vlateCode.drop 8).take 4) 0x2410#64 4
shrincs_block dispatchV:=symRun {} ((vlateCode.drop 12).take 2) 0x2420#64 2
shrincs_block copyV:=symRun {} ((vlateCode.drop 14).take 4) 0x2428#64 4
shrincs_block incV:=symRun {} ((vlateCode.drop 18).take 1) 0x2438#64 1
shrincs_block storeV:=symRun {} ((vlateCode.drop 19).take 3) 0x243c#64 3
def vfStream:=bytesLE 0xad184400300000002da3a3a3a3a3a3a3a3a3a3a3ac1018003000000009aa0c1c284000000005a80c2040400000000184845cdc02d45d7d0790015b223c4d101c4c01f3601004460e28b5697712183140263b019d213d4319a4872f0384cfbac0c003ad84e456988484848484a58484dab9b790adc4767d0700565b7f2aa451e407dc037e07006204983e7f1c0b1b061c5201e84c4768017c26ab0039687f1e6b253901d9183d231aa6db3b03b203cfbaad8408aeac037f0700766c7f35844c98b4037f07ba357a55210a522b2e01ca107c5e417e2ee1381a6b0073735305c473376515b0847002df03dab9a4a404ad 239
theorem hstream:vfStream.length = 239:=by simp [vfStream,bytesLE]
def rows:=vfMeta ++ vfRounds
theorem rows_len:rows.length = 632:=by decide +kernel
def row (i:Nat):Word:=bytesToWordLE ((rows.drop (8*i)).take 8)
def start (i:Nat):=([0, 1, 3, 4, 5, 6, 8, 11, 12, 17, 26, 33, 43, 47, 48, 50, 59, 60, 62, 63, 64, 65, 67, 70, 71, 76, 86, 93, 103, 110, 112, 114, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 143, 144, 145, 146, 147, 150, 151, 156, 166, 173, 183, 187, 189, 191, 192, 201, 210, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 239]:List Nat).getD i 0
def digits (i:Nat):=start (i+1) - start i - 1
def digit (p:Nat):Word:=(vfStream[p]?.getD 0).signExtend 64
def more (p:Nat) := !BitVec.slt (digit p) 0#64
def acc (p:Nat):Nat → Word
  | 0 => 0
  | n+1 => (acc p n <<< 7) + digit (p+n)
def lastDigit (i:Nat):=digit (start i + digits i)
def encoded (i:Nat):=acc (start i) (digits i + 1) + 92#64
def plain (i:Nat):=BitVec.ult (encoded i) (lastDigit i)
def bump (i:Nat):=lastDigit i == 0xffffffffffffffa3#64
def refIndex (i:Nat):=i - (-(encoded i)).toNat
def dispatchCost (i:Nat):=if plain i then 2 else if bump i then 7 else 6
def rowCost (i:Nat):=1 + 5 * (digits i + 1) + dispatchCost i + 3
def bill:Nat → Nat
  | 0 => 0
  | i+1 => bill i + rowCost i
theorem boundaries : ∀ i < 79,
    start i + digits i + 1 = start (i+1) ∧ start (i+1) ≤ 239 ∧
    (∀ j < digits i, more (start i+j) = true) ∧ more (start i + digits i) = false:=by
  decide +kernel
theorem values : ∀ i < 79,
    if plain i then encoded i = row i else
      refIndex i < i ∧ (encoded i <<< 3) + W (0xfffa70 + 8*i) = W (0xfffa70 + 8*refIndex i) ∧
      (if bump i then row (refIndex i) + 0x0300000000000000#64 else row (refIndex i)) = row i:=by
  decide +kernel
theorem bill_eq:bill 79 = 1776:=by decide +kernel
structure Fixed (s:MachineState) (i:Nat):Prop where
  dst:s.getReg .x9 = W (0xfffa70 + 8*i)
  inc:s.getReg .x29 = 0x0300000000000000#64
  tag:s.getReg .x30 = 0xffffffffffffffa3#64
  stop:s.getReg .x31 = W 0xfffce8
structure Input (s:MachineState) (i j:Nat):Prop extends Fixed s i where
  src:s.getReg .x8 = W (0xfffec8 + (start i + j))
  val:s.getReg .x5 = acc (start i) j
theorem oneDigit (hc:CodeAt im 0x23f0 vlateCode) (hp:s.pc = 0x240c)
    {suf:List Byte} (hsuf:suf.length ≤ 50) (ld:DataAt (vfStream ++ suf) 0xfffed0 s) {j:Nat} (r:Input s i j) (hb:start i + j < 239) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if more (start i+j) then 0x240c else 0x2420) ∧
      Input t i (j+1) ∧ t.getReg .x7 = digit (start i+j) ∧ ∀ q, t.getMem q = s.getMem q:=by
  have hf:fetch im s = some (.base (.LB .x7 .x8 8#12)) :=
    (CodeAt.fetch_at hc 7 0x00840383#32 rfl s hp).trans rfl
  have a:s.getReg .x8 + signExtend12 8#12 = W (0xfffed0 + (start i+j)):=by
    rw [r.src,show signExtend12 8#12 = W 8 from rfl,W,W,W,bv_ofNat_add]
    congr 1
    omega
  have valid:accessValid (s.getReg .x8 + signExtend12 8#12) 1 = true:=by
    rw [a]
    apply accessValid_of_nat _ 1 _ (Nat.mod_one _)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    unfold MEMORY_BYTES
    omega
  let u:=(s.setReg .x7 (digit (start i+j))).setPC 0x2410
  have su:Steps im s 1 1 u:=by
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (m := .load .b .x7 .x8 (signExtend12 8#12)) rfl s]
    rw [a] at valid
    simp only [Micro.exec, LoadKind.width, valid, if_true, LoadKind.read,a,hp,
      Lz.getByte_of_dataAt (by decide:0xfffed0 % 8 = 0) ld (start i+j) (by rw [List.length_append, hstream]; omega) (by omega),
      List.getElem?_append_left (show start i + j < vfStream.length by rw [hstream]; omega)]
    rfl
  have go:=symRun_sound digitV (CodeAt.sub hc 8 4 (by decide)) u rfl trivial
  let t:=digitV.res.toState u
  have h7:u.getReg .x7 = digit (start i+j):=rfl
  refine ⟨t,su.trans go,?_,⟨⟨r.dst,r.inc,r.tag,r.stop⟩,?_,?_⟩,h7,fun _ => rfl⟩
  · change (if !BitVec.slt (u.getReg .x7) 0#64 then _ else _) = _
    rw [h7]
    rfl
  · change s.getReg .x8 + 1#64 = _
    rw [r.src,← Nat.add_assoc,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  · change (s.getReg .x5 <<< 7) + digit (start i+j) = _
    rw [r.val,acc]
theorem readRow (hc:CodeAt im 0x23f0 vlateCode) (hp:s.pc = 0x240c)
    {suf:List Byte} (hsuf:suf.length ≤ 50) (ld:DataAt (vfStream ++ suf) 0xfffed0 s) (hi:i < 79) (r:Input s i 0) :
    ∃ t, Steps im s (5*(digits i+1)) (5*(digits i+1)) t ∧ t.pc = 0x2420 ∧
      Input t i (digits i+1) ∧ t.getReg .x7 = lastDigit i ∧ ∀ q, t.getMem q = s.getMem q:=by
  obtain ⟨h1,h2,h3,h4⟩:=boundaries i hi
  have run : ∀ n ≤ digits i, ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = 0x240c ∧
      Input t i n ∧ ∀ q, t.getMem q = s.getMem q:=by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,fun _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨u,su,up,ru,mu⟩:=ih (by omega)
      obtain ⟨v,uv,vp,rv,_,mv⟩:=oneDigit hc up hsuf (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
      rw [h3 n hn,if_pos rfl] at vp
      rw [Nat.mul_succ]
      exact ⟨v,su.trans uv,vp,rv,fun q => (mv q).trans (mu q)⟩
  obtain ⟨u,su,up,ru,mu⟩:=run _ le_rfl
  obtain ⟨v,uv,vp,rv,v7,mv⟩:=oneDigit hc up hsuf (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
  rw [h4,if_neg (by decide)] at vp
  rw [Nat.mul_succ]
  exact ⟨v,su.trans uv,vp,rv,v7,fun q => (mv q).trans (mu q)⟩
def WrittenRows (s:MachineState) (i:Nat):Prop :=
  ∀ j < i, s.getMem (W (0xfffa70 + 8*j)) = row j
theorem dispatch (hc:CodeAt im 0x23f0 vlateCode)
    (hp:s.pc = 0x2420) (hi:i < 79) (r:Input s i (digits i+1))
    (h7:s.getReg .x7 = lastDigit i) (w:WrittenRows s i) :
    ∃ t, Steps im s (dispatchCost i) (dispatchCost i) t ∧ t.pc = 0x243c ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffec8 + start (i+1)) ∧ t.getReg .x28 = row i ∧
      ∀ q, t.getMem q = s.getMem q:=by
  have h8:s.getReg .x8 = W (0xfffec8 + start (i+1)):=by
    rw [r.src,← Nat.add_assoc (start i),(boundaries i hi).1]
  let u:=dispatchV.res.toState s
  have su:=symRun_sound dispatchV (CodeAt.sub hc 12 2 (by decide)) s hp trivial
  have up:u.pc = if plain i then 0x243c else 0x2428:=by
    change (if BitVec.ult (s.getReg .x5 + 92#64) (s.getReg .x7) then 0x243c#64 else 0x2428#64) = _
    rw [r.val,h7]
    rfl
  have uv:u.getReg .x28 = encoded i:=by
    change s.getReg .x5 + 92#64 = _
    rw [r.val]; rfl
  have ok:=values i hi
  unfold dispatchCost
  split
  next h =>
    rw [if_pos h] at ok up
    exact ⟨u,su,up,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,uv.trans ok,fun _ => rfl⟩
  next h =>
    rw [if_neg h] at ok up
    obtain ⟨lt,addr,out⟩:=ok
    have a:(u.getReg .x28 <<< 3) + u.getReg .x9 = W (0xfffa70 + 8*refIndex i):=by
      rw [uv,show u.getReg .x9 = _ from r.dst,addr]
    let v:=copyV.res.toState u
    have hvalid:accessValid ((u.getReg .x28 <<< 3) + u.getReg .x9 + 0#64) 8 = true:=by
      rw [a]
      exact safeWord (off:=0) (by omega) (by decide) (by unfold MEMORY_BYTES; omega)
    have step:=symRun_sound copyV (CodeAt.sub hc 14 4 (by decide)) u up (by exact hvalid)
    have vv:v.getReg .x28 = row (refIndex i):=by
      change u.getMem ((u.getReg .x28 <<< 3) + u.getReg .x9) = _
      rw [a]
      exact w _ lt
    have vp:v.pc = if bump i then 0x2438 else 0x243c:=by
      change (if (s.getReg .x7 != s.getReg .x30) then 0x243c#64 else 0x2438#64) = _
      rw [h7,r.tag]
      simp only [bne, bump, Bool.not_eq_true']
      by_cases b:(lastDigit i == 0xffffffffffffffa3#64) = true
      · simp only [b, Bool.true_eq_false, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr b, Bool.false_eq_true, ↓reduceIte]; rfl
    split
    next b =>
      rw [if_pos b] at out vp
      have vx:=symRun_sound incV (CodeAt.sub hc 18 1 (by decide)) v vp trivial
      refine ⟨_,(su.trans step).trans vx,rfl,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,?_,fun _ => rfl⟩
      change v.getReg .x28 + s.getReg .x29 = _
      rw [vv,r.inc,out]
    next b =>
      rw [if_neg b] at out vp
      exact ⟨v,su.trans step,vp,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,vv.trans out,fun _ => rfl⟩
theorem writeRow (hc:CodeAt im 0x23f0 vlateCode) (hp:s.pc = 0x243c)
    (hi:i < 79) (r:Fixed s i) (hv:s.getReg .x28 = row i)
    (w:WrittenRows s i) (h8:s.getReg .x8 = W (0xfffec8 + start (i+1))) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if i+1 < 79 then 0x2408 else 0x2448) ∧
      Fixed t (i+1) ∧ t.getReg .x8 = W (0xfffec8 + start (i+1)) ∧ WrittenRows t (i+1) ∧
      MemEqOutside [(0xfffa70+8*i,0xfffa70+8*(i+1))] s t:=by
  have hm:MEMORY_BYTES = 2^24:=rfl
  let t:=storeV.res.toState s
  have st:=symRun_sound storeV (CodeAt.sub hc 19 3 (by decide)) s hp (by
    change accessValid (s.getReg .x9 + 0#64) 8 = true
    rw [r.dst]
    exact safeWord (off:=0) (by omega) (by decide) (by omega))
  have dn:s.getReg .x9 + 8#64 = W (0xfffa70 + 8*(i+1)):=by
    rw [r.dst, Nat.mul_succ,← Nat.add_assoc]
    exact bv_ofNat_add _ 8
  have f:MemEqOutside [(0xfffa70+8*i,0xfffa70+8*(i+1))] s t:=by
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply region s _ .x9 r.dst (len:=8) (by omega)
    intro kv hk
    simp only [storeV.res,List.mem_singleton] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩
  refine ⟨t,st,?_,⟨dn,r.inc,r.tag,r.stop⟩,h8,?_,f⟩
  · change (if BitVec.ult (s.getReg .x9 + 8#64) (s.getReg .x31) then 0x2408#64 else 0x2448#64) = _
    rw [dn,r.stop,BitVec.ult, bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  · intro j hj
    by_cases eq:j = i
    · subst j
      simp only [t,Result.toState_getMem,storeV.res,memEval,Addr.eval,E.eval,r.dst,hv,BitVec.add_zero,if_true]
    · exact (read_away f (by omega) (.inl (by omega))).trans (w j (by omega))
theorem runRows (hc:CodeAt im 0x23f0 vlateCode)
    (hp:s.pc = 0x2408) (r:Fixed s 0)
    (src:s.getReg .x8 = W 0xfffec8) {suf:List Byte} (hsuf:suf.length ≤ 50) (ld:DataAt (vfStream ++ suf) 0xfffed0 s) :
    ∃ t, Steps im s 1776 1776 t ∧ t.pc = 0x2448 ∧ t.getReg .x9 = W 0xfffce8 ∧
      DataAt rows 0xfffa70 t ∧ MemEqOutside [(0xfffa70,0xfffce8)] s t:=by
  have run : ∀ i ≤ 79, ∃ t, Steps im s (bill i) (bill i) t ∧
      t.pc = (if i < 79 then 0x2408 else 0x2448) ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffec8 + start i) ∧ WrittenRows t i ∧
      MemEqOutside [(0xfffa70,0xfffa70+8*i)] s t:=by
    intro i
    induction i with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,src,fun _ h => by omega,fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u,su,up,ru,u8,wu,fu⟩:=ih (by omega)
      rw [if_pos (show i < 79 from hi)] at up
      have lu:=keep ld fu (by unfold MEMORY_BYTES; rw [List.length_append, hstream]; omega) (.inr (by omega))
      let v:=resetV.res.toState u
      have uv:=symRun_sound resetV (CodeAt.sub hc 6 1 (by decide)) u up trivial
      have rv:Input v i 0:=⟨⟨ru.dst,ru.inc,ru.tag,ru.stop⟩,u8,rfl⟩
      obtain ⟨a,va,ap,ra,a7,ma⟩:=readRow hc (s:=v) rfl hsuf (fun j hj => lu j hj) hi rv
      obtain ⟨b,ab,bp,rb,b8,b28,mb⟩:=dispatch hc ap hi ra a7
        (fun j hj => (ma _).trans (wu j hj))
      obtain ⟨t,bt,tp,rt,t8,wt,ft⟩:=writeRow hc bp hi rb b28
        (fun j hj => (mb _).trans ((ma _).trans (wu j hj))) b8
      have fb:MemEqOutside [(0xfffa70,0xfffa70+8*i)] s b :=
        fun q hq => (mb q).trans ((ma q).trans (fu q hq))
      exact ⟨t,su.trans (((uv.trans va).trans ab).trans bt),tp,rt,t8,wt,merge fb ft (by omega) (by omega)⟩
  obtain ⟨t,st,tp,rt,_,wt,ft⟩:=run 79 le_rfl
  rw [bill_eq] at st
  refine ⟨t,st,tp,rt.dst,?_,ft⟩
  intro j hj
  rw [rows_len] at hj
  exact wt j (by omega)
theorem vinstall
    (hc:CodeAt im 0x23f0 vlateCode)
    (hp:s.pc = 0x23f0)
    (h9:s.getReg .x9 = W 0xfff7b0)
    (h11:s.getReg .x11 = W 0xfffea0)
    {suf:List Byte} (hsuf:suf.length ≤ 50)
    (hd:DataAt (vfStream ++ suf) 0xfffed0 s) :
    ∃ t, Steps im s 1782 1782 t ∧
      t.pc = 0x2448 ∧
      DataAt vfMeta RO_META t ∧
      DataAt vfRounds VF_RO_ROUNDS t ∧
      MemEqOutside [(0xfffa70, 0xfffce8)] s t:=by
  let u:=setupV.res.toState s
  have su:Steps im s 6 6 u :=
    symRun_sound setupV (CodeAt.sub hc 0 6 (by decide)) s hp trivial
  have f:Fixed u 0:=by
    constructor <;>
      simp only [u, Result.toState_getReg, setupV.res, RegFile.get, E.eval, BinOp.eval, h9] <;> rfl
  have x8:u.getReg .x8 = W 0xfffec8:=by
    change s.getReg .x11 + 40#64 = _
    rw [h11]; rfl
  obtain ⟨v, uv, pv, _, dv, mv⟩ :=
    runRows hc (s:=u) rfl f x8 hsuf (fun j hj => hd j hj)
  unfold rows at dv
  obtain ⟨dm, dr⟩:=DpBoot.split_data (b:=VF_RO_ROUNDS) dv (by decide +kernel) (by decide +kernel)
  exact ⟨v, su.trans uv, pv,
    fun i hi => dm i hi,
    fun i hi => dr i hi,
    fun a ha => mv a ha⟩
end ShrincsGolfCandidate.S2769.Machine.RankVf.Tail
namespace ShrincsGolfCandidate.S2769.Machine.RankVf
open RankBoot (masks masks_len ranks ranks_len orig rest)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {im:Image} {pc:Word} {s t:MachineState}
def vsgCompact:=RankBoot.CwGen.packet ++ (vfDivBytes ++ Tail.vfStream)
abbrev Tail.vearlyCode:=CwGen.vend
def vsgCode:=CwGen.coreCode
theorem vsgCompact_len:vsgCompact.length = 639:=by
  simp only [vsgCompact, List.length_append, RankBoot.CwGen.packet_len, Tail.hstream]
  decide +kernel
theorem vsgCode_len:vsgCode.length = 64:=CwGen.coreCode_len
theorem vsg_install (hc:CodeAt im pc vsgCode)
    (hEa:CodeAt im 0x23dc Tail.vearlyCode) (hLa:CodeAt im 0x23f0 Tail.vlateCode)
    (hpc:pc = 0x22dc) (hp:s.pc = pc)
    (hx2:s.getReg .x2 = 0xffffc4#64)
    (blank:RankBoot.CwGen.Clean s 0xffcf80)
    {suf:List Byte} (hsuf:suf.length ≤ 50) (d:DataAt (vsgCompact ++ suf) 0xfffd40 s) :
    ∃ t, Steps im s 25124 25124 t ∧ t.pc = 0x2448 ∧
      DataAt ranks 0xffcf80 t ∧
      DataAt vfMeta RO_META t ∧
      DataAt vfRounds VF_RO_ROUNDS t ∧
      DataAt vfDivBytes VF_RO_DIVS t ∧
      MemEqOutside [(0xffcf70, 0xfffce8)] s t:=by
  subst pc
  rw [vsgCompact, List.append_assoc, List.append_assoc] at d
  obtain ⟨x, y⟩:=DpBoot.split_data (b:=0xfffea0) d (by rw [RankBoot.CwGen.packet_len]) (by rw [RankBoot.CwGen.packet_len])
  obtain ⟨dv0, strm0⟩:=DpBoot.split_data (b:=0xfffed0) y (by decide +kernel) (by decide +kernel)
  obtain ⟨t, st, tp, td, ft, tx11, tx9⟩ :=
    CwGen.cw_install_core hc hEa hp hx2 blank x
  rw [RankBoot.cw_ranks] at td
  have tdv:DataAt vfDivBytes VF_RO_DIVS t :=
    RankBoot.Tail.keep dv0 ft (by decide +kernel) (.inr (by decide))
  have ty:DataAt (Tail.vfStream ++ suf) 0xfffed0 t :=
    RankBoot.Tail.keep strm0 ft (by unfold MEMORY_BYTES; rw [List.length_append, Tail.hstream]; omega) (.inr (by decide))
  obtain ⟨v, tv, vp, vmd, vrnd, vf⟩:=Tail.vinstall hLa tp tx9 tx11 hsuf ty
  have vd:=RankBoot.Tail.keep td vf (by rw [ranks_len]; decide) (.inl (by rw [ranks_len]; decide))
  have vdiv:=RankBoot.Tail.keep tdv vf (by decide +kernel) (.inr (by decide))
  refine ⟨v, st.trans tv, vp, vd, vmd, vrnd, vdiv, ?_⟩
  intro q hq
  simp only [List.forall_mem_singleton] at hq
  exact (vf q (by simp; omega)).trans (ft q (by simp; omega))
end ShrincsGolfCandidate.S2769.Machine.RankVf
