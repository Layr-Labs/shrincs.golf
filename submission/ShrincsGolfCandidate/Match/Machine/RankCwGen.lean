-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): new `cw_install_split`: `cw_install` with the 13 entry words, the 71 loop words and the final word at three places, joined by two jumps (23,393 steps); its proof is that of `cw_install`.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): taken from our level m (work993m), where it came from yukonautominer's public PR 996 (submission d3e68eb1); no other change.
-- Source: yukonautominer, public shrincs.golf PR 996 (submission d3e68eb1): the step-by-step proof of the rank generator (RankCwGen.lean of PR 996, unchanged; its fixed addresses 0xfffb20/0xffcf70 are also those of the PR 993 signer after the second unpack pass); adapted to the PR 993 layout.
import ShrincsGolfCandidate.Match.Machine.RankCwBlocks
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.CwGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (split_data)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
private theorem add_small (a b : Nat) : W a + W b = W (a + b) := by
  simp only [W, ← BitVec.ofNat_add]
private theorem add_neg1_of_pos {x : Nat} (hx : 1 ≤ x) (hx2 : x < 2 ^ 32) :
    W x + 0xffffffffffffffff#64 = W (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
      show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 by decide,
      bv_ofNat_toNat_of_lt (by omega)]
  have : x + (2 ^ 64 - 1) = (x - 1) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private theorem W_congr {a b : Nat} (h : a = b) : W a = W b := congrArg W h
private theorem mem_toState_nil {st : SymState} (h : st.mem = []) (s : MachineState) (p : Word) :
    ∀ q, (st.toState s p).getMem q = s.getMem q := fun _ => by
  simp [SymState.toState_getMem, h, memEval]
private theorem getReg_setPC_setReg_eq (s : MachineState) (rd : Reg) (v p : Word) (h : rd ≠ .x0) :
    ((s.setReg rd v).setPC p).getReg rd = v := by
  change (s.setReg rd v).getReg rd = v; exact MachineState.getReg_setReg_eq h
private theorem rp_setPC_setReg (s : MachineState) (rd : Reg) (v p : Word) :
    RegsPreserved [rd] s ((s.setReg rd v).setPC p) := by
  intro r hr; change (s.setReg rd v).getReg r = s.getReg r
  have hne : r ≠ rd := by simpa using hr
  exact MachineState.getReg_setReg_ne s rd r v hne.symm
private theorem code_sub {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 13)) (sl 13 71))
    (i n : Nat) (h : i + n ≤ 84) (hlo : 13 ≤ i := by decide) :
    CodeAt im (pc + W (4 * i)) (sl i n) := by
  have h1 := CodeAt.sub hc (i - 13) n (by simp only [sl, List.length_take, List.length_drop, code_len]; omega)
  have hpc : pc + W (4 * 13) + BitVec.ofNat 64 (4 * (i - 13)) = pc + W (4 * i) := by
    simp only [W, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hsl : ((sl 13 71).drop (i - 13)).take n = sl i n := by
    simp only [sl, List.drop_take, List.drop_drop, List.take_take]
    rw [show 13 + (i - 13) = i by omega, min_eq_left (by omega)]
  rwa [hpc, hsl] at h1
private theorem rel_pc (pc : Word) (i j : Nat) :
    (0x1000#64 + W (4 * j)) + ((pc + W (4 * i)) - 0x1000#64) = pc + W (4 * (i + j)) := by
  simp only [W, BitVec.ofNat_add, Nat.mul_add]
  bv_omega
private theorem rel_pc_sub (pc : Word) (i j k : Nat) (hk : k ≤ i + j) :
    (0x1000#64 + W (4 * j) - W (4 * k)) + ((pc + W (4 * i)) - 0x1000#64) = pc + W (4 * (i + j - k)) := by
  simp only [W]
  have h1 : 4 * (i + j - k) + 4 * k = 4 * i + 4 * j := by omega
  have h2 : BitVec.ofNat 64 (4 * (i + j - k)) + BitVec.ofNat 64 (4 * k) =
      BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, h1]
  bv_omega
private theorem slt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (W a).slt (W b) = decide (a < b) := by
  have ha' : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have hb' : (W b).toNat = b := bv_ofNat_toNat_of_lt (by omega)
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, ha', hb']
  rw [if_pos (by omega), if_pos (by omega)]
  simp only [Int.ofNat_lt]
private theorem slt_sub_zero {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    (W a - W b).slt 0#64 = decide (a < b) := by
  have ha' : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have hb' : (W b).toNat = b := bv_ofNat_toNat_of_lt (by omega)
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_zero,
      BitVec.toNat_sub, ha', hb']
  by_cases h : a < b
  · have hlt : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - b + a := Nat.mod_eq_of_lt (by omega)
    rw [hlt, if_neg (by omega), decide_eq_true (by omega), decide_eq_true h]
  · have hge : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
      have : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hge, if_pos (by omega), decide_eq_false (by omega), decide_eq_false h]
private theorem packWord_step {d0 d1 d2 d3 : Nat}
    (h0 : d0 < 256) (h1 : d1 < 256) (h2 : d2 < 255) (h3 : 1 ≤ d3) (h3' : d3 < 256) :
    (packWord d0 d1 d2 d3).zeroExtend 64 + (0xffffffffff010000#64 : Word) =
      (packWord d0 d1 (d2 + 1) (d3 - 1)).zeroExtend 64 := by
  have h1' : ((packWord d0 d1 d2 d3).zeroExtend 64).toNat =
      d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 := by
    simp only [packWord, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hl : d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (lt_trans hl (by decide))]
  have h2' : ((packWord d0 d1 (d2 + 1) (d3 - 1)).zeroExtend 64).toNat =
      d0 + d1 * 2 ^ 8 + (d2 + 1) * 2 ^ 16 + (d3 - 1) * 2 ^ 24 := by
    simp only [packWord, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hl : d0 + d1 * 2 ^ 8 + (d2 + 1) * 2 ^ 16 + (d3 - 1) * 2 ^ 24 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (lt_trans hl (by decide))]
  have hc : (0xffffffffff010000#64 : Word).toNat = 2 ^ 64 - 2 ^ 24 + 2 ^ 16 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1', h2', hc]
  set x := d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24
  have hx1 : 2 ^ 24 ≤ x := by omega
  have hx2 : x < 2 ^ 32 := by omega
  have hsum : x + (2 ^ 64 - 2 ^ 24 + 2 ^ 16) = (x - 2 ^ 24 + 2 ^ 16) + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega
private theorem packWord_init {d0 d1 d2 rem2 : Nat}
    (h0 : d0 < 256) (h1 : d1 < 256) (h2 : d2 ≤ rem2) (hr : rem2 < 256) :
    (((W d0 ||| (W d1 <<< 8)) ||| (W d2 <<< 16)) ||| ((W rem2 - W d2) <<< 24)) =
      (packWord d0 d1 d2 (rem2 - d2)).zeroExtend 64 := by
  have hsub : W rem2 - W d2 = W (rem2 - d2) := by
    apply BitVec.eq_of_toNat_eq; simp only [W, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsub]
  have e1 : W d0 ||| (W d1 <<< 8) = W (d0 + d1 * 2 ^ 8) :=
    bv_or_shift_eq_add (k := 8) (by omega) (by omega) (by omega)
  have e2 : W (d0 + d1 * 2 ^ 8) ||| (W d2 <<< 16) = W (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16) :=
    bv_or_shift_eq_add (k := 16) (by omega) (by omega) (by omega)
  have e3 : W (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16) ||| (W (rem2 - d2) <<< 24) =
      W (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + (rem2 - d2) * 2 ^ 24) :=
    bv_or_shift_eq_add (k := 24) (by omega) (by omega) (by omega)
  rw [e1, e2, e3]
  apply BitVec.eq_of_toNat_eq
  simp only [packWord, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W]
  have hlt : d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + (rem2 - d2) * 2 ^ 24 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
def Emitted (s t : MachineState) (dst : Nat) (xs : List Cell) : Prop :=
  Stream t dst xs ∧ Frame dst (dst + 4 * xs.length) s t
theorem Emitted.nil (s : MachineState) (dst : Nat) : Emitted s s dst [] :=
  ⟨fun _ h => absurd h (by simp), Frame.unchanged (fun _ => rfl)⟩
theorem Emitted.congr {s t u : MachineState} {dst : Nat} {xs : List Cell}
    (e : Emitted s t dst xs) (hm : ∀ q, u.getMem q = t.getMem q) : Emitted s u dst xs := by
  refine ⟨fun i hi => ?_, ⟨fun i ha hi ho => ?_, fun q hq => (hm q).trans (e.2.mem q hq)⟩⟩
  · simpa [read, MachineState.getWord32, hm] using e.1 i hi
  · simpa [read, MachineState.getWord32, hm] using e.2.slot i ha hi ho
theorem Emitted.congr2 {s s' t t' : MachineState} {dst : Nat} {xs : List Cell}
    (e : Emitted s t dst xs) (hs : ∀ q, s'.getMem q = s.getMem q) (ht : ∀ q, t'.getMem q = t.getMem q) :
    Emitted s' t' dst xs := by
  refine ⟨fun i hi => ?_, ⟨fun i ha hi ho => ?_, fun q hq => by rw [ht, hs]; exact e.2.mem q hq⟩⟩
  · simpa [read, MachineState.getWord32, ht] using e.1 i hi
  · simpa [read, MachineState.getWord32, hs, ht] using e.2.slot i ha hi ho
theorem Emitted.one (s : MachineState) {dst : Nat} (v : Cell)
    (ha : dst % 4 = 0) (hz : dst + 4 ≤ MEMORY_BYTES) :
    Emitted s (s.setWord32 (W dst) v) dst [v] := by
  have ⟨hr, hf⟩ := put s dst v ha hz
  exact ⟨Stream.cons.mpr ⟨hr, fun _ h => absurd h (by simp)⟩, hf⟩
theorem Emitted.append {s t u : MachineState} {dst : Nat} {xs ys : List Cell}
    (e1 : Emitted s t dst xs) (e2 : Emitted t u (dst + 4 * xs.length) ys)
    (ha : dst % 4 = 0) (hz : dst + 4 * (xs.length + ys.length) ≤ MEMORY_BYTES) :
    Emitted s u dst (xs ++ ys) := by
  have h1 : Stream u dst xs := e1.1.keep e2.2 ha (by omega) (Or.inl (le_refl _))
  have h2 : Stream u dst (xs ++ ys) := h1.append e2.1 rfl
  have hf : Frame dst (dst + 4 * (xs ++ ys).length) s u := by
    rw [List.length_append, Nat.mul_add, ← Nat.add_assoc]
    exact e1.2.link e2.2 (by omega) (by omega)
  exact ⟨h2, hf⟩
theorem Emitted.keep_data {s t : MachineState} {dst a : Nat} {xs : List Cell} {bs : List Byte}
    (e : Emitted s t dst xs) (h : DataAt bs a s) (hb : dst + 4 * xs.length ≤ a)
    (hz : a + bs.length ≤ MEMORY_BYTES) : DataAt bs a t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  apply DpBoot.keep_data h _ (by omega)
  intro q hq _
  exact e.2.mem q (Or.inr (by omega))
private theorem rp_trans {r1 r2 : List Reg} {s t u : MachineState}
    (h1 : RegsPreserved r1 s t) (h2 : RegsPreserved r2 t u) :
    RegsPreserved (r1 ++ r2) s u := by
  intro r hr
  have h1' : r ∉ r1 := fun m => hr (List.mem_append_left r2 m)
  have h2' : r ∉ r2 := fun m => hr (List.mem_append_right r1 m)
  exact (h2 r h2').trans (h1 r h1')
private theorem rp_sub {r1 r2 : List Reg} {s t : MachineState}
    (h : RegsPreserved r1 s t) (sub : r1.all (fun r => r ∈ r2) = true) : RegsPreserved r2 s t := by
  intro r hr; apply h r; intro hm
  exact hr (decide_eq_true_eq.mp ((List.all_eq_true.mp sub) r hm))
private theorem nextWt_idx_leW (wt : List Nat) (td : TabDesc) (bs : BitSt) : bs.idx ≤ (nextWtW wt td bs).2.2.idx := by
  by_cases h : bs.avail < td.bits <;> simp [nextWtW, h]
private theorem nextWt_avail_leW (wt : List Nat) (td : TabDesc) (bs : BitSt) (h : bs.avail ≤ 64) :
    (nextWtW wt td bs).2.2.avail ≤ 64 := by
  by_cases hlt : bs.avail < td.bits <;> simp [nextWtW, hlt] <;> omega
private theorem runD2_idx_leW (wt : List Nat) (td : TabDesc) (d0 d1 rem2 : Nat) :
    ∀ n d2 bs, bs.idx ≤ (runD2W wt td d0 d1 rem2 d2 n bs).2.2.idx
  | 0, _, _ => le_refl _
  | n + 1, d2, bs => by
    unfold runD2W; dsimp
    exact le_trans (nextWt_idx_leW wt td bs) (runD2_idx_leW wt td d0 d1 rem2 n (d2 + 1) _)
private theorem runD2_avail_leW (wt : List Nat) (td : TabDesc) (d0 d1 rem2 : Nat) :
    ∀ n d2 bs, bs.avail ≤ 64 → (runD2W wt td d0 d1 rem2 d2 n bs).2.2.avail ≤ 64
  | 0, _, _, h => h
  | n + 1, d2, bs, h => by
    unfold runD2W; dsimp
    exact runD2_avail_leW wt td d0 d1 rem2 n (d2 + 1) _ (nextWt_avail_leW wt td bs h)
private theorem runD1_idx_leW (wt : List Nat) (td : TabDesc) (d0 rem1 : Nat) :
    ∀ n d1 bs, bs.idx ≤ (runD1W wt td d0 rem1 d1 n bs).2.2.idx
  | 0, _, _ => le_refl _
  | n + 1, d1, bs => by
    unfold runD1W; dsimp
    split
    · exact runD1_idx_leW wt td d0 rem1 n (d1 + 1) bs
    · exact le_trans (runD2_idx_leW wt td d0 d1 (rem1 - d1) _ _ bs) (runD1_idx_leW wt td d0 rem1 n (d1 + 1) _)
private theorem runD1_avail_leW (wt : List Nat) (td : TabDesc) (d0 rem1 : Nat) :
    ∀ n d1 bs, bs.avail ≤ 64 → (runD1W wt td d0 rem1 d1 n bs).2.2.avail ≤ 64
  | 0, _, _, h => h
  | n + 1, d1, bs, h => by
    unfold runD1W; dsimp
    split
    · exact runD1_avail_leW wt td d0 rem1 n (d1 + 1) bs h
    · exact runD1_avail_leW wt td d0 rem1 n (d1 + 1) _ (runD2_avail_leW wt td d0 d1 (rem1 - d1) _ _ bs h)
private theorem runD0_idx_leW (wt : List Nat) (td : TabDesc) :
    ∀ n d0 bs, bs.idx ≤ (runD0W wt td d0 n bs).2.2.idx
  | 0, _, _ => le_refl _
  | n + 1, d0, bs => by
    unfold runD0W; dsimp
    exact le_trans (runD1_idx_leW wt td d0 (td.E - d0) (min td.c1 (td.E - d0) + 1) 0 bs) (runD0_idx_leW wt td n (d0 + 1) _)
private theorem runD0_avail_leW (wt : List Nat) (td : TabDesc) :
    ∀ n d0 bs, bs.avail ≤ 64 → (runD0W wt td d0 n bs).2.2.avail ≤ 64
  | 0, _, _, h => h
  | n + 1, d0, bs, h => by
    unfold runD0W; dsimp
    exact runD0_avail_leW wt td n (d0 + 1) _ (runD1_avail_leW wt td d0 (td.E - d0) (min td.c1 (td.E - d0) + 1) 0 bs h)
private theorem runTab_idx_leW (wt : List Nat) (w : Nat) (bs : BitSt) : bs.idx ≤ (runTabW wt w bs).2.2.idx := by
  unfold runTabW; dsimp; exact runD0_idx_leW wt (decodeDesc w) (min (decodeDesc w).c0 (decodeDesc w).E + 1) 0 bs
theorem runTab_avail_leW (wt : List Nat) (w : Nat) (bs : BitSt) (h : bs.avail ≤ 64) :
    (runTabW wt w bs).2.2.avail ≤ 64 := by
  unfold runTabW; dsimp; exact runD0_avail_leW wt (decodeDesc w) (min (decodeDesc w).c0 (decodeDesc w).E + 1) 0 bs h
theorem runTabs_idx_leW (wt : List Nat) : ∀ ws bs, bs.idx ≤ (runTabsW wt ws bs).2.2.idx
  | [], _ => le_refl _
  | w :: ws, bs => by
    unfold runTabsW; dsimp
    exact le_trans (runTab_idx_leW wt w bs) (runTabs_idx_leW wt ws _)
theorem runTab_avail_le (w : Nat) (bs : BitSt) (h : bs.avail ≤ 64) :
    (runTab w bs).2.2.avail ≤ 64 := runTab_avail_leW weightWords w bs h
theorem runTabs_idx_le : ∀ ws bs, bs.idx ≤ (runTabs ws bs).2.2.idx :=
  runTabs_idx_leW weightWords
abbrev ValidDesc (td : TabDesc) : Prop :=
  td.c0 < 256 ∧ td.c1 < 256 ∧ td.c2 < 256 ∧ td.c3 < 256 ∧
  td.E < 256 ∧ td.bw < 256 ∧ 1 ≤ td.bits ∧ td.bits ≤ 8 ∧ td.flags < 256
private theorem descWords_valid : ∀ i < 6, ValidDesc (decodeDesc (descWords.getD i 0)) := by
  intro i hi
  interval_cases i <;> unfold ValidDesc <;> decide +kernel
private theorem decodeDesc_packWord (w : Nat) :
    let td := decodeDesc w
    BitVec.ofNat 32 w = packWord td.c0 td.c1 td.c2 td.c3 := by
  dsimp only [decodeDesc, packWord]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega
private theorem bv_and_mask (x : Word) (k : Nat) (hk : k ≤ 8) :
    x &&& W (2 ^ k - 1) = W (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (W (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
    exact bv_ofNat_toNat_of_lt (by omega)
  rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
  have : x.toNat % 2 ^ k < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk; omega)
  exact (bv_ofNat_toNat_of_lt this).symm
private theorem bv_ushiftRight_w (x : Word) (k : Nat) (hk : k < 64) :
    x >>> ((W k).toNat % 64) = x >>> k := by
  rw [bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]
private theorem bv_sll_one_sub (k : Nat) (hk : 1 ≤ k) (hk2 : k ≤ 8) :
    (1#64 <<< ((W k).toNat % 64)) + 0xffffffffffffffff#64 = W (2 ^ k - 1) := by
  have hklt : k < 64 := by omega
  rw [bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hklt]
  have hpow : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk2
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega)]
  have hmod : 2 ^ k % 2 ^ 64 = 2 ^ k := Nat.mod_eq_of_lt (by omega)
  rw [show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 by decide,
      Nat.one_shiftLeft, hmod]
  have : 2 ^ k + (2 ^ 64 - 1) = (2 ^ k - 1) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact (bv_ofNat_toNat_of_lt (by omega)).symm
private theorem fetch_at {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 13)) (sl 13 71))
    {s : MachineState} (i : Nat) (hi : i < 84) (hpc : s.pc = pc + W (4 * i))
    (hlo : 13 ≤ i := by decide) :
    fetch im s = decodeInstruction (code[i]'(by rw [code_len]; omega)) := by
  have hsub := code_sub hc i 1 (by omega) hlo
  have heq : sl i 1 = [code[i]'(by rw [code_len]; omega)] := by
    simp only [sl]
    rw [List.drop_eq_getElem_cons (by rw [code_len]; omega)]; rfl
  rw [heq] at hsub
  exact (CodeAt.fetch_at hsub 0 _ rfl s (by simpa [BitVec.add_zero] using hpc))
private theorem inner_sub {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 38)) (sl 38 40))
    (i n : Nat) (h : i + n ≤ 78) (hlo : 38 ≤ i := by decide) :
    CodeAt im (pc + W (4 * i)) (sl i n) := by
  have h1 := CodeAt.sub hc (i - 38) n (by simp only [sl, List.length_take, List.length_drop, code_len]; omega)
  have hpc : pc + W (4 * 38) + BitVec.ofNat 64 (4 * (i - 38)) = pc + W (4 * i) := by
    simp only [W, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hsl : ((sl 38 40).drop (i - 38)).take n = sl i n := by
    simp only [sl, List.drop_take, List.drop_drop, List.take_take]
    rw [show 38 + (i - 38) = i by omega, min_eq_left (by omega)]
  rwa [hpc, hsl] at h1

private theorem inner_fetch {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 38)) (sl 38 40))
    {s : MachineState} (i : Nat) (hi : i < 78) (hpc : s.pc = pc + W (4 * i))
    (hlo : 38 ≤ i := by decide) :
    fetch im s = decodeInstruction (code[i]'(by rw [code_len]; omega)) := by
  have hsub := inner_sub hc i 1 (by omega) hlo
  have heq : sl i 1 = [code[i]'(by rw [code_len]; omega)] := by
    simp only [sl]
    rw [List.drop_eq_getElem_cons (by rw [code_len]; omega)]; rfl
  rw [heq] at hsub
  exact (CodeAt.fetch_at hsub 0 _ rfl s (by simpa [BitVec.add_zero] using hpc))

private theorem emit_run {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 38)) (sl 38 40)) :
    ∀ (w dst : Nat) (cell : Cell) (s : MachineState),
      1 ≤ w → w < 2 ^ 32 → dst % 4 = 0 → dst + 4 * w ≤ MEMORY_BYTES →
      s.pc = pc + W (4 * 67) →
      s.getReg .x5 = W w → s.getReg .x9 = W dst → s.getReg .x30 = cell.zeroExtend 64 →
      ∃ t, Steps im s (4 * w) (4 * w) t ∧ t.pc = pc + W (4 * 71) ∧
        Emitted s t dst (List.replicate w cell) ∧
        t.getReg .x9 = W (dst + 4 * w) ∧
        RegsPreserved [.x5, .x9] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro w
  induction w with
  | zero => intro _ _ _ hw; omega
  | succ w ih =>
    intro dst cell s _ hw hd hz hpc hx5 hx9 hx30
    have hf67 : fetch im s = some (.base (.SW .x9 .x30 0#12)) := (inner_fetch hc 67 (by decide) hpc).trans rfl
    have hs1 := step_sw hf67 (a := dst) (by rw [hx9]; simp [signExtend12, W]) hd (by omega)
    set u1 := (s.setWord32 (W dst) ((s.getReg .x30).truncate 32)).setPC (s.pc + 4)
    have htrunc : (s.getReg .x30).truncate 32 = cell := by
      rw [hx30]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
    have he1 : Emitted s u1 dst [cell] := by
      have e := Emitted.one s cell hd (by omega)
      exact e.congr2 (fun _ => rfl) (fun q => by change (s.setWord32 (W dst) ((s.getReg .x30).truncate 32)).getMem q = (s.setWord32 (W dst) cell).getMem q; rw [htrunc])
    have hu1_pc : u1.pc = pc + W (4 * 68) := by
      simp only [u1, MachineState.setPC, hpc, W]; bv_omega
    have hu1_x5 : u1.getReg .x5 = W (w + 1) := hx5
    have hu1_x9 : u1.getReg .x9 = W dst := hx9
    have hcA := inner_sub hc 68 3 (by decide)
    let p2 := bEmitAdv.res.pc.eval u1 + ((pc + W (4 * 68)) - 0x1000#64)
    let u2 := bEmitAdv.res.st.toState u1 p2
    have hs2 : Steps im u1 3 3 u2 := symRun_reloc bEmitAdv rfl hcA u1 hu1_pc trivial
    have hu2_mem : ∀ q, u2.getMem q = u1.getMem q := mem_toState_nil rfl u1 p2
    have hu2_rp : RegsPreserved [.x5, .x9] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_x5 : u2.getReg .x5 = W w := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bEmitAdv.res, E.eval, hu1_x5]
      exact (add_neg1_of_pos (by omega) (by omega)).trans (W_congr (by omega))
    have hu2_x9 : u2.getReg .x9 = W (dst + 4) := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bEmitAdv.res, E.eval, hu1_x9]
      exact add_small dst 4
    have hu2_x5_cond : (u1.getReg .x5 + 0xffffffffffffffff#64 == 0#64) = decide (w = 0) := by
      have h : u1.getReg .x5 + 0xffffffffffffffff#64 = W w := by
        simpa [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bEmitAdv.res, E.eval] using hu2_x5
      rw [h]
      by_cases h0 : w = 0
      · subst h0; decide
      · rw [decide_eq_false h0, beq_eq_false_iff_ne]
        intro eq
        have := congrArg BitVec.toNat eq
        rw [bv_ofNat_toNat_of_lt (by omega)] at this
        exact h0 this
    cases w with
    | zero =>
      have hu2_pc : u2.pc = pc + W (4 * 71) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bEmitAdv.res, E.eval, hu2_x5_cond]
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 68 3
      refine ⟨u2, hs1.trans hs2, hu2_pc, he1.congr hu2_mem, ?_, ?_⟩
      · simpa using hu2_x9
      · exact fun r hr => hu2_rp r hr
    | succ w' =>
      have hu2_pc : u2.pc = pc + W (4 * 67) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bEmitAdv.res, E.eval, hu2_x5_cond]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        have h := rel_pc_sub pc 68 2 3 (by decide)
        simpa [W] using h
      have hu2_x30 : u2.getReg .x30 = cell.zeroExtend 64 := (hu2_rp .x30 (by decide)).trans hx30
      obtain ⟨t, ht, htp, hte, htx9, htrp⟩ :=
        ih (dst + 4) cell u2 (by omega) (by omega) (by omega) (by omega) hu2_pc hu2_x5 hu2_x9 hu2_x30
      have htot : Steps im s (4 * (w' + 1 + 1)) (4 * (w' + 1 + 1)) t := by
        have h := (hs1.trans hs2).trans ht
        rw [show 1 + 3 + 4 * (w' + 1) = 4 * (w' + 1 + 1) by omega] at h
        exact h
      refine ⟨t, htot, htp, ?_, ?_, fun r hr => (htrp r hr).trans (hu2_rp r hr)⟩
      · have he := (he1.congr hu2_mem).append hte hd (by simp; omega)
        simpa [List.replicate_succ] using he
      · rw [htx9]; exact W_congr (by omega)
private theorem d2_run (wt : List Nat) (off : Nat) (hw : wt.length ≤ 38) (ho : off ≤ 48) (oa : off % 8 = 0) {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 38)) (sl 38 40))
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    {td : TabDesc} (hvd : ValidDesc td) :
    ∀ (n d0 d1 rem2 d2 dst : Nat) (bs : BitSt) (s : MachineState),
      1 ≤ n → d0 < 256 → d1 < 256 → rem2 < 256 → d2 + n - 1 ≤ rem2 →
      bs.avail ≤ 64 → dst % 4 = 0 →
      (runD2W wt td d0 d1 rem2 d2 n bs).2.2.idx ≤ wt.length →
      dst + 4 * (runD2W wt td d0 d1 rem2 d2 n bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE wt) (src + off) s →
      s.pc = pc + W (4 * 58) →
      s.getReg .x7 = W (d2 + n - 1) →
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
      let res := runD2W wt td d0 d1 rem2 d2 n bs
      ∃ t, Steps im s res.2.1 res.2.1 t ∧ t.pc = pc + W (4 * 74) ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + off + 8 * res.2.2.idx) ∧
        (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
        t.getReg .x13 = W res.2.2.avail ∧
        RegsPreserved [.x5, .x9, .x11, .x12, .x13, .x25, .x30] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨_, _, _, _, _, hbw, hbits1, hbits8, _⟩ := hvd
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro d0 d1 rem2 d2 dst bs s _ hd0 hd1 hrem hd2le hav hd hidx hdst hwt
      hpc hx7 hx9 hx11 hx12 hx13 hx19 hx20 hx21 hx25 hx30 hx31
    dsimp only [runD2W] at hidx hdst ⊢
    set nw := nextWtW wt td bs
    set w := nw.1
    set refSteps := nw.2.1
    set bs1 := nw.2.2
    set word := packWord d0 d1 d2 (rem2 - d2)
    set rest := runD2W wt td d0 d1 rem2 (d2 + 1) n bs1
    have hidx1 : bs1.idx ≤ wt.length := le_trans (runD2_idx_leW wt td d0 d1 rem2 n (d2 + 1) bs1) hidx
    have hcRC := inner_sub hc 58 1 (by decide)
    let p1 := bRefChk.res.pc.eval s + ((pc + W (4 * 58)) - 0x1000#64)
    let u1 := bRefChk.res.st.toState s p1
    have hs1 : Steps im s 1 1 u1 := symRun_reloc bRefChk rfl hcRC s hpc trivial
    have hu1_mem : ∀ q, u1.getMem q = s.getMem q := mem_toState_nil rfl s p1
    have hu1_reg : ∀ r, u1.getReg r = s.getReg r := fun r => (show RegsPreserved [] s u1 from SymState.regsPreserved rfl s p1) r (by simp)
    have hchk : (s.getReg .x13).slt (s.getReg .x20) = decide (bs.avail < td.bits) := by
      rw [hx13, hx20]; exact slt_ofNat (by omega) (by omega)
    have hphase1 :
        ∃ u2, Steps im s refSteps refSteps u2 ∧ u2.pc = pc + W (4 * 62) ∧
          (∀ q, u2.getMem q = s.getMem q) ∧
          u2.getReg .x11 = W (src + off + 8 * bs1.idx) ∧
          u2.getReg .x12 = (if bs.avail < td.bits then W (wt.getD bs.idx 0) else bs.buf) ∧
          u2.getReg .x13 = W (if bs.avail < td.bits then 64 else bs.avail) ∧
          RegsPreserved [.x11, .x12, .x13] s u2 := by
      by_cases hlt : bs.avail < td.bits
      · have href : refSteps = 4 := by simp [refSteps, nw, nextWtW, hlt]
        have hbs1i : bs1.idx = bs.idx + 1 := by simp [bs1, nw, nextWtW, hlt]
        have hu1_pc : u1.pc = pc + W (4 * 59) := by
          simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bRefChk.res, E.eval, hchk, decide_eq_true hlt,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact rel_pc pc 58 1
        have hcRD := inner_sub hc 59 3 (by decide)
        have hidxlt : bs.idx < wt.length := by omega
        have hob : bRefDo.res.obligs u1 := by
          simp only [bRefDo.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_reg, hx11, BinOp.eval, BitVec.add_zero]
          apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
        let p2 := bRefDo.res.pc.eval u1 + ((pc + W (4 * 59)) - 0x1000#64)
        let u2 := bRefDo.res.st.toState u1 p2
        have hs2 : Steps im u1 3 3 u2 := symRun_reloc bRefDo rfl hcRD u1 hu1_pc hob
        have hu2_pc : u2.pc = pc + W (4 * 62) := by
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
        · have hru : RegsPreserved [.x11, .x12, .x13] u1 u2 := SymState.regsPreserved rfl u1 _
          exact fun r hr => (hru r hr).trans (hu1_reg r)
      · have href : refSteps = 1 := by simp [refSteps, nw, nextWtW, hlt]
        have hbs1i : bs1.idx = bs.idx := by simp [bs1, nw, nextWtW, hlt]
        have hu1_pc : u1.pc = pc + W (4 * 62) := by
          simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bRefChk.res, E.eval, hchk, decide_eq_false hlt,
            Bool.not_false, ↓reduceIte]
          exact rel_pc pc 58 4
        refine ⟨u1, by rw [href]; exact hs1, hu1_pc, hu1_mem, ?_, ?_, ?_, ?_⟩
        · rw [hu1_reg, hx11, hbs1i]
        · rw [if_neg hlt, hu1_reg, hx12 (by omega)]
        · rw [if_neg hlt, hu1_reg, hx13]
        · intro r _; exact hu1_reg r
    obtain ⟨u2, hsu2, hu2_pc, hu2_mem, hu2_x11, hu2_x12, hu2_x13, hu2_rp⟩ := hphase1
    have hcRW := inner_sub hc 62 5 (by decide)
    let p3 := bReadWt.res.pc.eval u2 + ((pc + W (4 * 62)) - 0x1000#64)
    let u3 := bReadWt.res.st.toState u2 p3
    have hs3 : Steps im u2 5 5 u3 := symRun_reloc bReadWt rfl hcRW u2 hu2_pc trivial
    have hu3_mem : ∀ q, u3.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u2 p3 q).trans (hu2_mem q)
    have hu2_x19 : u2.getReg .x19 = W td.bw := (hu2_rp .x19 (by decide)).trans hx19
    have hu2_x20 : u2.getReg .x20 = W td.bits := (hu2_rp .x20 (by decide)).trans hx20
    have hu2_x21 : u2.getReg .x21 = W (2 ^ td.bits - 1) := (hu2_rp .x21 (by decide)).trans hx21
    have hw_lt : w < 2 ^ 32 := by
      have : 2 ^ td.bits ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hbits8
      have hpos : 0 < 2 ^ td.bits := Nat.two_pow_pos _
      have hsub : 2 ^ td.bits - 1 + 1 = 2 ^ td.bits := Nat.sub_add_cancel (Nat.one_le_two_pow)
      simp only [w, nw, nextWtW]; split <;> dsimp
      · rw [hsub]; have := Nat.mod_lt (W (wt.getD bs.idx 0)).toNat hpos; omega
      · rw [hsub]; have := Nat.mod_lt bs.buf.toNat hpos; omega
    have hu3_x5 : u3.getReg .x5 = W w := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval, hu2_x12, hu2_x19, hu2_x21]
      rw [bv_and_mask _ td.bits hbits8]
      simp only [W, ← BitVec.ofNat_add]
      congr 1
      have hpos : 1 ≤ 2 ^ td.bits := Nat.one_le_two_pow
      simp only [w, nw, nextWtW]; split <;> dsimp <;> rw [Nat.sub_add_cancel hpos]
    have hu3_x12 : u3.getReg .x12 = bs1.buf := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval, hu2_x12, hu2_x20]
      rw [bv_ushiftRight_w _ td.bits (by omega)]
      simp only [bs1, nw, nextWtW]; split <;> rfl
    have hav1_ge : td.bits ≤ (if bs.avail < td.bits then 64 else bs.avail) := by split <;> omega
    have hav1_le : (if bs.avail < td.bits then 64 else bs.avail) ≤ 64 := by split <;> omega
    have hu3_x13 : u3.getReg .x13 = W bs1.avail := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval, hu2_x13, hu2_x20]
      have hbs1a : bs1.avail = (if bs.avail < td.bits then 64 else bs.avail) - td.bits := by
        simp only [bs1, nw, nextWtW]; split <;> rfl
      rw [hbs1a]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
      have : 2 ^ 64 - td.bits + (if bs.avail < td.bits then 64 else bs.avail) =
          ((if bs.avail < td.bits then 64 else bs.avail) - td.bits) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hu3_rp : RegsPreserved [.x5, .x12, .x13] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_rps : RegsPreserved [.x5, .x11, .x12, .x13] s u3 :=
      rp_sub (rp_trans hu2_rp hu3_rp) (by decide)
    have hbeq : ((u2.getReg .x12 &&& u2.getReg .x21) + u2.getReg .x19 == 0#64) = decide (w = 0) := by
      have h : (u2.getReg .x12 &&& u2.getReg .x21) + u2.getReg .x19 = W w := by
        simpa [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bReadWt.res, E.eval] using hu3_x5
      rw [h]
      by_cases hw0 : w = 0
      · rw [hw0]; decide
      · rw [decide_eq_false hw0, beq_eq_false_iff_ne]
        intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hw0 this
    have hphase3 :
        ∃ u4, Steps im u3 (4 * w) (4 * w) u4 ∧ u4.pc = pc + W (4 * 71) ∧
          Emitted s u4 dst (List.replicate w word) ∧
          u4.getReg .x9 = W (dst + 4 * w) ∧
          RegsPreserved [.x5, .x9] u3 u4 := by
      by_cases hw0 : w = 0
      · have hu3_pc : u3.pc = pc + W (4 * 71) := by
          simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bReadWt.res, E.eval, hbeq, decide_eq_true hw0, ↓reduceIte]
          exact rel_pc pc 62 9
        refine ⟨u3, by rw [hw0]; exact Steps.refl _, hu3_pc, ?_, ?_, fun _ _ => rfl⟩
        · rw [hw0]; exact (Emitted.nil s dst).congr hu3_mem
        · rw [hw0, Nat.mul_zero, Nat.add_zero]; exact (hu3_rps .x9 (by decide)).trans hx9
      · have hu3_pc : u3.pc = pc + W (4 * 67) := by
          simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bReadWt.res, E.eval, hbeq, decide_eq_false hw0,
            Bool.false_eq_true, ↓reduceIte]
          exact rel_pc pc 62 5
        have hdstw : dst + 4 * w ≤ MEMORY_BYTES := by
          simp only [List.length_append, List.length_replicate] at hdst; omega
        obtain ⟨u4, hsu4, hu4_pc, he4, hu4_x9, hu4_rp⟩ :=
          emit_run hc w dst word u3 (by omega) hw_lt hd hdstw hu3_pc hu3_x5
            ((hu3_rps .x9 (by decide)).trans hx9) ((hu3_rps .x30 (by decide)).trans hx30)
        refine ⟨u4, hsu4, hu4_pc, ?_, hu4_x9, hu4_rp⟩
        exact ⟨he4.1, ⟨fun i ha hi ho => (he4.2.slot i ha hi ho).trans (by simp [read, MachineState.getWord32, hu3_mem]),
          fun q hq => (he4.2.mem q hq).trans (hu3_mem q)⟩⟩
    obtain ⟨u4, hsu4, hu4_pc, he4, hu4_x9, hu4_rp⟩ := hphase3
    have hu4_rps : RegsPreserved [.x5, .x9, .x11, .x12, .x13] s u4 :=
      rp_sub (rp_trans hu3_rps hu4_rp) (by decide)
    have hcDN := inner_sub hc 71 3 (by decide)
    let p5 := bD2Next.res.pc.eval u4 + ((pc + W (4 * 71)) - 0x1000#64)
    let u5 := bD2Next.res.st.toState u4 p5
    have hs5 : Steps im u4 3 3 u5 := symRun_reloc bD2Next rfl hcDN u4 hu4_pc trivial
    have hu5_mem : ∀ q, u5.getMem q = u4.getMem q := mem_toState_nil rfl u4 p5
    have hu5_rp : RegsPreserved [.x25, .x30] u4 u5 := SymState.regsPreserved rfl u4 _
    have hu5_rps : RegsPreserved [.x5, .x9, .x11, .x12, .x13, .x25, .x30] s u5 :=
      rp_sub (rp_trans hu4_rps hu5_rp) (by decide)
    have hu4_x7 : u4.getReg .x7 = W (d2 + (n + 1) - 1) := (hu4_rps .x7 (by decide)).trans hx7
    have hu4_x25 : u4.getReg .x25 = W d2 := (hu4_rps .x25 (by decide)).trans hx25
    have hu5_x25 : u5.getReg .x25 = W (d2 + 1) := by
      simp only [u5, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2Next.res, E.eval, hu4_x25]
      exact add_small d2 1
    have hslt_d2 : (u4.getReg .x7).slt (u4.getReg .x25 + 1#64) = decide (n = 0) := by
      have h : u4.getReg .x25 + 1#64 = W (d2 + 1) := by
        simpa [u5, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2Next.res, E.eval] using hu5_x25
      rw [hu4_x7, h, slt_ofNat (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    have hstep1 : Steps im s (refSteps + 5 + 4 * w + 3) (refSteps + 5 + 4 * w + 3) u5 := by
      have h := ((hsu2.trans hs3).trans hsu4).trans hs5
      simpa [Nat.add_assoc] using h
    have hu5_x11 : u5.getReg .x11 = W (src + off + 8 * bs1.idx) :=
      (hu5_rp .x11 (by decide)).trans ((hu4_rp .x11 (by decide)).trans ((hu3_rp .x11 (by decide)).trans hu2_x11))
    have hu5_x12 : u5.getReg .x12 = bs1.buf :=
      (hu5_rp .x12 (by decide)).trans ((hu4_rp .x12 (by decide)).trans hu3_x12)
    have hu5_x13 : u5.getReg .x13 = W bs1.avail :=
      (hu5_rp .x13 (by decide)).trans ((hu4_rp .x13 (by decide)).trans hu3_x13)
    have hu5_x9 : u5.getReg .x9 = W (dst + 4 * w) := (hu5_rp .x9 (by decide)).trans hu4_x9
    cases n with
    | zero =>
      have hu5_pc : u5.pc = pc + W (4 * 74) := by
        simp only [u5, p5, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2Next.res, E.eval, hslt_d2, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 71 3
      refine ⟨u5, by simpa [rest, runD2W] using hstep1, hu5_pc, ?_, ?_, hu5_x11, fun _ => hu5_x12, hu5_x13, hu5_rps⟩
      · simpa [rest, runD2W] using he4.congr hu5_mem
      · simpa [rest, runD2W] using hu5_x9
    | succ n' =>
      have hu5_pc : u5.pc = pc + W (4 * 58) := by
        simp only [u5, p5, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2Next.res, E.eval, hslt_d2,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        have h := rel_pc_sub pc 71 2 15 (by decide)
        simpa [W] using h
      have hu5_x30 : u5.getReg .x30 = (packWord d0 d1 (d2 + 1) (rem2 - (d2 + 1))).zeroExtend 64 := by
        simp only [u5, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2Next.res, E.eval,
          (hu4_rps .x30 (by decide)).trans hx30, (hu4_rps .x31 (by decide)).trans hx31]
        rw [show rem2 - (d2 + 1) = rem2 - d2 - 1 by omega]
        exact packWord_step (d2 := d2) (d3 := rem2 - d2) hd0 hd1 (by omega) (by omega) (by omega)
      have hdst1 : dst + 4 * w + 4 * rest.1.length ≤ 0xfff7b0 := by
        simp only [List.length_append, List.length_replicate] at hdst; omega
      have hwt5 : DataAt (wordsLE wt) (src + off) u5 :=
        (he4.congr hu5_mem).keep_data hwt (by simp; omega) (by rw [wordsLE_length]; omega)
      have hbs1av : bs1.avail ≤ 64 := nextWt_avail_leW wt td bs hav
      obtain ⟨t, ht, htp, hte, htx9, htx11, htx12, htx13, htrp⟩ :=
        ih d0 d1 rem2 (d2 + 1) (dst + 4 * w) bs1 u5 (by omega) hd0 hd1 hrem (by omega) hbs1av
          (by omega) hidx hdst1 hwt5 hu5_pc
          (by rw [(hu5_rps .x7 (by decide)).trans hx7]; exact W_congr (by omega))
          hu5_x9 hu5_x11 (fun _ => hu5_x12) hu5_x13
          ((hu5_rps .x19 (by decide)).trans hx19)
          ((hu5_rps .x20 (by decide)).trans hx20)
          ((hu5_rps .x21 (by decide)).trans hx21)
          hu5_x25 hu5_x30 ((hu5_rps .x31 (by decide)).trans hx31)
      have he_all : Emitted s t dst (List.replicate w word ++ rest.1) :=
        (he4.congr hu5_mem).append (by simpa [List.length_replicate] using hte) hd (by simp; omega)
      change t.getReg .x9 = W (dst + 4 * w + 4 * rest.1.length) at htx9
      refine ⟨t, hstep1.trans ht, htp, he_all, ?_, htx11, htx12, htx13,
        rp_sub (rp_trans hu5_rps htrp) (by decide)⟩
      · rw [htx9, List.length_append, List.length_replicate]; exact W_congr (by omega)
private theorem d1_run (wt : List Nat) (off : Nat) (hw : wt.length ≤ 38) (ho : off ≤ 48) (oa : off % 8 = 0) {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 38)) (sl 38 40))
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    {td : TabDesc} (hvd : ValidDesc td) :
    ∀ (n d0 rem1 d1 dst : Nat) (bs : BitSt) (s : MachineState),
      1 ≤ n → d0 < 256 → rem1 < 256 → d1 + n - 1 ≤ rem1 →
      bs.avail ≤ 64 → dst % 4 = 0 →
      (runD1W wt td d0 rem1 d1 n bs).2.2.idx ≤ wt.length →
      dst + 4 * (runD1W wt td d0 rem1 d1 n bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE wt) (src + off) s →
      s.pc = pc + W (4 * 43) →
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
      s.getReg .x27 = W (d1 + n - 1) →
      s.getReg .x28 = W rem1 →
      s.getReg .x31 = 0xffffffffff010000#64 →
      let res := runD1W wt td d0 rem1 d1 n bs
      ∃ t, Steps im s res.2.1 res.2.1 t ∧ t.pc = pc + W (4 * 76) ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + off + 8 * res.2.2.idx) ∧
        (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
        t.getReg .x13 = W res.2.2.avail ∧
        RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x24, .x25, .x29, .x30] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hvd' := hvd
  obtain ⟨_, _, hc2, hc3, _, _, _, _, _⟩ := hvd
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro d0 rem1 d1 dst bs s _ hd0 hrem hd1le hav hd hidx hdst hwt
      hpc hx9 hx11 hx12 hx13 hx16 hx17 hx19 hx20 hx21 hx23 hx24 hx27 hx28 hx31
    dsimp only [runD1W] at hidx hdst ⊢
    set rem2 := rem1 - d1
    set d2lo := rem2 - td.c3
    set d2hi := min td.c2 rem2
    set loCost := if td.c3 ≤ rem2 then 3 else 4
    set hiCost := if td.c2 < rem2 then 2 else 3
    have hpre :
        ∃ u2, Steps im s (loCost + hiCost + 1) (loCost + hiCost + 1) u2 ∧
          u2.pc = (if d2hi < d2lo then pc + W (4 * 74) else pc + W (4 * 51)) ∧
          (∀ q, u2.getMem q = s.getMem q) ∧
          u2.getReg .x29 = W rem2 ∧ u2.getReg .x25 = W d2lo ∧ u2.getReg .x7 = W d2hi ∧
          RegsPreserved [.x7, .x25, .x29] s u2 := by
      have hc2A := inner_sub hc 43 3 (by decide)
      let p1 := bD2A.res.pc.eval s + ((pc + W (4 * 43)) - 0x1000#64)
      let u1 := bD2A.res.st.toState s p1
      have hs1 : Steps im s 3 3 u1 := symRun_reloc bD2A rfl hc2A s hpc trivial
      have hu1_x29 : u1.getReg .x29 = W rem2 := by
        simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2A.res, E.eval, hx28, hx24]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega)]
        have : 2 ^ 64 - d1 + rem1 = (rem1 - d1) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hrem2_sub : s.getReg .x28 - s.getReg .x24 = W rem2 := by
        simpa [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2A.res, E.eval] using hu1_x29
      have hslt_lo : (s.getReg .x28 - s.getReg .x24 - s.getReg .x17).slt 0#64 = decide (rem2 < td.c3) := by
        rw [hrem2_sub, hx17]; exact slt_sub_zero (by omega) (by omega)
      have hu1_rp : RegsPreserved [.x25, .x29] s u1 := SymState.regsPreserved rfl s _
      have hmid : ∃ um, Steps im s (loCost + 2) (loCost + 2) um ∧
          um.pc = (if td.c2 < rem2 then pc + W (4 * 50) else pc + W (4 * 49)) ∧
          (∀ q, um.getMem q = s.getMem q) ∧
          um.getReg .x29 = W rem2 ∧ um.getReg .x25 = W d2lo ∧ um.getReg .x7 = W td.c2 ∧
          RegsPreserved [.x7, .x25, .x29] s um := by
        by_cases hle : td.c3 ≤ rem2
        · have hlo : loCost = 3 := if_pos hle
          have hu1_pc : u1.pc = pc + W (4 * 47) := by
            simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2A.res, E.eval, hslt_lo,
              decide_eq_false (by omega : ¬(rem2 < td.c3)), Bool.not_false, ↓reduceIte]
            exact rel_pc pc 43 4
          have hu1_x25 : u1.getReg .x25 = W d2lo := by
            simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2A.res, E.eval, hrem2_sub, hx17]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
                bv_ofNat_toNat_of_lt (by omega)]
            have : 2 ^ 64 - td.c3 + rem2 = (rem2 - td.c3) + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hc2C := inner_sub hc 47 2 (by decide)
          let pm := bD2C.res.pc.eval u1 + ((pc + W (4 * 47)) - 0x1000#64)
          let um := bD2C.res.st.toState u1 pm
          have hsm : Steps im u1 2 2 um := symRun_reloc bD2C rfl hc2C u1 hu1_pc trivial
          have hslt_hi : (u1.getReg .x16).slt (u1.getReg .x29) = decide (td.c2 < rem2) := by
            rw [(hu1_rp .x16 (by decide)).trans hx16, hu1_x29]; exact slt_ofNat (by omega) (by omega)
          have hum_pc : um.pc = if td.c2 < rem2 then pc + W (4 * 50) else pc + W (4 * 49) := by
            simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2C.res, E.eval, hslt_hi]
            by_cases hlt : td.c2 < rem2
            · rw [if_pos hlt, decide_eq_true hlt]; simp only [↓reduceIte]; exact rel_pc pc 47 3
            · rw [if_neg hlt, decide_eq_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 47 2
          have hum_rp : RegsPreserved [.x7] u1 um := SymState.regsPreserved rfl u1 _
          refine ⟨um, by rw [hlo]; exact hs1.trans hsm, hum_pc, fun q => (mem_toState_nil rfl u1 pm q).trans (mem_toState_nil rfl s p1 q),
            (hum_rp .x29 (by decide)).trans hu1_x29, (hum_rp .x25 (by decide)).trans hu1_x25,
            by simp only [um, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2C.res, E.eval, (hu1_rp .x16 (by decide)).trans hx16, BitVec.add_zero],
            rp_sub (rp_trans hu1_rp hum_rp) (by decide)⟩
        · have hlo : loCost = 4 := if_neg hle
          have hd2lo0 : d2lo = 0 := by omega
          have hu1_pc : u1.pc = pc + W (4 * 46) := by
            simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2A.res, E.eval, hslt_lo,
              decide_eq_true (by omega : rem2 < td.c3), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact rel_pc pc 43 3
          have hc2B := inner_sub hc 46 3 (by decide)
          let pm := bD2B.res.pc.eval u1 + ((pc + W (4 * 46)) - 0x1000#64)
          let um := bD2B.res.st.toState u1 pm
          have hsm : Steps im u1 3 3 um := symRun_reloc bD2B rfl hc2B u1 hu1_pc trivial
          have hslt_hi : (u1.getReg .x16).slt (u1.getReg .x29) = decide (td.c2 < rem2) := by
            rw [(hu1_rp .x16 (by decide)).trans hx16, hu1_x29]; exact slt_ofNat (by omega) (by omega)
          have hum_pc : um.pc = if td.c2 < rem2 then pc + W (4 * 50) else pc + W (4 * 49) := by
            simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2B.res, E.eval, hslt_hi]
            by_cases hlt : td.c2 < rem2
            · rw [if_pos hlt, decide_eq_true hlt]; simp only [↓reduceIte]; exact rel_pc pc 46 4
            · rw [if_neg hlt, decide_eq_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 46 3
          have hum_rp : RegsPreserved [.x7, .x25] u1 um := SymState.regsPreserved rfl u1 _
          refine ⟨um, by rw [hlo]; exact hs1.trans hsm, hum_pc, fun q => (mem_toState_nil rfl u1 pm q).trans (mem_toState_nil rfl s p1 q),
            (hum_rp .x29 (by decide)).trans hu1_x29,
            by rw [hd2lo0]; simp only [um, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2B.res, E.eval, W],
            by simp only [um, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2B.res, E.eval, (hu1_rp .x16 (by decide)).trans hx16, BitVec.add_zero],
            rp_sub (rp_trans hu1_rp hum_rp) (by decide)⟩
      obtain ⟨um, hsum, hum_pc, hum_mem, hum_x29, hum_x25, hum_x7, hum_rp⟩ := hmid
      by_cases hhi : td.c2 < rem2
      · have hhc : hiCost = 2 := if_pos hhi
        have hd2hi : d2hi = td.c2 := Nat.min_eq_left (by omega)
        rw [if_pos hhi] at hum_pc
        have hc2E := inner_sub hc 50 1 (by decide)
        let p2 := bD2E.res.pc.eval um + ((pc + W (4 * 50)) - 0x1000#64)
        let u2 := bD2E.res.st.toState um p2
        have hs2 : Steps im um 1 1 u2 := symRun_reloc bD2E rfl hc2E um hum_pc trivial
        have hu2_reg : ∀ r, u2.getReg r = um.getReg r := fun r => (show RegsPreserved [] um u2 from SymState.regsPreserved rfl um p2) r (by simp)
        have hslt_e : (um.getReg .x7).slt (um.getReg .x25) = decide (d2hi < d2lo) := by
          rw [hum_x7, hum_x25, hd2hi]; exact slt_ofNat (by omega) (by omega)
        have hu2_pc : u2.pc = if d2hi < d2lo then pc + W (4 * 74) else pc + W (4 * 51) := by
          simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2E.res, E.eval, hslt_e]
          by_cases hlt : d2hi < d2lo
          · rw [if_pos hlt, decide_eq_true hlt]; simp only [↓reduceIte]; exact rel_pc pc 50 24
          · rw [if_neg hlt, decide_eq_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 50 1
        refine ⟨u2, by rw [hhc]; exact hsum.trans hs2, hu2_pc, fun q => (mem_toState_nil rfl um p2 q).trans (hum_mem q),
          (hu2_reg .x29).trans hum_x29, (hu2_reg .x25).trans hum_x25,
          by rw [hu2_reg, hum_x7, hd2hi], fun r hr => (hu2_reg r).trans (hum_rp r hr)⟩
      · have hhc : hiCost = 3 := if_neg hhi
        have hd2hi : d2hi = rem2 := Nat.min_eq_right (by omega)
        rw [if_neg hhi] at hum_pc
        have hc2D := inner_sub hc 49 2 (by decide)
        let p2 := bD2D.res.pc.eval um + ((pc + W (4 * 49)) - 0x1000#64)
        let u2 := bD2D.res.st.toState um p2
        have hs2 : Steps im um 2 2 u2 := symRun_reloc bD2D rfl hc2D um hum_pc trivial
        have hslt_e : (um.getReg .x29).slt (um.getReg .x25) = decide (d2hi < d2lo) := by
          rw [hum_x29, hum_x25, hd2hi]; exact slt_ofNat (by omega) (by omega)
        have hu2_pc : u2.pc = if d2hi < d2lo then pc + W (4 * 74) else pc + W (4 * 51) := by
          simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2D.res, E.eval, hslt_e]
          by_cases hlt : d2hi < d2lo
          · rw [if_pos hlt, decide_eq_true hlt]; simp only [↓reduceIte]; exact rel_pc pc 49 25
          · rw [if_neg hlt, decide_eq_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 49 2
        have hu2_rp : RegsPreserved [.x7] um u2 := SymState.regsPreserved rfl um _
        have hstep_eq : loCost + 2 + 2 = loCost + hiCost + 1 := by omega
        refine ⟨u2, by rw [← hstep_eq]; exact hsum.trans hs2, hu2_pc, fun q => (mem_toState_nil rfl um p2 q).trans (hum_mem q),
          (hu2_rp .x29 (by decide)).trans hum_x29, (hu2_rp .x25 (by decide)).trans hum_x25,
          by simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2D.res, E.eval, hum_x29, BitVec.add_zero, hd2hi],
          rp_sub (rp_trans hum_rp hu2_rp) (by decide)⟩
    obtain ⟨u2, hsu2, hu2_pc, hu2_mem, hu2_x29, hu2_x25, hu2_x7, hu2_rp⟩ := hpre
    set d2Res := if d2hi < d2lo then ([], 1, bs) else
      let r := runD2W wt td d0 d1 rem2 d2lo (d2hi + 1 - d2lo) bs; (r.1, 8 + r.2.1, r.2.2)
    set d2Out := d2Res.1
    set d2Steps := d2Res.2.1
    set bs1 := d2Res.2.2
    have hbody :
        ∃ u3, Steps im s (loCost + hiCost + d2Steps) (loCost + hiCost + d2Steps) u3 ∧
          u3.pc = pc + W (4 * 74) ∧ Emitted s u3 dst d2Out ∧
          u3.getReg .x9 = W (dst + 4 * d2Out.length) ∧
          u3.getReg .x11 = W (src + off + 8 * bs1.idx) ∧
          (bs1.avail ≠ 0 → u3.getReg .x12 = bs1.buf) ∧ u3.getReg .x13 = W bs1.avail ∧
          RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x25, .x29, .x30] s u3 := by
      by_cases hlt : d2hi < d2lo
      · rw [if_pos hlt] at hu2_pc
        have hr : d2Out = [] ∧ d2Steps = 1 ∧ bs1 = bs := by simp [d2Out, d2Steps, bs1, d2Res, hlt]
        obtain ⟨ho, hs, hb⟩ := hr
        rw [ho, hs, hb]
        refine ⟨u2, hsu2, hu2_pc, (Emitted.nil s dst).congr hu2_mem, ?_, ?_, ?_, ?_,
          rp_sub hu2_rp (by decide)⟩
        · simpa using (hu2_rp .x9 (by decide)).trans hx9
        · exact (hu2_rp .x11 (by decide)).trans hx11
        · exact fun h => (hu2_rp .x12 (by decide)).trans (hx12 h)
        · exact (hu2_rp .x13 (by decide)).trans hx13
      · rw [if_neg hlt] at hu2_pc
        set r2 := runD2W wt td d0 d1 rem2 d2lo (d2hi + 1 - d2lo) bs
        have hr : d2Out = r2.1 ∧ d2Steps = 8 + r2.2.1 ∧ bs1 = r2.2.2 := by
          simp [d2Out, d2Steps, bs1, d2Res, r2, hlt]
        obtain ⟨hd2o, hs, hb⟩ := hr
        have hcW := inner_sub hc 51 7 (by decide)
        let pw := bD2Word.res.pc.eval u2 + ((pc + W (4 * 51)) - 0x1000#64)
        let uw := bD2Word.res.st.toState u2 pw
        have hsw : Steps im u2 7 7 uw := symRun_reloc bD2Word rfl hcW u2 hu2_pc trivial
        have huw_pc : uw.pc = pc + W (4 * 58) := by
          simp only [uw, pw, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD2Word.res, E.eval]
          exact rel_pc pc 51 7
        have huw_rp : RegsPreserved [.x5, .x30] u2 uw := SymState.regsPreserved rfl u2 _
        have huw_rps : RegsPreserved [.x5, .x7, .x25, .x29, .x30] s uw :=
          rp_sub (rp_trans hu2_rp huw_rp) (by decide)
        have huw_x30 : uw.getReg .x30 = (packWord d0 d1 d2lo (rem2 - d2lo)).zeroExtend 64 := by
          simp only [uw, SymState.toState_getReg, RegFile.get, BinOp.eval, bD2Word.res, E.eval,
            (hu2_rp .x23 (by decide)).trans hx23, (hu2_rp .x24 (by decide)).trans hx24, hu2_x25, hu2_x29]
          have hsh8 : (W d1 <<< ((8#64 : Word).toNat % 64)) = W d1 <<< 8 := rfl
          have hsh16 : (W d2lo <<< ((16#64 : Word).toNat % 64)) = W d2lo <<< 16 := rfl
          have hsh24 : ((W rem2 - W d2lo) <<< ((24#64 : Word).toNat % 64)) = (W rem2 - W d2lo) <<< 24 := rfl
          rw [hsh8, hsh16, hsh24]
          exact packWord_init hd0 (by omega) (by omega) (by omega)
        have hidx2 : r2.2.2.idx ≤ wt.length := by
          have h1 := runD1_idx_leW wt td d0 rem1 n (d1 + 1) r2.2.2
          rw [hb] at hidx; exact le_trans h1 hidx
        have hdst2 : dst + 4 * r2.1.length ≤ 0xfff7b0 := by
          rw [hd2o, List.length_append] at hdst; omega
        have huw_mem : ∀ q, uw.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u2 pw q).trans (hu2_mem q)
        have hwt_uw : DataAt (wordsLE wt) (src + off) uw := by
          apply DpBoot.keep_data hwt (fun q _ _ => huw_mem q) (by rw [wordsLE_length]; omega)
        obtain ⟨u3, hsu3, hu3_pc, he3, hu3_x9, hu3_x11, hu3_x12, hu3_x13, hu3_rp⟩ :=
          d2_run wt off hw ho oa hc hsrc_al hsrc_lo hsrc_hi hvd' (d2hi + 1 - d2lo) d0 d1 rem2 d2lo dst bs uw
            (by omega) hd0 (by omega) (by omega) (by omega) hav hd hidx2 hdst2 hwt_uw huw_pc
            (by rw [(huw_rp .x7 (by decide)).trans hu2_x7]; exact W_congr (by omega))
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
        have htot : Steps im s (loCost + hiCost + (8 + r2.2.1)) (loCost + hiCost + (8 + r2.2.1)) u3 := by
          have h := (hsu2.trans hsw).trans hsu3
          rw [show loCost + hiCost + 1 + 7 + r2.2.1 = loCost + hiCost + (8 + r2.2.1) by omega] at h
          exact h
        rw [hd2o, hs, hb]
        refine ⟨u3, htot, hu3_pc, ?_, hu3_x9, hu3_x11, hu3_x12, hu3_x13,
          rp_sub (rp_trans huw_rps hu3_rp) (by decide)⟩
        exact ⟨he3.1, ⟨fun i ha hi ho => (he3.2.slot i ha hi ho).trans (by simp [read, MachineState.getWord32, huw_mem]),
          fun q hq => (he3.2.mem q hq).trans (huw_mem q)⟩⟩
    obtain ⟨u3, hsu3, hu3_pc, he3, hu3_x9, hu3_x11, hu3_x12, hu3_x13, hu3_rp⟩ := hbody
    have hc1N := inner_sub hc 74 2 (by decide)
    let p4 := bD1Next.res.pc.eval u3 + ((pc + W (4 * 74)) - 0x1000#64)
    let u4 := bD1Next.res.st.toState u3 p4
    have hs4 : Steps im u3 2 2 u4 := symRun_reloc bD1Next rfl hc1N u3 hu3_pc trivial
    have hu4_mem : ∀ q, u4.getMem q = u3.getMem q := mem_toState_nil rfl u3 p4
    have hu4_rp : RegsPreserved [.x24] u3 u4 := SymState.regsPreserved rfl u3 _
    have hu4_rps : RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x24, .x25, .x29, .x30] s u4 :=
      rp_sub (rp_trans hu3_rp hu4_rp) (by decide)
    have hu3_x24 : u3.getReg .x24 = W d1 := (hu3_rp .x24 (by decide)).trans hx24
    have hu3_x27 : u3.getReg .x27 = W (d1 + (n + 1) - 1) := (hu3_rp .x27 (by decide)).trans hx27
    have hu4_x24 : u4.getReg .x24 = W (d1 + 1) := by
      simp only [u4, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1Next.res, E.eval, hu3_x24]
      exact add_small d1 1
    have hslt_d1 : (u3.getReg .x27).slt (u3.getReg .x24 + 1#64) = decide (n = 0) := by
      have h : u3.getReg .x24 + 1#64 = W (d1 + 1) := by
        simpa [u4, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1Next.res, E.eval] using hu4_x24
      rw [hu3_x27, h, slt_ofNat (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    have hu4_x9 : u4.getReg .x9 = W (dst + 4 * d2Out.length) := (hu4_rp .x9 (by decide)).trans hu3_x9
    have hu4_x11 : u4.getReg .x11 = W (src + off + 8 * bs1.idx) := (hu4_rp .x11 (by decide)).trans hu3_x11
    have hu4_x12 : bs1.avail ≠ 0 → u4.getReg .x12 = bs1.buf := fun h => (hu4_rp .x12 (by decide)).trans (hu3_x12 h)
    have hu4_x13 : u4.getReg .x13 = W bs1.avail := (hu4_rp .x13 (by decide)).trans hu3_x13
    cases n with
    | zero =>
      have hu4_pc : u4.pc = pc + W (4 * 76) := by
        simp only [u4, p4, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD1Next.res, E.eval, hslt_d1, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 74 2
      refine ⟨u4, by simpa [runD1W, d2Out, d2Steps, bs1, d2Res, loCost, hiCost] using hsu3.trans hs4,
        hu4_pc, by simpa [runD1W, d2Out, d2Res] using he3.congr hu4_mem,
        by simpa [runD1W, d2Out, d2Res] using hu4_x9,
        hu4_x11, hu4_x12, hu4_x13, hu4_rps⟩
    | succ n' =>
      have hu4_pc : u4.pc = pc + W (4 * 43) := by
        simp only [u4, p4, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD1Next.res, E.eval, hslt_d1,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        have h := rel_pc_sub pc 74 1 32 (by decide)
        simpa [W] using h
      have hbs1av : bs1.avail ≤ 64 := by
        simp only [bs1, d2Res]; split
        · exact hav
        · exact runD2_avail_leW wt td d0 d1 rem2 _ _ bs hav
      have hdst1 : dst + 4 * d2Out.length + 4 * (runD1W wt td d0 rem1 (d1 + 1) (n' + 1) bs1).1.length ≤ 0xfff7b0 := by
        have h := hdst; simp only [List.length_append] at h; omega
      have hwt4 : DataAt (wordsLE wt) (src + off) u4 :=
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
          (by rw [(hu4_rps .x27 (by decide)).trans hx27]; exact W_congr (by omega))
          ((hu4_rps .x28 (by decide)).trans hx28)
          ((hu4_rps .x31 (by decide)).trans hx31)
      have he_all : Emitted s t dst (d2Out ++ (runD1W wt td d0 rem1 (d1 + 1) (n' + 1) bs1).1) :=
        (he3.congr hu4_mem).append hte hd (by omega)
      refine ⟨t, by simpa [Nat.add_assoc] using (hsu3.trans hs4).trans ht, htp, he_all, ?_,
        htx11, htx12, htx13,
        rp_sub (rp_trans hu4_rps htrp) (by decide)⟩
      · rw [htx9, List.length_append]; exact W_congr (by omega)
private theorem d0_run (wt : List Nat) (off : Nat) (hw : wt.length ≤ 38) (ho : off ≤ 48) (oa : off % 8 = 0) {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 38)) (sl 38 40))
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    {td : TabDesc} (hvd : ValidDesc td) :
    ∀ (n d0 dst : Nat) (bs : BitSt) (s : MachineState),
      1 ≤ n → d0 + n - 1 ≤ td.E →
      bs.avail ≤ 64 → dst % 4 = 0 →
      (runD0W wt td d0 n bs).2.2.idx ≤ wt.length →
      dst + 4 * (runD0W wt td d0 n bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE wt) (src + off) s →
      s.pc = pc + W (4 * 38) →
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
      let res := runD0W wt td d0 n bs
      ∃ t, Steps im s res.2.1 res.2.1 t ∧ t.pc = pc + W (4 * 78) ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + off + 8 * res.2.2.idx) ∧
        (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
        t.getReg .x13 = W res.2.2.avail ∧
        RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x23, .x24, .x25, .x27, .x28, .x29, .x30] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hvd' := hvd
  obtain ⟨_, hc1, _, _, hE, _, _, _, _⟩ := hvd
  intro n
  induction n with
  | zero => intro _ _ _ _ hn; omega
  | succ n ih =>
    intro d0 dst bs s _ hd0le hav hd hidx hdst hwt
      hpc hx9 hx11 hx12 hx13 hx15 hx16 hx17 hx18 hx19 hx20 hx21 hx23 hx26 hx31
    dsimp only [runD0W] at hidx hdst ⊢
    set rem1 := td.E - d0
    set d1max := min td.c1 rem1
    set initCost := if td.c1 < rem1 then 4 else 5
    have hpre :
        ∃ u1, Steps im s initCost initCost u1 ∧ u1.pc = pc + W (4 * 43) ∧
          (∀ q, u1.getMem q = s.getMem q) ∧
          u1.getReg .x28 = W rem1 ∧ u1.getReg .x27 = W d1max ∧ u1.getReg .x24 = W 0 ∧
          RegsPreserved [.x24, .x27, .x28] s u1 := by
      have hc1A := inner_sub hc 38 3 (by decide)
      let pa := bD1A.res.pc.eval s + ((pc + W (4 * 38)) - 0x1000#64)
      let ua := bD1A.res.st.toState s pa
      have hsa : Steps im s 3 3 ua := symRun_reloc bD1A rfl hc1A s hpc trivial
      have hua_x28 : ua.getReg .x28 = W rem1 := by
        simp only [ua, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1A.res, E.eval, hx18, hx23]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega)]
        have : 2 ^ 64 - d0 + td.E = (td.E - d0) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsub : s.getReg .x18 - s.getReg .x23 = W rem1 := by
        simpa [ua, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1A.res, E.eval] using hua_x28
      have hslt : (s.getReg .x15).slt (s.getReg .x18 - s.getReg .x23) = decide (td.c1 < rem1) := by
        rw [hx15, hsub]; exact slt_ofNat (by omega) (by omega)
      have hua_rp : RegsPreserved [.x27, .x28] s ua := SymState.regsPreserved rfl s _
      by_cases hlt : td.c1 < rem1
      · have hic : initCost = 4 := if_pos hlt
        have hd1m : d1max = td.c1 := Nat.min_eq_left (by omega)
        have hua_pc : ua.pc = pc + W (4 * 42) := by
          simp only [ua, pa, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD1A.res, E.eval, hslt, decide_eq_true hlt, ↓reduceIte]
          exact rel_pc pc 38 4
        have hc1C := inner_sub hc 42 1 (by decide)
        let p1 := bD1C.res.pc.eval ua + ((pc + W (4 * 42)) - 0x1000#64)
        let u1 := bD1C.res.st.toState ua p1
        have hs1 : Steps im ua 1 1 u1 := symRun_reloc bD1C rfl hc1C ua hua_pc trivial
        have hu1_pc : u1.pc = pc + W (4 * 43) := by
          simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD1C.res, E.eval]; exact rel_pc pc 42 1
        have hu1_rp : RegsPreserved [.x24] ua u1 := SymState.regsPreserved rfl ua _
        refine ⟨u1, by rw [hic]; exact hsa.trans hs1, hu1_pc, fun q => (mem_toState_nil rfl ua p1 q).trans (mem_toState_nil rfl s pa q),
          (hu1_rp .x28 (by decide)).trans hua_x28,
          by rw [hu1_rp .x27 (by decide), hd1m]; simp only [ua, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1A.res, E.eval, hx15, BitVec.add_zero],
          by simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1C.res, E.eval, W],
          rp_sub (rp_trans hua_rp hu1_rp) (by decide)⟩
      · have hic : initCost = 5 := if_neg hlt
        have hd1m : d1max = rem1 := Nat.min_eq_right (by omega)
        have hua_pc : ua.pc = pc + W (4 * 41) := by
          simp only [ua, pa, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD1A.res, E.eval, hslt, decide_eq_false hlt,
            Bool.false_eq_true, ↓reduceIte]
          exact rel_pc pc 38 3
        have hc1B := inner_sub hc 41 2 (by decide)
        let p1 := bD1B.res.pc.eval ua + ((pc + W (4 * 41)) - 0x1000#64)
        let u1 := bD1B.res.st.toState ua p1
        have hs1 : Steps im ua 2 2 u1 := symRun_reloc bD1B rfl hc1B ua hua_pc trivial
        have hu1_pc : u1.pc = pc + W (4 * 43) := by
          simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD1B.res, E.eval]; exact rel_pc pc 41 2
        have hu1_rp : RegsPreserved [.x24, .x27] ua u1 := SymState.regsPreserved rfl ua _
        refine ⟨u1, by rw [hic]; exact hsa.trans hs1, hu1_pc, fun q => (mem_toState_nil rfl ua p1 q).trans (mem_toState_nil rfl s pa q),
          (hu1_rp .x28 (by decide)).trans hua_x28,
          by rw [hd1m]; simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1B.res, E.eval, hua_x28, BitVec.add_zero],
          by simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bD1B.res, E.eval, W],
          rp_sub (rp_trans hua_rp hu1_rp) (by decide)⟩
    obtain ⟨u1, hsu1, hu1_pc, hu1_mem, hu1_x28, hu1_x27, hu1_x24, hu1_rp⟩ := hpre
    set r1 := runD1W wt td d0 rem1 0 (d1max + 1) bs
    have hidx1 : r1.2.2.idx ≤ wt.length := le_trans (runD0_idx_leW wt td n (d0 + 1) r1.2.2) hidx
    have hdst1 : dst + 4 * r1.1.length ≤ 0xfff7b0 := by simp only [List.length_append] at hdst; omega
    have hwt1 : DataAt (wordsLE wt) (src + off) u1 :=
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
        hu1_x24 (by simpa using hu1_x27) hu1_x28
        ((hu1_rp .x31 (by decide)).trans hx31)
    have hu2_rps : RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x24, .x25, .x27, .x28, .x29, .x30] s u2 :=
      rp_sub (rp_trans hu1_rp hu2_rp) (by decide)
    have he2s : Emitted s u2 dst r1.1 :=
      ⟨he2.1, ⟨fun i ha hi ho => (he2.2.slot i ha hi ho).trans (by simp [read, MachineState.getWord32, hu1_mem]),
        fun q hq => (he2.2.mem q hq).trans (hu1_mem q)⟩⟩
    have hc0N := inner_sub hc 76 2 (by decide)
    let p3 := bD0Next.res.pc.eval u2 + ((pc + W (4 * 76)) - 0x1000#64)
    let u3 := bD0Next.res.st.toState u2 p3
    have hs3 : Steps im u2 2 2 u3 := symRun_reloc bD0Next rfl hc0N u2 hu2_pc trivial
    have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := mem_toState_nil rfl u2 p3
    have hu3_rp : RegsPreserved [.x23] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_rps : RegsPreserved [.x5, .x7, .x9, .x11, .x12, .x13, .x23, .x24, .x25, .x27, .x28, .x29, .x30] s u3 :=
      rp_sub (rp_trans hu2_rps hu3_rp) (by decide)
    have hu2_x23 : u2.getReg .x23 = W d0 := (hu2_rps .x23 (by decide)).trans hx23
    have hu2_x26 : u2.getReg .x26 = W (d0 + (n + 1) - 1) := (hu2_rps .x26 (by decide)).trans hx26
    have hu3_x23 : u3.getReg .x23 = W (d0 + 1) := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bD0Next.res, E.eval, hu2_x23]
      exact add_small d0 1
    have hslt_d0 : (u2.getReg .x26).slt (u2.getReg .x23 + 1#64) = decide (n = 0) := by
      have h : u2.getReg .x23 + 1#64 = W (d0 + 1) := by
        simpa [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bD0Next.res, E.eval] using hu3_x23
      rw [hu2_x26, h, slt_ofNat (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    have hu3_x9 : u3.getReg .x9 = W (dst + 4 * r1.1.length) := (hu3_rp .x9 (by decide)).trans hu2_x9
    have hu3_x11 : u3.getReg .x11 = W (src + off + 8 * r1.2.2.idx) := (hu3_rp .x11 (by decide)).trans hu2_x11
    have hu3_x12 : r1.2.2.avail ≠ 0 → u3.getReg .x12 = r1.2.2.buf := fun h => (hu3_rp .x12 (by decide)).trans (hu2_x12 h)
    have hu3_x13 : u3.getReg .x13 = W r1.2.2.avail := (hu3_rp .x13 (by decide)).trans hu2_x13
    cases n with
    | zero =>
      have hu3_pc : u3.pc = pc + W (4 * 78) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD0Next.res, E.eval, hslt_d0, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 76 2
      refine ⟨u3, by simpa [runD0W, r1, initCost] using (hsu1.trans hsu2).trans hs3, hu3_pc,
        by simpa [runD0W, r1] using he2s.congr hu3_mem,
        by simpa [runD0W, r1] using hu3_x9, hu3_x11, hu3_x12, hu3_x13, hu3_rps⟩
    | succ n' =>
      have hu3_pc : u3.pc = pc + W (4 * 38) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD0Next.res, E.eval, hslt_d0,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        have h := rel_pc_sub pc 76 1 39 (by decide)
        simpa [W] using h
      have hdst2 : dst + 4 * r1.1.length + 4 * (runD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length ≤ 0xfff7b0 := by
        change dst + 4 * (r1.1 ++ (runD0W wt td (d0 + 1) (n' + 1) r1.2.2).1).length ≤ 0xfff7b0 at hdst
        rw [List.length_append] at hdst; omega
      have hwt3 : DataAt (wordsLE wt) (src + off) u3 :=
        (he2s.congr hu3_mem).keep_data hwt (by omega) (by rw [wordsLE_length]; omega)
      have hbs1av : r1.2.2.avail ≤ 64 := runD1_avail_leW wt td d0 rem1 _ 0 bs hav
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
      have he_all : Emitted s t dst (r1.1 ++ (runD0W wt td (d0 + 1) (n' + 1) r1.2.2).1) :=
        (he2s.congr hu3_mem).append hte hd (by omega)
      change t.getReg .x9 = W (dst + 4 * r1.1.length + 4 * (runD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length) at htx9
      refine ⟨t, by simpa [Nat.add_assoc] using ((hsu1.trans hsu2).trans hs3).trans ht, htp, he_all, ?_,
        htx11, htx12, htx13,
        rp_sub (rp_trans hu3_rps htrp) (by decide)⟩
      · rw [htx9, List.length_append]
        change W (dst + 4 * r1.1.length + 4 * (runD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length) =
               W (dst + 4 * (r1.1.length + (runD0W wt td (d0 + 1) (n' + 1) r1.2.2).1.length))
        exact W_congr (by omega)
private theorem tab_run {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 13)) (sl 13 71))
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    {ti dst : Nat} {bs : BitSt} {s : MachineState}
    (hti : ti < 6) (hav : bs.avail ≤ 64) (hd : dst % 4 = 0)
    (hidx : (runTab (descWords.getD ti 0) bs).2.2.idx ≤ 38)
    (hdst : dst + 4 * (runTab (descWords.getD ti 0) bs).1.length ≤ 0xfff7b0)
    (hdesc : DataAt (wordsLE descWords) src s)
    (hwt : DataAt (wordsLE weightWords) (src + 48) s)
    (hpc : s.pc = pc + W (4 * 13))
    (hx8 : s.getReg .x8 = W (src + 8 * ti))
    (hx9 : s.getReg .x9 = W dst)
    (hx10 : s.getReg .x10 = W (src + 48))
    (hx11 : s.getReg .x11 = W (src + 48 + 8 * bs.idx))
    (hx12 : bs.avail ≠ 0 → s.getReg .x12 = bs.buf)
    (hx13 : s.getReg .x13 = W bs.avail)
    (hx31 : s.getReg .x31 = 0xffffffffff010000#64) :
    let res := runTab (descWords.getD ti 0) bs
    ∃ t, Steps im s (res.2.1 - 2) (res.2.1 - 2) t ∧ t.pc = pc + W (4 * 82) ∧
      Emitted s t dst res.1 ∧
      t.getReg .x8 = W (src + 8 * ti) ∧
      t.getReg .x9 = W (dst + 4 * res.1.length) ∧
      t.getReg .x10 = W (src + 48) ∧
      t.getReg .x11 = W (src + 48 + 8 * res.2.2.idx) ∧
      (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
      t.getReg .x13 = W res.2.2.avail ∧
      t.getReg .x31 = 0xffffffffff010000#64 := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  set w := descWords.getD ti 0
  set td := decodeDesc w
  have hvd : ValidDesc td := descWords_valid ti hti
  have hvd' := hvd
  obtain ⟨hc0, hc1, hc2, hc3, hE, hbw, hbits1, hbits8, hfl⟩ := hvd
  have h8lbu :
      ∃ u1, Steps im s 8 8 u1 ∧ u1.pc = pc + W (4 * 21) ∧
        (∀ q, u1.getMem q = s.getMem q) ∧
        u1.getReg .x14 = W td.c0 ∧ u1.getReg .x15 = W td.c1 ∧
        u1.getReg .x16 = W td.c2 ∧ u1.getReg .x17 = W td.c3 ∧
        u1.getReg .x18 = W td.E ∧ u1.getReg .x19 = W td.bw ∧
        u1.getReg .x20 = W td.bits ∧ u1.getReg .x22 = W td.flags ∧
        RegsPreserved [.x14, .x15, .x16, .x17, .x18, .x19, .x20, .x22] s u1 := by
    have hb := fun j (hj : j < 8) =>
      dataAt_byte hdesc hsrc_al (i := ti) (j := j) (by rw [descWords_len]; exact hti) hj (by omega)
    have hstep (k : Nat) (rd : Reg) (off : BitVec 12) (j : Nat) (st : MachineState)
        (hrd : rd ≠ .x0) (hk : k < 84) (hlo : 13 ≤ k)
        (hdec : decodeInstruction (code[k]'(by rw [code_len]; exact Nat.lt_succ_of_lt hk)) = some (.base (.LBU rd .x8 off)))
        (hj : j < 8) (hoff : signExtend12 off = W j)
        (hstp : st.pc = pc + W (4 * k)) (hst8 : st.getReg .x8 = W (src + 8 * ti))
        (hstm : ∀ q, st.getMem q = s.getMem q) :
        let st' := (st.setReg rd ((st.getByte (W (src + 8 * ti + j))).zeroExtend 64)).setPC (st.pc + 4)
        Steps im st 1 1 st' ∧ st'.pc = pc + W (4 * (k + 1)) ∧
          (∀ q, st'.getMem q = s.getMem q) ∧
          st'.getReg rd = W ((w / 2 ^ (8 * j)) % 256) ∧
          (∀ r, r ≠ rd → st'.getReg r = st.getReg r) := by
      have hf : fetch im st = some (.base (.LBU rd .x8 off)) := by rw [fetch_at hc k hk hstp hlo, hdec]
      have haddr : st.getReg .x8 + signExtend12 off = W (src + 8 * ti + j) := by
        rw [hst8, hoff]; simp only [W, ← BitVec.ofNat_add]
      have h1 := step_lbu hf haddr (by omega)
      refine ⟨h1, ?_, fun q => by simpa [MachineState.setPC, MachineState.setReg, MachineState.getMem] using hstm q, ?_, ?_⟩
      · simp only [MachineState.setPC, hstp, W]; bv_omega
      · rw [getReg_setPC_setReg_eq st rd _ _ hrd,
          show st.getByte (W (src + 8 * ti + j)) = s.getByte (W (src + 8 * ti + j)) by
            simp [MachineState.getByte, hstm]]
        exact hb j hj
      · intro r hne; change (st.setReg rd _).getReg r = st.getReg r
        exact MachineState.getReg_setReg_ne st rd r _ hne.symm
    have s0 := hstep 13 .x14 0#12 0 s (by decide) (by decide) (by decide) rfl (by decide) (by decide) hpc hx8 (fun _ => rfl)
    set st1 := _
    have s1 := hstep 14 .x15 1#12 1 st1 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s0.2.1 (by rw [s0.2.2.2.2 _ (by decide)]; exact hx8) s0.2.2.1
    set st2 := _
    have s2 := hstep 15 .x16 2#12 2 st2 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s1.2.1 (by rw [s1.2.2.2.2 _ (by decide), s0.2.2.2.2 _ (by decide)]; exact hx8) s1.2.2.1
    set st3 := _
    have s3 := hstep 16 .x17 3#12 3 st3 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s2.2.1 (by rw [s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0.2.2.2.2 _ (by decide)]; exact hx8) s2.2.2.1
    set st4 := _
    have s4 := hstep 17 .x18 4#12 4 st4 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s3.2.1 (by rw [s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0.2.2.2.2 _ (by decide)]; exact hx8) s3.2.2.1
    set st5 := _
    have s5 := hstep 18 .x19 5#12 5 st5 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s4.2.1 (by rw [s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0.2.2.2.2 _ (by decide)]; exact hx8) s4.2.2.1
    set st6 := _
    have s6 := hstep 19 .x20 6#12 6 st6 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s5.2.1 (by rw [s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0.2.2.2.2 _ (by decide)]; exact hx8) s5.2.2.1
    set st7 := _
    have s7 := hstep 20 .x22 7#12 7 st7 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s6.2.1 (by rw [s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0.2.2.2.2 _ (by decide)]; exact hx8) s6.2.2.1
    set st8 := _
    refine ⟨st8, ((((((s0.1.trans s1.1).trans s2.1).trans s3.1).trans s4.1).trans s5.1).trans s6.1).trans s7.1,
      s7.2.1, s7.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0.2.2.2.1]; simp [td, decodeDesc]
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.2 _ (by decide), s5.2.2.2.1]; rfl
    · rw [s7.2.2.2.2 _ (by decide), s6.2.2.2.1]; rfl
    · exact s7.2.2.2.1
    · intro r hr
      have hn : r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x22 := by simp at hr; exact hr
      rw [s7.2.2.2.2 r hn.2.2.2.2.2.2.2, s6.2.2.2.2 r hn.2.2.2.2.2.2.1, s5.2.2.2.2 r hn.2.2.2.2.2.1,
          s4.2.2.2.2 r hn.2.2.2.2.1, s3.2.2.2.2 r hn.2.2.2.1, s2.2.2.2.2 r hn.2.2.1,
          s1.2.2.2.2 r hn.2.1, s0.2.2.2.2 r hn.1]
  obtain ⟨u1, hsu1, hu1_pc, hu1_mem, hu1_14, hu1_15, hu1_16, hu1_17, hu1_18, hu1_19, hu1_20, hu1_22, hu1_rp⟩ := h8lbu
  set capOut := if td.flags % 2 = 1 then capCells td else []
  set capCost := if td.flags % 2 = 1 then 21 else 13
  have hcap :
      ∃ u2, Steps im s capCost capCost u2 ∧ u2.pc = pc + W (4 * 34) ∧
        Emitted s u2 dst capOut ∧
        u2.getReg .x9 = W (dst + 4 * capOut.length) ∧
        u2.getReg .x21 = W (2 ^ td.bits - 1) ∧
        RegsPreserved [.x5, .x9, .x21] u1 u2 := by
    have hcM := code_sub hc 21 5 (by decide)
    let pm := bMask.res.pc.eval u1 + ((pc + W (4 * 21)) - 0x1000#64)
    let um := bMask.res.st.toState u1 pm
    have hsm : Steps im u1 5 5 um := symRun_reloc bMask rfl hcM u1 hu1_pc trivial
    have hum_mem : ∀ q, um.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u1 pm q).trans (hu1_mem q)
    have hum_x21 : um.getReg .x21 = W (2 ^ td.bits - 1) := by
      simp only [um, SymState.toState_getReg, RegFile.get, BinOp.eval, bMask.res, E.eval, hu1_20]
      exact bv_sll_one_sub td.bits hbits1 hbits8
    have hum_rp : RegsPreserved [.x5, .x21] u1 um := SymState.regsPreserved rfl u1 _
    have hand1 : (u1.getReg .x22 &&& 1#64 == 0#64) = decide (td.flags % 2 = 0) := by
      rw [hu1_22, show (1#64 : Word) = W (2 ^ 1 - 1) from rfl, bv_and_mask _ 1 (by decide),
          bv_ofNat_toNat_of_lt (by omega)]
      rw [show (2 : Nat) ^ 1 = 2 from rfl]; rcases (by omega : td.flags % 2 = 0 ∨ td.flags % 2 = 1) with h | h <;> rw [h] <;> decide
    by_cases hfl1 : td.flags % 2 = 1
    · have hco : capOut = capCells td := if_pos hfl1
      have hcc : capCost = 21 := if_pos hfl1
      have hum_pc : um.pc = pc + W (4 * 26) := by
        simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bMask.res, E.eval, hand1,
          decide_eq_false (by omega : ¬(td.flags % 2 = 0)), Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 21 5
      have hum_x8 : um.getReg .x8 = W (src + 8 * ti) :=
        (hum_rp .x8 (by decide)).trans ((hu1_rp .x8 (by decide)).trans hx8)
      have hum_x9 : um.getReg .x9 = W dst :=
        (hum_rp .x9 (by decide)).trans ((hu1_rp .x9 (by decide)).trans hx9)
      have hdstc : dst + 16 ≤ MEMORY_BYTES := by
        simp only [runTab, if_pos hfl1, List.length_append, capCells] at hdst; omega
      have hf26 : fetch im um = some (.base (.LWU .x5 .x8 0#12)) := (fetch_at hc 26 (by decide) hum_pc).trans rfl
      have hs26 := step_lwu hf26 (a := src + 8 * ti) (by rw [hum_x8]; simp [signExtend12, W]) (by omega) (by omega)
      set c1 := (um.setReg .x5 ((read um (src + 8 * ti)).zeroExtend 64)).setPC (um.pc + 4)
      have hc1_x5 : c1.getReg .x5 = (packWord td.c0 td.c1 td.c2 td.c3).zeroExtend 64 := by
        rw [getReg_setPC_setReg_eq um .x5 _ _ (by decide)]
        have hr : read um (src + 8 * ti) = read s (src + 8 * ti) := by
          simp [read, MachineState.getWord32, hum_mem]
        rw [hr, dataAt_low32 hdesc hsrc_al (by rw [descWords_len]; exact hti) (by omega), decodeDesc_packWord w]
      have hc1_pc : c1.pc = pc + W (4 * 27) := by simp only [c1, MachineState.setPC, hum_pc, W]; bv_omega
      have hf27 : fetch im c1 = some (.base (.SW .x9 .x5 0#12)) := (fetch_at hc 27 (by decide) hc1_pc).trans rfl
      have hs27 := step_sw hf27 (a := dst) (by rw [show c1.getReg .x9 = W dst from hum_x9]; simp [signExtend12, W]) hd (by omega)
      set c2 := (c1.setWord32 (W dst) ((c1.getReg .x5).truncate 32)).setPC (c1.pc + 4)
      have hc2_pc : c2.pc = pc + W (4 * 28) := by simp only [c2, MachineState.setPC, hc1_pc, W]; bv_omega
      have he_c2 : Emitted s c2 dst [packWord td.c0 td.c1 td.c2 td.c3] := by
        have ht : (c1.getReg .x5).truncate 32 = packWord td.c0 td.c1 td.c2 td.c3 := by
          rw [hc1_x5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
        have e := Emitted.one c1 (packWord td.c0 td.c1 td.c2 td.c3) hd (by omega)
        exact e.congr2 (fun q => (hum_mem q).symm) (fun q => by change (c1.setWord32 (W dst) ((c1.getReg .x5).truncate 32)).getMem q = _; rw [ht])
      have hcCM := code_sub hc 28 2 (by decide)
      let pc3 := bCapMid.res.pc.eval c2 + ((pc + W (4 * 28)) - 0x1000#64)
      let c3 := bCapMid.res.st.toState c2 pc3
      have hs28 : Steps im c2 2 2 c3 := symRun_reloc bCapMid rfl hcCM c2 hc2_pc trivial
      have hc3_pc : c3.pc = pc + W (4 * 30) := by
        simp only [c3, pc3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCapMid.res, E.eval]; exact rel_pc pc 28 2
      have hc3_x5 : c3.getReg .x5 = 0x05000904#64 := by
        simp only [c3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCapMid.res, E.eval]
      have hc3_rp : RegsPreserved [.x5] um c3 := by
        have h1 : RegsPreserved [.x5] c2 c3 := SymState.regsPreserved rfl c2 _
        intro r hr
        have hne : r ≠ .x5 := by simp at hr; exact hr
        exact (h1 r hr).trans (MachineState.getReg_setReg_ne um .x5 r _ hne.symm)
      have hf30 : fetch im c3 = some (.base (.SW .x9 .x5 4#12)) := (fetch_at hc 30 (by decide) hc3_pc).trans rfl
      have hs30 := step_sw hf30 (a := dst + 4) (by
        rw [(hc3_rp .x9 (by decide)).trans hum_x9]; simp [signExtend12, W, ← BitVec.ofNat_add]) (by omega) (by omega)
      set c4 := (c3.setWord32 (W (dst + 4)) ((c3.getReg .x5).truncate 32)).setPC (c3.pc + 4)
      have hc4_pc : c4.pc = pc + W (4 * 31) := by simp only [c4, MachineState.setPC, hc3_pc, W]; bv_omega
      have hf31 : fetch im c4 = some (.base (.SW .x9 .x0 8#12)) := (fetch_at hc 31 (by decide) hc4_pc).trans rfl
      have hs31 := step_sw hf31 (a := dst + 8) (by
        rw [show c4.getReg .x9 = W dst from (hc3_rp .x9 (by decide)).trans hum_x9]; simp [signExtend12, W, ← BitVec.ofNat_add]) (by omega) (by omega)
      set c5 := (c4.setWord32 (W (dst + 8)) ((c4.getReg .x0).truncate 32)).setPC (c4.pc + 4)
      have hc5_pc : c5.pc = pc + W (4 * 32) := by simp only [c5, MachineState.setPC, hc4_pc, W]; bv_omega
      have hf32 : fetch im c5 = some (.base (.SW .x9 .x0 12#12)) := (fetch_at hc 32 (by decide) hc5_pc).trans rfl
      have hs32 := step_sw hf32 (a := dst + 12) (by
        rw [show c5.getReg .x9 = W dst from (hc3_rp .x9 (by decide)).trans hum_x9]; simp [signExtend12, W, ← BitVec.ofNat_add]) (by omega) (by omega)
      set c6 := (c5.setWord32 (W (dst + 12)) ((c5.getReg .x0).truncate 32)).setPC (c5.pc + 4)
      have hc6_pc : c6.pc = pc + W (4 * 33) := by simp only [c6, MachineState.setPC, hc5_pc, W]; bv_omega
      have hcCE := code_sub hc 33 1 (by decide)
      let p2 := bCapEnd.res.pc.eval c6 + ((pc + W (4 * 33)) - 0x1000#64)
      let u2 := bCapEnd.res.st.toState c6 p2
      have hs33 : Steps im c6 1 1 u2 := symRun_reloc bCapEnd rfl hcCE c6 hc6_pc trivial
      have hu2_pc : u2.pc = pc + W (4 * 34) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCapEnd.res, E.eval]; exact rel_pc pc 33 1
      have he_all : Emitted s u2 dst (capCells td) := by
        have e2 : Emitted c3 c4 (dst + 4) [0x05000904#32] := by
          have ht : (c3.getReg .x5).truncate 32 = 0x05000904#32 := by rw [hc3_x5]; rfl
          have e := Emitted.one c3 (dst := dst + 4) 0x05000904#32 (by omega) (by omega)
          exact e.congr2 (fun _ => rfl) (fun q => by simp [c4, MachineState.setPC, MachineState.getMem, ht])
        have e3 : Emitted c4 c5 (dst + 8) [0#32] := by
          have ht : (c4.getReg .x0).truncate 32 = 0#32 := by simp [MachineState.getReg]
          have e := Emitted.one c4 (dst := dst + 8) 0#32 (by omega) (by omega)
          exact e.congr2 (fun _ => rfl) (fun q => by simp [c5, MachineState.setPC, MachineState.getMem, ht])
        have e4 : Emitted c5 c6 (dst + 12) [0#32] := by
          have ht : (c5.getReg .x0).truncate 32 = 0#32 := by simp [MachineState.getReg]
          have e := Emitted.one c5 (dst := dst + 12) 0#32 (by omega) (by omega)
          exact e.congr2 (fun _ => rfl) (fun q => by simp [c6, MachineState.setPC, MachineState.getMem, ht])
        have e12 := (he_c2.congr (mem_toState_nil rfl c2 pc3)).append e2 hd (by simp; omega)
        have e123 := e12.append e3 hd (by simp; omega)
        have e1234 := e123.append e4 hd (by simp; omega)
        exact e1234.congr (mem_toState_nil rfl c6 p2)
      have hu2_rp : RegsPreserved [.x5, .x9, .x21] u1 u2 := by
        have ha : RegsPreserved [.x9] c6 u2 := SymState.regsPreserved rfl c6 _
        intro r hr
        have hne : r ≠ .x5 ∧ r ≠ .x9 ∧ r ≠ .x21 := by simp at hr; exact hr
        exact (ha r (by simp [hne.2.1])).trans ((hc3_rp r (by simp [hne.1])).trans (hum_rp r (by simp [hne.1, hne.2.2])))
      have hu2_x9 : u2.getReg .x9 = W (dst + 16) := by
        simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bCapEnd.res, E.eval]
        rw [show c6.getReg .x9 = W dst from (hc3_rp .x9 (by decide)).trans hum_x9]
        exact add_small dst 16
      have hu2_x21 : u2.getReg .x21 = W (2 ^ td.bits - 1) := by
        have ha : RegsPreserved [.x9] c6 u2 := SymState.regsPreserved rfl c6 _
        exact (ha .x21 (by decide)).trans ((hc3_rp .x21 (by decide)).trans hum_x21)
      rw [hco, hcc]
      refine ⟨u2, (((((((hsu1.trans hsm).trans hs26).trans hs27).trans hs28).trans hs30).trans hs31).trans hs32).trans hs33,
        hu2_pc, he_all, by simpa [capCells] using hu2_x9, hu2_x21, hu2_rp⟩
    · have hco : capOut = [] := if_neg hfl1
      have hcc : capCost = 13 := if_neg hfl1
      have hum_pc : um.pc = pc + W (4 * 34) := by
        simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bMask.res, E.eval, hand1,
          decide_eq_true (by omega : td.flags % 2 = 0), ↓reduceIte]
        exact rel_pc pc 21 13
      rw [hco, hcc]
      refine ⟨um, hsu1.trans hsm, hum_pc, (Emitted.nil s dst).congr hum_mem, ?_, hum_x21,
        rp_sub hum_rp (by decide)⟩
      · simpa using (hum_rp .x9 (by decide)).trans ((hu1_rp .x9 (by decide)).trans hx9)
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x21, hu2_rp⟩ := hcap
  set d0max := min td.c0 td.E
  set d0InitCost := if td.c0 < td.E then 3 else 4
  have hd0i :
      ∃ u3, Steps im u2 d0InitCost d0InitCost u3 ∧ u3.pc = pc + W (4 * 38) ∧
        (∀ q, u3.getMem q = u2.getMem q) ∧
        u3.getReg .x26 = W d0max ∧ u3.getReg .x23 = W 0 ∧
        RegsPreserved [.x23, .x26] u2 u3 := by
    have hc0A := code_sub hc 34 2 (by decide)
    let pa := bD0A.res.pc.eval u2 + ((pc + W (4 * 34)) - 0x1000#64)
    let ua := bD0A.res.st.toState u2 pa
    have hsa : Steps im u2 2 2 ua := symRun_reloc bD0A rfl hc0A u2 hu2_pc trivial
    have hu2_14 : u2.getReg .x14 = W td.c0 := (hu2_rp .x14 (by decide)).trans hu1_14
    have hu2_18 : u2.getReg .x18 = W td.E := (hu2_rp .x18 (by decide)).trans hu1_18
    have hslt : (u2.getReg .x14).slt (u2.getReg .x18) = decide (td.c0 < td.E) := by
      rw [hu2_14, hu2_18]; exact slt_ofNat (by omega) (by omega)
    have hua_rp : RegsPreserved [.x26] u2 ua := SymState.regsPreserved rfl u2 _
    by_cases hlt : td.c0 < td.E
    · have hic : d0InitCost = 3 := if_pos hlt
      have hd0m : d0max = td.c0 := Nat.min_eq_left (by omega)
      have hua_pc : ua.pc = pc + W (4 * 37) := by
        simp only [ua, pa, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD0A.res, E.eval, hslt, decide_eq_true hlt, ↓reduceIte]
        exact rel_pc pc 34 3
      have hc0C := code_sub hc 37 1 (by decide)
      let p3 := bD0C.res.pc.eval ua + ((pc + W (4 * 37)) - 0x1000#64)
      let u3 := bD0C.res.st.toState ua p3
      have hs3 : Steps im ua 1 1 u3 := symRun_reloc bD0C rfl hc0C ua hua_pc trivial
      have hu3_pc : u3.pc = pc + W (4 * 38) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD0C.res, E.eval]; exact rel_pc pc 37 1
      have hu3_rp : RegsPreserved [.x23] ua u3 := SymState.regsPreserved rfl ua _
      refine ⟨u3, by rw [hic]; exact hsa.trans hs3, hu3_pc, fun q => (mem_toState_nil rfl ua p3 q).trans (mem_toState_nil rfl u2 pa q),
        by rw [hu3_rp .x26 (by decide), hd0m]; simp only [ua, SymState.toState_getReg, RegFile.get, BinOp.eval, bD0A.res, E.eval, hu2_14, BitVec.add_zero],
        by simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bD0C.res, E.eval, W],
        rp_sub (rp_trans hua_rp hu3_rp) (by decide)⟩
    · have hic : d0InitCost = 4 := if_neg hlt
      have hd0m : d0max = td.E := Nat.min_eq_right (by omega)
      have hua_pc : ua.pc = pc + W (4 * 36) := by
        simp only [ua, pa, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD0A.res, E.eval, hslt, decide_eq_false hlt,
          Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 34 2
      have hc0B := code_sub hc 36 2 (by decide)
      let p3 := bD0B.res.pc.eval ua + ((pc + W (4 * 36)) - 0x1000#64)
      let u3 := bD0B.res.st.toState ua p3
      have hs3 : Steps im ua 2 2 u3 := symRun_reloc bD0B rfl hc0B ua hua_pc trivial
      have hu3_pc : u3.pc = pc + W (4 * 38) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bD0B.res, E.eval]; exact rel_pc pc 36 2
      have hu3_rp : RegsPreserved [.x23, .x26] ua u3 := SymState.regsPreserved rfl ua _
      refine ⟨u3, by rw [hic]; exact hsa.trans hs3, hu3_pc, fun q => (mem_toState_nil rfl ua p3 q).trans (mem_toState_nil rfl u2 pa q),
        by rw [hd0m]; simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bD0B.res, E.eval, (hua_rp .x18 (by decide)).trans hu2_18, BitVec.add_zero],
        by simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bD0B.res, E.eval, W],
        rp_sub (rp_trans hua_rp hu3_rp) (by decide)⟩
  obtain ⟨u3, hsu3, hu3_pc, hu3_mem, hu3_x26, hu3_x23, hu3_rp⟩ := hd0i
  set r0 := runD0 td 0 (d0max + 1) bs
  have hdst0 : dst + 4 * capOut.length + 4 * r0.1.length ≤ 0xfff7b0 := by
    change dst + 4 * ((capOut ++ r0.1) ++ (if (td.flags / 2) % 2 = 1 then [0#32] else [])).length ≤ 0xfff7b0 at hdst
    simp only [List.length_append] at hdst; omega
  have hwt3 : DataAt (wordsLE weightWords) (src + 48) u3 :=
    (he2.congr hu3_mem).keep_data hwt (by omega) (by rw [wordsLE_length, weightWords_len]; omega)
  have hu3_14_22 : RegsPreserved [.x5, .x9, .x21, .x23, .x26] u1 u3 :=
    rp_sub (rp_trans hu2_rp hu3_rp) (by decide)
  have hu3_s : RegsPreserved [.x5, .x9, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x26] s u3 :=
    rp_sub (rp_trans hu1_rp hu3_14_22) (by decide)
  obtain ⟨u4, hsu4, hu4_pc, he4, hu4_x9, hu4_x11, hu4_x12, hu4_x13, hu4_rp⟩ :=
    d0_run weightWords 48 (by decide +kernel) (by decide) (by decide) (code_sub hc 38 40 (by decide) (by decide)) hsrc_al hsrc_lo hsrc_hi hvd' (d0max + 1) 0 (dst + 4 * capOut.length) bs u3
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
  have he24 : Emitted s u4 dst (capOut ++ r0.1) := (he2.congr hu3_mem).append he4 hd (by omega)
  have hu4_x22 : u4.getReg .x22 = W td.flags :=
    (hu4_rp .x22 (by decide)).trans ((hu3_14_22 .x22 (by decide)).trans hu1_22)
  have hu4_x8 : u4.getReg .x8 = W (src + 8 * ti) :=
    (hu4_rp .x8 (by decide)).trans ((hu3_s .x8 (by decide)).trans hx8)
  have hu4_x10 : u4.getReg .x10 = W (src + 48) :=
    (hu4_rp .x10 (by decide)).trans ((hu3_s .x10 (by decide)).trans hx10)
  have hu4_x31 : u4.getReg .x31 = 0xffffffffff010000#64 :=
    (hu4_rp .x31 (by decide)).trans ((hu3_s .x31 (by decide)).trans hx31)
  set padOut := if (td.flags / 2) % 2 = 1 then [0#32] else []
  set padCost := if (td.flags / 2) % 2 = 1 then 4 else 2
  have hcPC := code_sub hc 78 2 (by decide)
  let p5 := bPadChk.res.pc.eval u4 + ((pc + W (4 * 78)) - 0x1000#64)
  let u5 := bPadChk.res.st.toState u4 p5
  have hs5 : Steps im u4 2 2 u5 := symRun_reloc bPadChk rfl hcPC u4 hu4_pc trivial
  have hu5_rp : RegsPreserved [.x5] u4 u5 := SymState.regsPreserved rfl u4 _
  have hand2 : (u4.getReg .x22 &&& 2#64 == 0#64) = decide ((td.flags / 2) % 2 = 0) := by
    rw [hu4_x22]
    have hbit : (W td.flags &&& 2#64).toNat = ((td.flags / 2) % 2) * 2 := by
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (2#64 : Word).toNat = 2 from rfl]
      have h1 : td.flags &&& 3 = td.flags % 4 := Nat.and_two_pow_sub_one_eq_mod td.flags 2
      have : td.flags &&& 2 = (td.flags &&& 3) &&& 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
        rcases k with _ | _ | k
        · simp
        · have hb2 : Nat.testBit 2 1 = true := rfl
          have hb3 : Nat.testBit 3 1 = true := rfl
          simp [hb2, hb3]
        · have h2 : Nat.testBit 2 (k + 2) = false := by
            have hpow : 4 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ k + 2)
            have hdiv : 2 / 2 ^ (k + 2) = 0 := Nat.div_eq_of_lt (by omega : 2 < 2 ^ (k + 2))
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          simp [h2]
      rw [this, h1]
      have hlt : td.flags % 4 < 4 := Nat.mod_lt _ (by decide)
      rcases (by omega : td.flags % 4 = 0 ∨ td.flags % 4 = 1 ∨ td.flags % 4 = 2 ∨ td.flags % 4 = 3) with h | h | h | h
      · rw [h]; change 0 = _; omega
      · rw [h]; change 0 = _; omega
      · rw [h]; change 2 = _; omega
      · rw [h]; change 2 = _; omega
    rcases (by omega : (td.flags / 2) % 2 = 0 ∨ (td.flags / 2) % 2 = 1) with h | h
    · rw [h]; simp only [decide_true, beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hbit, h]; rfl
    · rw [h, decide_eq_false (by omega), beq_eq_false_iff_ne]
      intro eq; have := congrArg BitVec.toNat eq; rw [hbit, h] at this; simp at this
  have hpad :
      ∃ t, Steps im u4 padCost padCost t ∧ t.pc = pc + W (4 * 82) ∧
        Emitted s t dst (capOut ++ r0.1 ++ padOut) ∧
        t.getReg .x9 = W (dst + 4 * (capOut ++ r0.1 ++ padOut).length) ∧
        RegsPreserved [.x5, .x9] u4 t := by
    by_cases hp : (td.flags / 2) % 2 = 1
    · have hpo : padOut = [0#32] := if_pos hp
      have hpcost : padCost = 4 := if_pos hp
      have hu5_pc : u5.pc = pc + W (4 * 80) := by
        simp only [u5, p5, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bPadChk.res, E.eval, hand2,
          decide_eq_false (by omega : ¬((td.flags / 2) % 2 = 0)), Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 78 2
      have hdstp : dst + 4 * (capOut ++ r0.1).length + 4 ≤ MEMORY_BYTES := by
        simp only [runTab, if_pos hp, List.length_append] at hdst ⊢; omega
      have hu5_x9 : u5.getReg .x9 = W (dst + 4 * (capOut ++ r0.1).length) := by
        rw [hu5_rp .x9 (by decide), hu4_x9, List.length_append]; change W (dst + 4 * capOut.length + 4 * r0.1.length) = _; exact W_congr (by omega)
      have hf80 : fetch im u5 = some (.base (.SW .x9 .x0 0#12)) := (fetch_at hc 80 (by decide) hu5_pc).trans rfl
      have hs80 := step_sw hf80 (a := dst + 4 * (capOut ++ r0.1).length)
        (by rw [hu5_x9]; simp [signExtend12, W]) (by omega) hdstp
      set u6 := (u5.setWord32 (W (dst + 4 * (capOut ++ r0.1).length)) ((u5.getReg .x0).truncate 32)).setPC (u5.pc + 4)
      have hu6_pc : u6.pc = pc + W (4 * 81) := by simp only [u6, MachineState.setPC, hu5_pc, W]; bv_omega
      have hcPA := code_sub hc 81 1 (by decide)
      let p7 := bPadAdv.res.pc.eval u6 + ((pc + W (4 * 81)) - 0x1000#64)
      let u7 := bPadAdv.res.st.toState u6 p7
      have hs81 : Steps im u6 1 1 u7 := symRun_reloc bPadAdv rfl hcPA u6 hu6_pc trivial
      have hu7_pc : u7.pc = pc + W (4 * 82) := by
        simp only [u7, p7, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bPadAdv.res, E.eval]; exact rel_pc pc 81 1
      have hep : Emitted u5 u7 (dst + 4 * (capOut ++ r0.1).length) [0#32] := by
        have ht : (u5.getReg .x0).truncate 32 = 0#32 := by simp [MachineState.getReg]
        have e := Emitted.one u5 0#32 (by omega) hdstp
        exact e.congr2 (fun _ => rfl) (fun q => by rw [mem_toState_nil rfl u6 p7]; change (u5.setWord32 _ ((u5.getReg .x0).truncate 32)).getMem q = _; rw [ht])
      have hu7_x9 : u7.getReg .x9 = W (dst + 4 * (capOut ++ r0.1 ++ [0#32]).length) := by
        simp only [u7, SymState.toState_getReg, RegFile.get, BinOp.eval, bPadAdv.res, E.eval]
        rw [show u6.getReg .x9 = W (dst + 4 * (capOut ++ r0.1).length) from hu5_x9]
        exact (add_small _ 4).trans (W_congr (by simp; omega))
      have hu7_rp : RegsPreserved [.x5, .x9] u4 u7 := by
        have ha : RegsPreserved [.x9] u6 u7 := SymState.regsPreserved rfl u6 _
        intro r hr
        have hne : r ≠ .x5 ∧ r ≠ .x9 := by simp at hr; exact hr
        exact (ha r (by simp [hne.2])).trans (hu5_rp r (by simp [hne.1]))
      rw [hpo, hpcost]
      refine ⟨u7, (hs5.trans hs80).trans hs81, hu7_pc, (he24.congr (mem_toState_nil rfl u4 p5)).append hep hd (by simp; omega),
        hu7_x9, hu7_rp⟩
    · have hpo : padOut = [] := if_neg hp
      have hpcost : padCost = 2 := if_neg hp
      have hu5_pc : u5.pc = pc + W (4 * 82) := by
        simp only [u5, p5, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bPadChk.res, E.eval, hand2,
          decide_eq_true (by omega : (td.flags / 2) % 2 = 0), ↓reduceIte]
        exact rel_pc pc 78 4
      rw [hpo, hpcost]
      refine ⟨u5, hs5, hu5_pc, by simpa using he24.congr (mem_toState_nil rfl u4 p5), ?_,
        rp_sub hu5_rp (by decide)⟩
      · rw [hu5_rp .x9 (by decide), hu4_x9, List.append_nil, List.length_append]; change W (dst + 4 * capOut.length + 4 * r0.1.length) = _; exact W_congr (by omega)
  obtain ⟨t, hst, htp, hte, htx9, htrp⟩ := hpad
  have hsteps_eq : capCost + d0InitCost + r0.2.1 + padCost = (runTab w bs).2.1 - 2 := by
    change capCost + d0InitCost + r0.2.1 + padCost =
      ((if td.flags % 2 = 1 then 21 else 13) + (if td.c0 < td.E then 3 else 4) + r0.2.1 +
        (if (td.flags / 2) % 2 = 1 then 4 else 2) + 2) - 2
    dsimp only [capCost, d0InitCost, padCost]; omega
  refine ⟨t, by rw [← hsteps_eq]; exact ((hsu2.trans hsu3).trans hsu4).trans hst, htp, hte,
    (htrp .x8 (by decide)).trans hu4_x8, htx9,
    (htrp .x10 (by decide)).trans hu4_x10,
    (htrp .x11 (by decide)).trans hu4_x11,
    fun h => (htrp .x12 (by decide)).trans (hu4_x12 h),
    (htrp .x13 (by decide)).trans hu4_x13,
    (htrp .x31 (by decide)).trans hu4_x31⟩
private theorem tabs_run {im : Image} {pc : Word} (hc : CodeAt im (pc + W (4 * 13)) (sl 13 71))
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES) :
    ∀ (k ti dst : Nat) (bs : BitSt) (s : MachineState),
      1 ≤ k → ti + k = 6 → bs.avail ≤ 64 → dst % 4 = 0 →
      (runTabs (descWords.drop ti) bs).2.2.idx ≤ 38 →
      dst + 4 * (runTabs (descWords.drop ti) bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE descWords) src s →
      DataAt (wordsLE weightWords) (src + 48) s →
      s.pc = pc + W (4 * 13) →
      s.getReg .x8 = W (src + 8 * ti) →
      s.getReg .x9 = W dst →
      s.getReg .x10 = W (src + 48) →
      s.getReg .x11 = W (src + 48 + 8 * bs.idx) →
      (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) →
      s.getReg .x13 = W bs.avail →
      s.getReg .x31 = 0xffffffffff010000#64 →
      let res := runTabs (descWords.drop ti) bs
      ∃ t, Steps im s res.2.1 res.2.1 t ∧ t.pc = pc + W (4 * 84) ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + 48 + 8 * res.2.2.idx) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro ti dst bs s _ htik hav hd hidx hdst hdesc hwt hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    have hti : ti < 6 := by omega
    have hdrop : descWords.drop ti = descWords.getD ti 0 :: descWords.drop (ti + 1) := by
      have hlen : ti < descWords.length := by rw [descWords_len]; exact hti
      rw [List.drop_eq_getElem_cons hlen, List.getD_eq_getElem _ _ hlen]
    rw [hdrop]; dsimp only [runTabs, runTabsW]
    set rt := runTab (descWords.getD ti 0) bs
    set rest := runTabs (descWords.drop (ti + 1)) rt.2.2
    have hidx1 : rt.2.2.idx ≤ 38 := by
      rw [hdrop] at hidx; exact le_trans (runTabs_idx_le (descWords.drop (ti + 1)) rt.2.2) hidx
    have hdst_all : dst + 4 * rt.1.length + 4 * rest.1.length ≤ 0xfff7b0 := by
      rw [hdrop] at hdst
      change dst + 4 * (rt.1 ++ rest.1).length ≤ 0xfff7b0 at hdst
      rw [List.length_append] at hdst; omega
    have hdst1 : dst + 4 * rt.1.length ≤ 0xfff7b0 := by omega
    obtain ⟨u1, hsu1, hu1_pc, he1, hu1_x8, hu1_x9, hu1_x10, hu1_x11, hu1_x12, hu1_x13, hu1_x31⟩ :=
      tab_run hc hsrc_al hsrc_lo hsrc_hi hti hav hd hidx1 hdst1 hdesc hwt hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    change Emitted s u1 dst rt.1 at he1
    change u1.getReg .x9 = W (dst + 4 * rt.1.length) at hu1_x9
    change u1.getReg .x11 = W (src + 48 + 8 * rt.2.2.idx) at hu1_x11
    change (rt.2.2.avail ≠ 0 → u1.getReg .x12 = rt.2.2.buf) at hu1_x12
    change u1.getReg .x13 = W rt.2.2.avail at hu1_x13
    have hcTN := code_sub hc 82 2 (by decide)
    let p2 := bTabNext.res.pc.eval u1 + ((pc + W (4 * 82)) - 0x1000#64)
    let u2 := bTabNext.res.st.toState u1 p2
    have hs2 : Steps im u1 2 2 u2 := symRun_reloc bTabNext rfl hcTN u1 hu1_pc trivial
    have hu2_rp : RegsPreserved [.x8] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_x8 : u2.getReg .x8 = W (src + 8 * (ti + 1)) := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bTabNext.res, E.eval, hu1_x8]
      exact (add_small _ 8).trans (W_congr (by omega))
    have hbeq : (u1.getReg .x8 + 8#64 == u1.getReg .x10) = decide (k = 0) := by
      have h : u1.getReg .x8 + 8#64 = W (src + 8 * (ti + 1)) := by
        simpa [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bTabNext.res, E.eval] using hu2_x8
      rw [h, hu1_x10]
      by_cases hk0 : k = 0
      · have : src + 8 * (ti + 1) = src + 48 := by omega
        rw [this, hk0]; simp
      · rw [decide_eq_false hk0, beq_eq_false_iff_ne]
        intro eq; have := congrArg BitVec.toNat eq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hstep1 : Steps im s rt.2.1 rt.2.1 u2 := by
      have hge : 2 ≤ rt.2.1 := by simp only [rt, runTab, runTabW]; omega
      have h := hsu1.trans hs2
      rw [Nat.sub_add_cancel hge] at h
      exact h
    cases k with
    | zero =>
      have hdrop_nil : descWords.drop (ti + 1) = [] := by
        apply List.drop_eq_nil_of_le; rw [descWords_len]; omega
      have hu2_pc : u2.pc = pc + W (4 * 84) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bTabNext.res, E.eval, hbeq, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 82 2
      refine ⟨u2, by simpa [rest, hdrop_nil, runTabs, runTabsW, rt, runTab] using hstep1, hu2_pc,
        by simpa [rest, hdrop_nil, runTabs, runTabsW, rt, runTab] using he1.congr (mem_toState_nil rfl u1 p2),
        by simpa [rest, hdrop_nil, runTabs, runTabsW, rt, runTab] using (hu2_rp .x9 (by decide)).trans hu1_x9,
        by simpa [rest, hdrop_nil, runTabs, runTabsW, rt, runTab] using (hu2_rp .x11 (by decide)).trans hu1_x11⟩
    | succ k' =>
      have hu2_pc : u2.pc = pc + W (4 * 13) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bTabNext.res, E.eval, hbeq,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        have h := rel_pc_sub pc 82 1 70 (by decide)
        simpa [W] using h
      have hidx2 : rest.2.2.idx ≤ 38 := by rw [hdrop] at hidx; exact hidx
      have hdst2 : dst + 4 * rt.1.length + 4 * rest.1.length ≤ 0xfff7b0 := hdst_all
      have hdesc2 : DataAt (wordsLE descWords) src u2 :=
        (he1.congr (mem_toState_nil rfl u1 p2)).keep_data hdesc (by omega) (by rw [wordsLE_length, descWords_len]; omega)
      have hwt2 : DataAt (wordsLE weightWords) (src + 48) u2 :=
        (he1.congr (mem_toState_nil rfl u1 p2)).keep_data hwt (by omega) (by rw [wordsLE_length, weightWords_len]; omega)
      have hav2 : rt.2.2.avail ≤ 64 := runTab_avail_le _ bs hav
      obtain ⟨t, ht, htp, hte, htx9, htx11⟩ :=
        ih (ti + 1) (dst + 4 * rt.1.length) rt.2.2 u2 (by omega) (by omega) hav2 (by omega)
          hidx2 hdst2 hdesc2 hwt2 hu2_pc hu2_x8
          ((hu2_rp .x9 (by decide)).trans hu1_x9)
          ((hu2_rp .x10 (by decide)).trans hu1_x10)
          ((hu2_rp .x11 (by decide)).trans hu1_x11)
          (fun h => (hu2_rp .x12 (by decide)).trans (hu1_x12 h))
          ((hu2_rp .x13 (by decide)).trans hu1_x13)
          ((hu2_rp .x31 (by decide)).trans hu1_x31)
      change Emitted u2 t (dst + 4 * rt.1.length) rest.1 at hte
      change t.getReg .x9 = W (dst + 4 * rt.1.length + 4 * rest.1.length) at htx9
      refine ⟨t, hstep1.trans ht, htp, (he1.congr (mem_toState_nil rfl u1 p2)).append hte hd (by rw [Nat.mul_add, ← Nat.add_assoc]; exact le_trans hdst2 (by decide)), ?_, htx11⟩
      · rw [htx9]; change W (dst + 4 * rt.1.length + 4 * rest.1.length) = W (dst + 4 * (rt.1 ++ rest.1).length)
        rw [List.length_append]; exact W_congr (by omega)
theorem cw_install {im : Image} {pc : Word} {s : MachineState}
    (hc : CodeAt im pc code) (hp : s.pc = pc)
    (hm : DataAt (part 6) 0xfffb20 s)
    (hpkt : DataAt packet 0xfffb30 s) :
    ∃ t, Steps im s 23391 23391 t ∧ t.pc = pc + 340#64 ∧
      DataAt (part 6) 0xffcf70 t ∧
      DataAt (serial expectedCells) 0xffcf80 t ∧
      MemEqOutside [(0xffcf70, 0xfff7b0)] s t ∧
      t.getReg .x8 = W 0xfffc90 ∧ t.getReg .x9 = W 0xfff7b0 := by
  have hm_len : (part 6).length = 16 := by decide +kernel
  have hcE : CodeAt im pc (sl 0 13) := by
    have h := CodeAt.sub hc 0 13 (by rw [code_len]; decide)
    rwa [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hcLoop : CodeAt im (pc + W (4 * 13)) (sl 13 71) :=
    CodeAt.sub hc 13 71 (by rw [code_len]; decide)
  have hob : bEntry.res.obligs s := by
    simp only [bEntry.res, Result.obligs, Oblig.all]
  let p1 := bEntry.res.pc.eval s + (pc - 0x1000#64)
  let u1 := bEntry.res.st.toState s p1
  have hs1 : Steps im s 13 13 u1 := symRun_reloc bEntry rfl hcE s hp hob
  have hu1_pc : u1.pc = pc + W (4 * 13) := by
    simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bEntry.res, E.eval]
    simpa [W] using bv_reloc_pc0 pc 52
  have hu1_masks : DataAt (part 6) 0xffcf70 u1 := by
    intro i hi
    rw [hm_len] at hi
    have i2 : i = 0 ∨ i = 1 := by omega
    rcases i2 with rfl | rfl
    · exact hm 0 (by rw [hm_len]; decide)
    · exact hm 1 (by rw [hm_len]; decide)
  have hu1_out : MemEqOutside [(0xffcf70, 0xffcf80)] s u1 := by
    change MemEqOutside _ s (bEntry.res.st.toState s p1)
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [bEntry.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have out := hb _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> rintro rfl
    · exact (by decide : ¬((W 0xffcf78).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf78).toNat)) out
    · exact (by decide : ¬((W 0xffcf70).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf70).toNat)) out
  have hpkt_eq : packet = wordsLE descWords ++ wordsLE weightWords := by
    simp only [packet, descWords, weightWords, wordsLE, ← List.flatMap_append, List.take_append_drop]
  rw [hpkt_eq] at hpkt
  obtain ⟨hd0, hw0⟩ := split_data (b := 0xfffb60) hpkt (by rw [wordsLE_length, descWords_len]) (by rw [wordsLE_length, descWords_len])
  have hdesc1 : DataAt (wordsLE descWords) 0xfffb30 u1 :=
    DpBoot.keep_data hd0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, descWords_len]; decide)
  have hwt1 : DataAt (wordsLE weightWords) 0xfffb60 u1 :=
    DpBoot.keep_data hw0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, weightWords_len]; decide)
  have hstats := expected_stats
  have hdrop0 : descWords.drop 0 = descWords := rfl
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x11⟩ :=
    tabs_run hcLoop (src := 0xfffb30) (by decide) (by decide) (by decide)
      6 0 0xffcf80 ⟨0, 0#64, 0⟩ u1 (by decide) rfl (by decide) (by decide)
      (by rw [hdrop0]; exact hstats.2.2.le)
      (by rw [hdrop0]; change 0xffcf80 + 4 * expectedCells.length ≤ 0xfff7b0; rw [hstats.1])
      hdesc1 hwt1 hu1_pc
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by intro h; exact absurd rfl h)
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval])
  have hcF : CodeAt im (pc + W (4 * 84)) (sl 84 1) :=
    CodeAt.sub hc 84 1 (by rw [code_len])
  let p3 := bFin.res.pc.eval u2 + ((pc + W (4 * 84)) - 0x1000#64)
  let t := bFin.res.st.toState u2 p3
  have hs3 : Steps im u2 1 1 t := symRun_reloc bFin rfl hcF u2 hu2_pc trivial
  have ht_pc : t.pc = pc + 340#64 := by
    simp only [t, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bFin.res, E.eval]
    exact rel_pc pc 84 1
  have ht_mem : ∀ q, t.getMem q = u2.getMem q := mem_toState_nil rfl u2 p3
  have htot : Steps im s 23391 23391 t := by
    have h := (hs1.trans hsu2).trans hs3
    change Steps im s (13 + allResult.2.1 + 1) (13 + allResult.2.1 + 1) t at h
    rw [hstats.2.1] at h
    exact h
  rw [hdrop0] at he2
  have he2t : Emitted u1 t 0xffcf80 expectedCells := he2.congr ht_mem
  have ht_ranks : DataAt (serial expectedCells) 0xffcf80 t :=
    (serial_iff expectedCells (by decide) (by rw [hstats.1]; decide) (by rw [hstats.1])).mpr he2t.1
  have hf_ranks : MemEqOutside [(0xffcf80, 0xfff7b0)] u1 t := by
    have h := he2t.2
    rw [hstats.1] at h
    exact h.outside (by decide)
  have ht_masks : DataAt (part 6) 0xffcf70 t :=
    DpBoot.keep_data hu1_masks (fun q hq _ => hf_ranks q (by simp; omega)) (by rw [hm_len]; decide)
  have ht_out : MemEqOutside [(0xffcf70, 0xfff7b0)] s t := by
    intro q hq
    simp at hq
    exact (hf_ranks q (by simp; omega)).trans (hu1_out q (by simp; omega))
  have ht_x8 : t.getReg .x8 = W 0xfffc90 := by
    simp only [t, SymState.toState_getReg, RegFile.get, BinOp.eval, bFin.res, E.eval, hu2_x11, hdrop0]
    change W (0xfffb60 + 8 * allResult.2.2.idx) + 0#64 = W 0xfffc90
    rw [hstats.2.2, BitVec.add_zero]
  have ht_x9 : t.getReg .x9 = W 0xfff7b0 := by
    have h : t.getReg .x9 = u2.getReg .x9 := (show RegsPreserved [.x8] u2 t from SymState.regsPreserved rfl u2 p3) .x9 (by decide)
    rw [h, hu2_x9, hdrop0]
    change W (0xffcf80 + 4 * expectedCells.length) = W 0xfff7b0
    rw [hstats.1]
  exact ⟨t, htot, ht_pc, ht_masks, ht_ranks, ht_out, ht_x8, ht_x9⟩
/-- (Yukon, the PR 1006 signer) `cw_install` with the code at three places: the 13 entry words at
`pcA`, the 71 loop words at `pcB + 52` and the final word at `pcF`.  A jump after the entry words
reaches the loop, a jump at the loop exit (`pcB + 336`) reaches the final word. -/
theorem cw_install_split {im : Image} {pcA pcB pcF : Word} {s : MachineState}
    (hcE : CodeAt im pcA (sl 0 13))
    (jA : ∀ u : MachineState, u.pc = pcA + W (4 * 13) →
      Steps im u 1 1 (u.setPC (pcB + W (4 * 13))))
    (hcLoop : CodeAt im (pcB + W (4 * 13)) (sl 13 71))
    (jB : ∀ u : MachineState, u.pc = pcB + W (4 * 84) → Steps im u 1 1 (u.setPC pcF))
    (hcF : CodeAt im pcF (sl 84 1)) (hp : s.pc = pcA)
    (hm : DataAt (part 6) 0xfffb20 s)
    (hpkt : DataAt packet 0xfffb30 s) :
    ∃ t, Steps im s 23393 23393 t ∧ t.pc = pcF + 4#64 ∧
      DataAt (part 6) 0xffcf70 t ∧
      DataAt (serial expectedCells) 0xffcf80 t ∧
      MemEqOutside [(0xffcf70, 0xfff7b0)] s t ∧
      t.getReg .x8 = W 0xfffc90 ∧ t.getReg .x9 = W 0xfff7b0 := by
  have hm_len : (part 6).length = 16 := by decide +kernel
  have hob : bEntry.res.obligs s := by
    simp only [bEntry.res, Result.obligs, Oblig.all]
  let p1 := bEntry.res.pc.eval s + (pcA - 0x1000#64)
  let u1 := bEntry.res.st.toState s p1
  have hs1 : Steps im s 13 13 u1 := symRun_reloc bEntry rfl hcE s hp hob
  have hu1_pc : u1.pc = pcA + W (4 * 13) := by
    simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bEntry.res, E.eval]
    simpa [W] using bv_reloc_pc0 pcA 52
  have hu1_masks : DataAt (part 6) 0xffcf70 u1 := by
    intro i hi
    rw [hm_len] at hi
    have i2 : i = 0 ∨ i = 1 := by omega
    rcases i2 with rfl | rfl
    · exact hm 0 (by rw [hm_len]; decide)
    · exact hm 1 (by rw [hm_len]; decide)
  have hu1_out : MemEqOutside [(0xffcf70, 0xffcf80)] s u1 := by
    change MemEqOutside _ s (bEntry.res.st.toState s p1)
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [bEntry.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have out := hb _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> rintro rfl
    · exact (by decide : ¬((W 0xffcf78).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf78).toNat)) out
    · exact (by decide : ¬((W 0xffcf70).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf70).toNat)) out
  have hpkt_eq : packet = wordsLE descWords ++ wordsLE weightWords := by
    simp only [packet, descWords, weightWords, wordsLE, ← List.flatMap_append, List.take_append_drop]
  rw [hpkt_eq] at hpkt
  obtain ⟨hd0, hw0⟩ := split_data (b := 0xfffb60) hpkt (by rw [wordsLE_length, descWords_len]) (by rw [wordsLE_length, descWords_len])
  have hdesc1 : DataAt (wordsLE descWords) 0xfffb30 u1 :=
    DpBoot.keep_data hd0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, descWords_len]; decide)
  have hwt1 : DataAt (wordsLE weightWords) 0xfffb60 u1 :=
    DpBoot.keep_data hw0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, weightWords_len]; decide)
  have hsJ : Steps im u1 1 1 (u1.setPC (pcB + W (4 * 13))) := jA u1 hu1_pc
  have hdesc1' : DataAt (wordsLE descWords) 0xfffb30 (u1.setPC (pcB + W (4 * 13))) :=
    fun i hi => MachineState.getMem_setPC.trans (hdesc1 i hi)
  have hwt1' : DataAt (wordsLE weightWords) 0xfffb60 (u1.setPC (pcB + W (4 * 13))) :=
    fun i hi => MachineState.getMem_setPC.trans (hwt1 i hi)
  have hstats := expected_stats
  have hdrop0 : descWords.drop 0 = descWords := rfl
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x11⟩ :=
    tabs_run hcLoop (src := 0xfffb30) (by decide) (by decide) (by decide)
      6 0 0xffcf80 ⟨0, 0#64, 0⟩ (u1.setPC (pcB + W (4 * 13))) (by decide) rfl (by decide) (by decide)
      (by rw [hdrop0]; exact hstats.2.2.le)
      (by rw [hdrop0]; change 0xffcf80 + 4 * expectedCells.length ≤ 0xfff7b0; rw [hstats.1])
      hdesc1' hwt1' rfl
      (by simp [u1, MachineState.getReg_setPC, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, MachineState.getReg_setPC, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, MachineState.getReg_setPC, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, MachineState.getReg_setPC, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by intro h; exact absurd rfl h)
      (by simp [u1, MachineState.getReg_setPC, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval, W])
      (by simp [u1, MachineState.getReg_setPC, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntry.res, E.eval])
  have hsJ2 : Steps im u2 1 1 (u2.setPC pcF) := jB u2 hu2_pc
  let p3 := bFin.res.pc.eval (u2.setPC pcF) + (pcF - 0x1000#64)
  let t := bFin.res.st.toState (u2.setPC pcF) p3
  have hs3 : Steps im (u2.setPC pcF) 1 1 t := symRun_reloc bFin rfl hcF (u2.setPC pcF) rfl trivial
  have ht_pc : t.pc = pcF + 4#64 := by
    simp only [t, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bFin.res, E.eval]
    exact bv_reloc_pc0 pcF 4#64
  have ht_mem : ∀ q, t.getMem q = u2.getMem q := fun q =>
    (mem_toState_nil rfl (u2.setPC pcF) p3 q).trans MachineState.getMem_setPC
  have htot : Steps im s 23393 23393 t := by
    have h := (((hs1.trans hsJ).trans hsu2).trans hsJ2).trans hs3
    change Steps im s (13 + 1 + allResult.2.1 + 1 + 1) (13 + 1 + allResult.2.1 + 1 + 1) t at h
    rw [hstats.2.1] at h
    exact h
  have he2t : Emitted (u1.setPC (pcB + W (4 * 13))) t 0xffcf80 expectedCells := he2.congr ht_mem
  have ht_ranks : DataAt (serial expectedCells) 0xffcf80 t :=
    (serial_iff expectedCells (by decide) (by rw [hstats.1]; decide) (by rw [hstats.1])).mpr he2t.1
  have hf_ranks : MemEqOutside [(0xffcf80, 0xfff7b0)] (u1.setPC (pcB + W (4 * 13))) t := by
    have h := he2t.2
    rw [hstats.1] at h
    exact h.outside (by decide)
  have hu1_masks' : DataAt (part 6) 0xffcf70 (u1.setPC (pcB + W (4 * 13))) :=
    fun i hi => MachineState.getMem_setPC.trans (hu1_masks i hi)
  have ht_masks : DataAt (part 6) 0xffcf70 t :=
    DpBoot.keep_data hu1_masks' (fun q hq _ => hf_ranks q (by simp; omega)) (by rw [hm_len]; decide)
  have ht_out : MemEqOutside [(0xffcf70, 0xfff7b0)] s t := by
    intro q hq
    simp at hq
    exact (hf_ranks q (by simp; omega)).trans
      (MachineState.getMem_setPC.trans (hu1_out q (by simp; omega)))
  have ht_x8 : t.getReg .x8 = W 0xfffc90 := by
    simp only [t, SymState.toState_getReg, RegFile.get, BinOp.eval, bFin.res, E.eval,
      MachineState.getReg_setPC, hu2_x11, hdrop0]
    change W (0xfffb60 + 8 * allResult.2.2.idx) + 0#64 = W 0xfffc90
    rw [hstats.2.2, BitVec.add_zero]
  have ht_x9 : t.getReg .x9 = W 0xfff7b0 := by
    have h : t.getReg .x9 = (u2.setPC pcF).getReg .x9 :=
      (show RegsPreserved [.x8] (u2.setPC pcF) t from
        SymState.regsPreserved rfl (u2.setPC pcF) p3) .x9 (by decide)
    rw [h, MachineState.getReg_setPC, hu2_x9, hdrop0]
    change W (0xffcf80 + 4 * expectedCells.length) = W 0xfff7b0
    rw [hstats.1]
  exact ⟨t, htot, ht_pc, ht_masks, ht_ranks, ht_out, ht_x8, ht_x9⟩
def coreCode : List (BitVec 32) := sl 2 83
theorem coreCode_len : coreCode.length = 83 := rfl
theorem cw_install_core {im : Image} {pc : Word} {s : MachineState} {src : Nat}
    (hc : CodeAt im pc coreCode) (hp : s.pc = pc)
    (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7c0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    (hx8 : s.getReg .x8 = W (src - 16))
    (hm : DataAt (part 6) (src - 16) s)
    (hpkt : DataAt packet src s) :
    ∃ t, Steps im s 23389 23389 t ∧ t.pc = pc + 332#64 ∧
      DataAt (part 6) 0xffcf70 t ∧
      DataAt (serial expectedCells) 0xffcf80 t ∧
      MemEqOutside [(0xffcf70, 0xfff7b0)] s t ∧
      t.getReg .x8 = W (src + 352) ∧ t.getReg .x9 = W 0xfff7b0 := by
  have hm_mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hm_len : (part 6).length = 16 := by decide +kernel
  have hsub_eq (a n : Nat) (h : a + n ≤ 83) : ((coreCode.drop a).take n) = sl (2 + a) n := by
    simp only [coreCode, sl, List.drop_take, List.drop_drop, List.take_take]
    rw [min_eq_left (by omega)]
  have hcE : CodeAt im pc (sl 2 11) := by
    have h := CodeAt.sub hc 0 11 (by rw [coreCode_len]; decide)
    rw [hsub_eq 0 11 (by decide), Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hcLoop : CodeAt im ((pc - 8#64) + W (4 * 13)) (sl 13 71) := by
    have h := CodeAt.sub hc 11 71 (by rw [coreCode_len]; decide)
    rw [hsub_eq 11 71 (by decide)] at h
    have hpc : pc + BitVec.ofNat 64 (4 * 11) = (pc - 8#64) + W (4 * 13) := by simp only [W]; bv_omega
    rwa [hpc] at h
  have hob : bEntryCore.res.obligs s := by
    have ha0 : (W (src - 16)).toNat = src - 16 := bv_ofNat_toNat_of_lt (by omega)
    have ha8 : (W (src - 16) + 8#64).toNat = src - 8 := by
      rw [show (8#64 : Word) = W 8 from rfl, add_small, bv_ofNat_toNat_of_lt (by omega)]; omega
    have h0 : accessValid (W (src - 16)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [ha0]; omega) (by rw [ha0]; omega)
    have h8 : accessValid (W (src - 16) + 8#64) 8 = true :=
      accessValid_of_nat _ 8 (by rw [ha8]; omega) (by rw [ha8]; omega)
    simp only [bEntryCore.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx8, BitVec.add_zero, h0, h8]
    decide
  let p1 := bEntryCore.res.pc.eval s + (pc - 0x1000#64)
  let u1 := bEntryCore.res.st.toState s p1
  have hs1 : Steps im s 11 11 u1 := symRun_reloc bEntryCore rfl hcE s hp hob
  have hu1_pc : u1.pc = (pc - 8#64) + W (4 * 13) := by
    simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bEntryCore.res, E.eval, W]
    bv_omega
  have hu1_masks : DataAt (part 6) 0xffcf70 u1 := by
    intro i hi
    rw [hm_len] at hi
    have h8eq : W (src - 16) + 8#64 = W (src - 16 + 8 * 1) := by
      rw [show (8#64 : Word) = W 8 from rfl, add_small]
    have i2 : i = 0 ∨ i = 1 := by omega
    rcases i2 with rfl | rfl
    · simp only [u1, SymState.toState_getMem, bEntryCore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        UnOp.eval, LoadKind.fromWord, hx8, BitVec.add_zero, ↓reduceIte]
      exact hm 0 (by rw [hm_len]; decide)
    · simp only [u1, SymState.toState_getMem, bEntryCore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        UnOp.eval, LoadKind.fromWord, hx8, h8eq, ↓reduceIte]
      exact hm 1 (by rw [hm_len]; decide)
  have hu1_out : MemEqOutside [(0xffcf70, 0xffcf80)] s u1 := by
    change MemEqOutside _ s (bEntryCore.res.st.toState s p1)
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [bEntryCore.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have out := hb _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> rintro rfl
    · exact (by decide : ¬((W 0xffcf78).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf78).toNat)) out
    · exact (by decide : ¬((W 0xffcf70).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf70).toNat)) out
  have hpkt_eq : packet = wordsLE descWords ++ wordsLE weightWords := by
    simp only [packet, descWords, weightWords, wordsLE, ← List.flatMap_append, List.take_append_drop]
  rw [hpkt_eq] at hpkt
  obtain ⟨hd0, hw0⟩ := split_data (b := src + 48) hpkt (by rw [wordsLE_length, descWords_len]) (by rw [wordsLE_length, descWords_len])
  have hdesc1 : DataAt (wordsLE descWords) src u1 :=
    DpBoot.keep_data hd0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, descWords_len]; omega)
  have hwt1 : DataAt (wordsLE weightWords) (src + 48) u1 :=
    DpBoot.keep_data hw0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, weightWords_len]; omega)
  have hu1_x8 : u1.getReg .x8 = W (src + 8 * 0) := by
    simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntryCore.res, E.eval, hx8]
    rw [show (16#64 : Word) = W 16 from rfl, add_small]; exact W_congr (by omega)
  have hu1_x10 : u1.getReg .x10 = W (src + 48) := by
    simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntryCore.res, E.eval, hx8]
    rw [show (64#64 : Word) = W 64 from rfl, add_small]
    exact W_congr (by omega)
  have hu1_x11 : u1.getReg .x11 = W (src + 48 + 8 * 0) := by
    simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntryCore.res, E.eval, hx8]
    rw [show (64#64 : Word) = W 64 from rfl, add_small]
    exact W_congr (by omega)
  have hstats := expected_stats
  have hdrop0 : descWords.drop 0 = descWords := rfl
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x11⟩ :=
    tabs_run hcLoop (src := src) hsrc_al (by omega) hsrc_hi
      6 0 0xffcf80 ⟨0, 0#64, 0⟩ u1 (by decide) rfl (by decide) (by decide)
      (by rw [hdrop0]; exact hstats.2.2.le)
      (by rw [hdrop0]; change 0xffcf80 + 4 * expectedCells.length ≤ 0xfff7b0; rw [hstats.1])
      hdesc1 hwt1 hu1_pc hu1_x8
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntryCore.res, E.eval, W])
      hu1_x10 hu1_x11
      (by intro h; exact absurd rfl h)
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntryCore.res, E.eval, W])
      (by simp [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bEntryCore.res, E.eval])
  have hcF : CodeAt im ((pc - 8#64) + W (4 * 84)) (sl 84 1) := by
    have h := CodeAt.sub hc 82 1 (by rw [coreCode_len])
    rw [hsub_eq 82 1 (by decide)] at h
    have hpc : pc + BitVec.ofNat 64 (4 * 82) = (pc - 8#64) + W (4 * 84) := by simp only [W]; bv_omega
    rwa [hpc] at h
  let p3 := bFin.res.pc.eval u2 + (((pc - 8#64) + W (4 * 84)) - 0x1000#64)
  let t := bFin.res.st.toState u2 p3
  have hs3 : Steps im u2 1 1 t := symRun_reloc bFin rfl hcF u2 hu2_pc trivial
  have ht_pc : t.pc = pc + 332#64 := by
    simp only [t, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bFin.res, E.eval, W]
    bv_omega
  have ht_mem : ∀ q, t.getMem q = u2.getMem q := mem_toState_nil rfl u2 p3
  have htot : Steps im s 23389 23389 t := by
    have h := (hs1.trans hsu2).trans hs3
    change Steps im s (11 + allResult.2.1 + 1) (11 + allResult.2.1 + 1) t at h
    rw [hstats.2.1] at h
    exact h
  have he2t : Emitted u1 t 0xffcf80 expectedCells := he2.congr ht_mem
  have ht_ranks : DataAt (serial expectedCells) 0xffcf80 t :=
    (serial_iff expectedCells (by decide) (by rw [hstats.1]; decide) (by rw [hstats.1])).mpr he2t.1
  have hf_ranks : MemEqOutside [(0xffcf80, 0xfff7b0)] u1 t := by
    have h := he2t.2
    rw [hstats.1] at h
    exact h.outside (by decide)
  have ht_masks : DataAt (part 6) 0xffcf70 t :=
    DpBoot.keep_data hu1_masks (fun q hq _ => hf_ranks q (by simp; omega)) (by rw [hm_len]; decide)
  have ht_out : MemEqOutside [(0xffcf70, 0xfff7b0)] s t := by
    intro q hq
    simp at hq
    exact (hf_ranks q (by simp; omega)).trans (hu1_out q (by simp; omega))
  have ht_x8 : t.getReg .x8 = W (src + 352) := by
    simp only [t, SymState.toState_getReg, RegFile.get, BinOp.eval, bFin.res, E.eval, hu2_x11, hdrop0]
    change W (src + 48 + 8 * allResult.2.2.idx) = W (src + 352)
    rw [hstats.2.2]
  have ht_x9 : t.getReg .x9 = W 0xfff7b0 := by
    have h : t.getReg .x9 = u2.getReg .x9 := (show RegsPreserved [.x8] u2 t from SymState.regsPreserved rfl u2 p3) .x9 (by decide)
    rw [h, hu2_x9, hdrop0]
    change W (0xffcf80 + 4 * expectedCells.length) = W 0xfff7b0
    rw [hstats.1]
  exact ⟨t, htot, ht_pc, ht_masks, ht_ranks, ht_out, ht_x8, ht_x9⟩

/-! ## Wave 5I: Shared relocatable 60-word `vloop60` and 76-word `coreCode76` -/

def Clean (s : MachineState) (d : Nat) :=
  ∀ i, i % 4 = 0 → d ≤ i → i + 4 ≤ 0xfff7b0 → RankBoot.read s i = 0#32

private theorem desc_order60 : ∀ i < 6,
    (decodeDesc (descWords.getD i 0)).c0 < (decodeDesc (descWords.getD i 0)).E := by decide +kernel

private theorem flags_lt4 : ∀ i < 6,
    (decodeDesc (descWords.getD i 0)).flags < 4 := by decide +kernel

private theorem pad5_zero :
    ((decodeDesc (descWords.getD 5 0)).flags / 2) % 2 = 0 := by decide +kernel

def vloop60 : List (BitVec 32) := [0x00044d03#32, 0x00144783#32, 0x00244803#32, 0x00344883#32, 0x00444903#32, 0x00544983#32, 0x00644a03#32, 0x00744b03#32, 0x00100293#32, 0x01429ab3#32, 0xfffa8a93#32, 0x001b7293#32, 0x00028e63#32, 0x00046283#32, 0x0054a023#32, 0x050012b7#32, 0x90428293#32, 0x0054a223#32, 0x01048493#32, 0x00000b93#32, 0x41790e33#32, 0x00078d93#32, 0x01c7c463#32, 0x000e0d93#32, 0x00000c13#32, 0x418e0eb3#32, 0x411e8cb3#32, 0x000cd463#32, 0x00000c93#32, 0x00080393#32, 0x01d84463#32, 0x000e8393#32, 0x0793c063#32, 0x008c1293#32, 0x005bef33#32, 0x010c9293#32, 0x005f6f33#32, 0x419e82b3#32, 0x01829293#32, 0x005f6f33#32, 0x0146d863#32, 0x0005b603#32, 0x00858593#32, 0x04000693#32, 0x015672b3#32, 0x013282b3#32, 0x01465633#32, 0x414686b3#32, 0x00028a63#32, 0x01e4a023#32, 0x00448493#32, 0xfff28293#32, 0xfe029ae3#32, 0x01ff0f33#32, 0x001c8c93#32, 0xfd93d2e3#32, 0x001c0c13#32, 0xf98dd0e3#32, 0x001b8b93#32, 0xf77d52e3#32]
theorem vloop60_len : vloop60.length = 60 := rfl

def dInit60 : List (BitVec 32) := [0x00000b93#32]
shrincs_block bVI60 := symRun {} dInit60 0x1000#64 1
shrincs_block bVM60 := symRun {} ((vloop60.drop 8).take 5) 0x1000#64 5

private theorem vloop60_fetch {im : Image} {pcL : Word} (hc : CodeAt im pcL vloop60)
    {s : MachineState} (i : Nat) (hi : i < 31) (hpc : s.pc = (pcL - W (4 * 13)) + W (4 * i))
    (hlo : 14 ≤ i := by decide) (hn : i ≠ 25 := by decide) :
    fetch im s = decodeInstruction (code[i]'(by rw [code_len]; omega)) := by
  have e : ∀ j < 31, 14 ≤ j → j ≠ 25 → vloop60[j - 13]? = code[j]? := by decide +kernel
  have look := (e i hi hlo hn).trans (List.getElem?_eq_getElem (by rw [code_len]; omega))
  apply CodeAt.fetch_at hc (i - 13) _ look s
  rw [hpc]
  have h1 : (pcL - W (4 * 13)) + W (4 * i) = pcL + BitVec.ofNat 64 (4 * (i - 13)) := by
    simp only [W]; bv_omega
  exact h1

theorem vprefix60W (ds : List Nat) (wt : List Nat) (off : Nat) (hw : wt.length ≤ 38) (ho : off ≤ 48) (oa : off % 8 = 0)
    (hdlen : ds.length ≤ 6)
    (vd : ∀ j < ds.length, ValidDesc (decodeDesc (ds.getD j 0)))
    (ord : ∀ j < ds.length, (decodeDesc (ds.getD j 0)).c0 ≤ (decodeDesc (ds.getD j 0)).E)
    {im : Image} {pcL : Word} (hc : CodeAt im pcL vloop60)
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    {ti dst : Nat} {bs : BitSt} {s : MachineState}
    (hti : ti < ds.length) (hav : bs.avail ≤ 64) (hd : dst % 4 = 0)
    (hidx : (runTabW wt (ds.getD ti 0) bs).2.2.idx ≤ wt.length)
    (hdst : dst + 4 * (runTabW wt (ds.getD ti 0) bs).1.length ≤ 0xfff7b0)
    (hdesc : DataAt (wordsLE ds) src s)
    (hwt : DataAt (wordsLE wt) (src + off) s)
    (blank : (decodeDesc (ds.getD ti 0)).flags % 2 = 1 → Clean s dst) (hpc : s.pc = pcL)
    (hx8 : s.getReg .x8 = W (src + 8 * ti))
    (hx9 : s.getReg .x9 = W dst)
    (hx10 : s.getReg .x10 = W (src + off))
    (hx11 : s.getReg .x11 = W (src + off + 8 * bs.idx))
    (hx12 : bs.avail ≠ 0 → s.getReg .x12 = bs.buf)
    (hx13 : s.getReg .x13 = W bs.avail)
    (hx31 : s.getReg .x31 = 0xffffffffff010000#64) :
    let w := ds.getD ti 0
    let td := decodeDesc w
    let capOut := if td.flags % 2 = 1 then capCells td else []
    let capCost := if td.flags % 2 = 1 then 19 else 13
    let d0max := min td.c0 td.E
    let r0 := runD0W wt td 0 (d0max + 1) bs
    let cost := capCost + 1 + r0.2.1
    ∃ u, Steps im s cost cost u ∧ u.pc = pcL + 240#64 ∧
      Emitted s u dst (capOut ++ r0.1) ∧
      u.getReg .x9 = W (dst + 4 * capOut.length + 4 * r0.1.length) ∧
      u.getReg .x11 = W (src + off + 8 * r0.2.2.idx) ∧
      (r0.2.2.avail ≠ 0 → u.getReg .x12 = r0.2.2.buf) ∧
      u.getReg .x13 = W r0.2.2.avail ∧
      u.getReg .x8 = W (src + 8 * ti) ∧
      u.getReg .x10 = W (src + off) ∧
      u.getReg .x31 = 0xffffffffff010000#64 ∧
      u.getReg .x22 = W td.flags ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x17 = W td.c3 := by
  let pc := pcL - W (4 * 13)
  have hpcL : pc + W (4 * 13) = pcL := by simp only [pc, W]; bv_omega
  have hpc' : s.pc = pc + W (4 * 13) := hpc.trans hpcL.symm
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  set w := ds.getD ti 0
  set td := decodeDesc w
  have hvd : ValidDesc td := vd ti hti
  have hvd' := hvd
  obtain ⟨hc0, hc1, hc2, hc3, hE, hbw, hbits1, hbits8, hfl⟩ := hvd
  have h8lbu :
      ∃ u1, Steps im s 8 8 u1 ∧ u1.pc = pc + W (4 * 21) ∧
        (∀ q, u1.getMem q = s.getMem q) ∧
        u1.getReg .x26 = W td.c0 ∧ u1.getReg .x15 = W td.c1 ∧
        u1.getReg .x16 = W td.c2 ∧ u1.getReg .x17 = W td.c3 ∧
        u1.getReg .x18 = W td.E ∧ u1.getReg .x19 = W td.bw ∧
        u1.getReg .x20 = W td.bits ∧ u1.getReg .x22 = W td.flags ∧
        RegsPreserved [.x26, .x15, .x16, .x17, .x18, .x19, .x20, .x22] s u1 := by
    have hb := fun j (hj : j < 8) =>
      dataAt_byte hdesc hsrc_al (i := ti) (j := j) hti hj (by omega)
    have hf0 : fetch im s = some (.base (.LBU .x26 .x8 0#12)) := by
      rw [CodeAt.fetch_at hc 0 0x00044d03#32 rfl s (by rw [hpc]; simp)]; rfl
    have ha0 : s.getReg .x8 + signExtend12 0#12 = W (src + 8 * ti + 0) := by
      rw [hx8]; simp [signExtend12, W]
    have hs0_st := step_lbu hf0 ha0 (by omega)
    set st1 := (s.setReg .x26 ((s.getByte (W (src + 8 * ti + 0))).zeroExtend 64)).setPC (s.pc + 4)
    have s0_pc : st1.pc = pc + W (4 * 14) := by simp only [st1, MachineState.setPC, hpc', W]; bv_omega
    have s0_m : ∀ q, st1.getMem q = s.getMem q := fun _ => rfl
    have s0_r26 : st1.getReg .x26 = W ((w / 2 ^ (8 * 0)) % 256) := by
      rw [getReg_setPC_setReg_eq s .x26 _ _ (by decide)]; exact hb 0 (by decide)
    have s0_ne : ∀ r, r ≠ .x26 → st1.getReg r = s.getReg r := fun r hne =>
      MachineState.getReg_setReg_ne s .x26 r _ hne.symm
    have hstep (k : Nat) (rd : Reg) (off : BitVec 12) (j : Nat) (st : MachineState)
        (hrd : rd ≠ .x0) (hk : k < 21) (hlo : 14 ≤ k)
        (hdec : decodeInstruction (code[k]'(by rw [code_len]; exact Nat.lt_trans hk (by decide : 21 < 85))) = some (.base (.LBU rd .x8 off)))
        (hj : j < 8) (hoff : signExtend12 off = W j)
        (hstp : st.pc = pc + W (4 * k)) (hst8 : st.getReg .x8 = W (src + 8 * ti))
        (hstm : ∀ q, st.getMem q = s.getMem q) :
        let st' := (st.setReg rd ((st.getByte (W (src + 8 * ti + j))).zeroExtend 64)).setPC (st.pc + 4)
        Steps im st 1 1 st' ∧ st'.pc = pc + W (4 * (k + 1)) ∧
          (∀ q, st'.getMem q = s.getMem q) ∧
          st'.getReg rd = W ((w / 2 ^ (8 * j)) % 256) ∧
          (∀ r, r ≠ rd → st'.getReg r = st.getReg r) := by
      have hf : fetch im st = some (.base (.LBU rd .x8 off)) := by
        rw [vloop60_fetch hc k (by omega) hstp hlo (by omega), hdec]
      have haddr : st.getReg .x8 + signExtend12 off = W (src + 8 * ti + j) := by
        rw [hst8, hoff]; simp only [W, ← BitVec.ofNat_add]
      have h1 := step_lbu hf haddr (by omega)
      refine ⟨h1, ?_, fun q => by simpa [MachineState.setPC, MachineState.setReg, MachineState.getMem] using hstm q, ?_, ?_⟩
      · simp only [MachineState.setPC, hstp, W]; bv_omega
      · rw [getReg_setPC_setReg_eq st rd _ _ hrd,
          show st.getByte (W (src + 8 * ti + j)) = s.getByte (W (src + 8 * ti + j)) by
            simp [MachineState.getByte, hstm]]
        exact hb j hj
      · intro r hne; change (st.setReg rd _).getReg r = st.getReg r
        exact MachineState.getReg_setReg_ne st rd r _ hne.symm
    have s1 := hstep 14 .x15 1#12 1 st1 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s0_pc (by rw [s0_ne _ (by decide)]; exact hx8) s0_m
    set st2 := _
    have s2 := hstep 15 .x16 2#12 2 st2 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s1.2.1 (by rw [s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s1.2.2.1
    set st3 := _
    have s3 := hstep 16 .x17 3#12 3 st3 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s2.2.1 (by rw [s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s2.2.2.1
    set st4 := _
    have s4 := hstep 17 .x18 4#12 4 st4 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s3.2.1 (by rw [s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s3.2.2.1
    set st5 := _
    have s5 := hstep 18 .x19 5#12 5 st5 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s4.2.1 (by rw [s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s4.2.2.1
    set st6 := _
    have s6 := hstep 19 .x20 6#12 6 st6 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s5.2.1 (by rw [s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s5.2.2.1
    set st7 := _
    have s7 := hstep 20 .x22 7#12 7 st7 (by decide) (by decide) (by decide) rfl (by decide) (by decide) s6.2.1 (by rw [s6.2.2.2.2 _ (by decide), s5.2.2.2.2 _ (by decide), s4.2.2.2.2 _ (by decide), s3.2.2.2.2 _ (by decide), s2.2.2.2.2 _ (by decide), s1.2.2.2.2 _ (by decide), s0_ne _ (by decide)]; exact hx8) s6.2.2.1
    set st8 := _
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
      have hn : r ≠ .x26 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x22 := by simp at hr; exact hr
      rw [s7.2.2.2.2 r hn.2.2.2.2.2.2.2, s6.2.2.2.2 r hn.2.2.2.2.2.2.1, s5.2.2.2.2 r hn.2.2.2.2.2.1,
          s4.2.2.2.2 r hn.2.2.2.2.1, s3.2.2.2.2 r hn.2.2.2.1, s2.2.2.2.2 r hn.2.2.1,
          s1.2.2.2.2 r hn.2.1, s0_ne r hn.1]
  obtain ⟨u1, hsu1, hu1_pc, hu1_mem, hu1_26, hu1_15, hu1_16, hu1_17, hu1_18, hu1_19, hu1_20, hu1_22, hu1_rp⟩ := h8lbu
  set capOut := if td.flags % 2 = 1 then capCells td else []
  set capCost := if td.flags % 2 = 1 then 19 else 13
  have hcap :
      ∃ u2, Steps im s capCost capCost u2 ∧ u2.pc = pc + W (4 * 32) ∧
        Emitted s u2 dst capOut ∧
        u2.getReg .x9 = W (dst + 4 * capOut.length) ∧
        u2.getReg .x21 = W (2 ^ td.bits - 1) ∧
        RegsPreserved [.x5, .x9, .x21] u1 u2 := by
    have hcM : CodeAt im (pc + W (4 * 21)) ((vloop60.drop 8).take 5) := by
      have h := CodeAt.sub hc 8 5 (by decide)
      rwa [show pcL + BitVec.ofNat 64 (4 * 8) = pc + W (4 * 21) by simp only [pc, W]; bv_omega] at h
    let pm := bVM60.res.pc.eval u1 + ((pc + W (4 * 21)) - 0x1000#64)
    let um := bVM60.res.st.toState u1 pm
    have hsm : Steps im u1 5 5 um := symRun_reloc bVM60 rfl hcM u1 hu1_pc trivial
    have hum_mem : ∀ q, um.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u1 pm q).trans (hu1_mem q)
    have hum_x21 : um.getReg .x21 = W (2 ^ td.bits - 1) := by
      simp only [um, SymState.toState_getReg, RegFile.get, BinOp.eval, bVM60.res, E.eval, hu1_20]
      exact bv_sll_one_sub td.bits hbits1 hbits8
    have hum_rp : RegsPreserved [.x5, .x21] u1 um := SymState.regsPreserved rfl u1 _
    have hand1 : (u1.getReg .x22 &&& 1#64 == 0#64) = decide (td.flags % 2 = 0) := by
      rw [hu1_22, show (1#64 : Word) = W (2 ^ 1 - 1) from rfl, bv_and_mask _ 1 (by decide),
          bv_ofNat_toNat_of_lt (by omega)]
      rw [show (2 : Nat) ^ 1 = 2 from rfl]; rcases (by omega : td.flags % 2 = 0 ∨ td.flags % 2 = 1) with h | h <;> rw [h] <;> decide
    by_cases hfl1 : td.flags % 2 = 1
    · have hco : capOut = capCells td := if_pos hfl1
      have hcc : capCost = 19 := if_pos hfl1
      have hum_pc : um.pc = pc + W (4 * 26) := by
        simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVM60.res, E.eval, hand1,
          decide_eq_false (by omega : ¬(td.flags % 2 = 0)), Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 21 5
      have hum_x8 : um.getReg .x8 = W (src + 8 * ti) :=
        (hum_rp .x8 (by decide)).trans ((hu1_rp .x8 (by decide)).trans hx8)
      have hum_x9 : um.getReg .x9 = W dst :=
        (hum_rp .x9 (by decide)).trans ((hu1_rp .x9 (by decide)).trans hx9)
      have hdstc : dst + 16 ≤ MEMORY_BYTES := by
        simp only [runTabW, if_pos hfl1, List.length_append, capCells] at hdst; omega
      have hf26 : fetch im um = some (.base (.LWU .x5 .x8 0#12)) := (vloop60_fetch hc 26 (by decide) hum_pc).trans rfl
      have hs26 := step_lwu hf26 (a := src + 8 * ti) (by rw [hum_x8]; simp [signExtend12, W]) (by omega) (by omega)
      set c1 := (um.setReg .x5 ((RankBoot.read um (src + 8 * ti)).zeroExtend 64)).setPC (um.pc + 4)
      have hc1_x5 : c1.getReg .x5 = (packWord td.c0 td.c1 td.c2 td.c3).zeroExtend 64 := by
        rw [getReg_setPC_setReg_eq um .x5 _ _ (by decide)]
        have hr : RankBoot.read um (src + 8 * ti) = RankBoot.read s (src + 8 * ti) := by
          simp [RankBoot.read, MachineState.getWord32, hum_mem]
        rw [hr, dataAt_low32 hdesc hsrc_al hti (by omega), decodeDesc_packWord w]
      have hc1_pc : c1.pc = pc + W (4 * 27) := by simp only [c1, MachineState.setPC, hum_pc, W]; bv_omega
      have hf27 : fetch im c1 = some (.base (.SW .x9 .x5 0#12)) := (vloop60_fetch hc 27 (by decide) hc1_pc).trans rfl
      have hs27 := step_sw hf27 (a := dst) (by rw [show c1.getReg .x9 = W dst from hum_x9]; simp [signExtend12, W]) hd (by omega)
      set c2 := (c1.setWord32 (W dst) ((c1.getReg .x5).truncate 32)).setPC (c1.pc + 4)
      have hc2_pc : c2.pc = pc + W (4 * 28) := by simp only [c2, MachineState.setPC, hc1_pc, W]; bv_omega
      have he_c2 : Emitted s c2 dst [packWord td.c0 td.c1 td.c2 td.c3] := by
        have ht : (c1.getReg .x5).truncate 32 = packWord td.c0 td.c1 td.c2 td.c3 := by
          rw [hc1_x5]; apply BitVec.eq_of_toNat_eq; simp
        have e := Emitted.one c1 (dst := dst) (packWord td.c0 td.c1 td.c2 td.c3) hd (by omega)
        exact e.congr2 (fun q => (hum_mem q).symm)
          (fun q => by simp [c2, MachineState.setPC, MachineState.getMem, ht])
      have hcCM : CodeAt im (pc + W (4 * 28)) (sl 28 2) := by
        have h := CodeAt.sub hc 15 2 (by decide)
        rw [show (vloop60.drop 15).take 2 = sl 28 2 by decide,
            show pcL + BitVec.ofNat 64 (4 * 15) = pc + W (4 * 28) by simp only [pc, W]; bv_omega] at h
        exact h
      let pc3 := bCapMid.res.pc.eval c2 + ((pc + W (4 * 28)) - 0x1000#64)
      let c3 := bCapMid.res.st.toState c2 pc3
      have hs28 : Steps im c2 2 2 c3 := symRun_reloc bCapMid rfl hcCM c2 hc2_pc trivial
      have hc3_pc : c3.pc = pc + W (4 * 30) := by
        simp only [c3, pc3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCapMid.res, E.eval]; exact rel_pc pc 28 2
      have hc3_x5 : c3.getReg .x5 = 0x05000904#64 := by
        simp only [c3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCapMid.res, E.eval]
      have hc3_rp : RegsPreserved [.x5] um c3 := by
        have h1 : RegsPreserved [.x5] c2 c3 := SymState.regsPreserved rfl c2 _
        intro r hr; have hne : r ≠ .x5 := by simp at hr; exact hr
        exact (h1 r hr).trans (MachineState.getReg_setReg_ne um .x5 r _ hne.symm)
      have hf30 : fetch im c3 = some (.base (.SW .x9 .x5 4#12)) := (vloop60_fetch hc 30 (by decide) hc3_pc).trans rfl
      have hs30 := step_sw hf30 (a := dst + 4) (by
        rw [(hc3_rp .x9 (by decide)).trans hum_x9]; simp [signExtend12, W, ← BitVec.ofNat_add]) (by omega) (by omega)
      set c4 := (c3.setWord32 (W (dst + 4)) ((c3.getReg .x5).truncate 32)).setPC (c3.pc + 4)
      have hc4_pc : c4.pc = pc + W (4 * 31) := by simp only [c4, MachineState.setPC, hc3_pc, W]; bv_omega
      have hcCE : CodeAt im (pc + W (4 * 31)) (sl 33 1) := by
        have h := CodeAt.sub hc 18 1 (by decide)
        rw [show (vloop60.drop 18).take 1 = sl 33 1 by decide,
            show pcL + BitVec.ofNat 64 (4 * 18) = pc + W (4 * 31) by simp only [pc, W]; bv_omega] at h
        exact h
      let p2 := bCapEnd.res.pc.eval c4 + ((pc + W (4 * 31)) - 0x1000#64)
      let u2 := bCapEnd.res.st.toState c4 p2
      have hs33 : Steps im c4 1 1 u2 := symRun_reloc bCapEnd rfl hcCE c4 hc4_pc trivial
      have hu2_pc : u2.pc = pc + W (4 * 32) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCapEnd.res, E.eval]; exact rel_pc pc 31 1
      have he_all : Emitted s u2 dst (capCells td) := by
        have e2 : Emitted c3 c4 (dst + 4) [0x05000904#32] := by
          have ht : (c3.getReg .x5).truncate 32 = 0x05000904#32 := by rw [hc3_x5]; rfl
          have e := Emitted.one c3 (dst := dst + 4) 0x05000904#32 (by omega) (by omega)
          exact e.congr2 (fun _ => rfl) (fun q => by simp [c4, MachineState.setPC, MachineState.getMem, ht])
        have e12 := (he_c2.congr (mem_toState_nil rfl c2 pc3)).append e2 hd (by simp; omega)
        have pad : Emitted c4 c4 (dst + 8) [0#32, 0#32] := by
          refine ⟨?_, ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩
          intro i hi
          rw [List.length_cons, List.length_cons, List.length_nil] at hi
          have hbound : dst + 16 ≤ 0xfff7b0 := by
            change dst + 4 * ((capOut ++ _) ++ _).length ≤ 0xfff7b0 at hdst
            rw [hco, List.length_append, List.length_append] at hdst
            simp only [capCells, List.length_cons, List.length_nil] at hdst; omega
          have hh := e12.2.slot (dst + 8 + 4 * i) (by omega) (by omega) (Or.inr (by simp))
          rw [hh, blank hfl1 _ (by omega) (by omega) (by omega)]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
        exact (e12.append pad hd (by simp; omega)).congr (mem_toState_nil rfl c4 p2)
      have hu2_rp : RegsPreserved [.x5, .x9, .x21] u1 u2 := by
        have ha : RegsPreserved [.x9] c4 u2 := SymState.regsPreserved rfl c4 _
        intro r hr; have hne : r ≠ .x5 ∧ r ≠ .x9 ∧ r ≠ .x21 := by simp at hr; exact hr
        exact (ha r (by simp [hne.2.1])).trans ((hc3_rp r (by simp [hne.1])).trans (hum_rp r (by simp [hne.1, hne.2.2])))
      have hu2_x9 : u2.getReg .x9 = W (dst + 16) := by
        simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bCapEnd.res, E.eval]
        rw [show c4.getReg .x9 = W dst from (hc3_rp .x9 (by decide)).trans hum_x9]
        exact add_small dst 16
      have hu2_x21 : u2.getReg .x21 = W (2 ^ td.bits - 1) := by
        have ha : RegsPreserved [.x9] c4 u2 := SymState.regsPreserved rfl c4 _
        exact (ha .x21 (by decide)).trans ((hc3_rp .x21 (by decide)).trans hum_x21)
      rw [hco, hcc]
      refine ⟨u2, (((((hsu1.trans hsm).trans hs26).trans hs27).trans hs28).trans hs30).trans hs33,
        hu2_pc, he_all, by simpa [capCells] using hu2_x9, hu2_x21, hu2_rp⟩
    · have hco : capOut = [] := if_neg hfl1
      have hcc : capCost = 13 := if_neg hfl1
      have hum_pc : um.pc = pc + W (4 * 32) := by
        simp only [um, pm, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVM60.res, E.eval, hand1,
          decide_eq_true (by omega : td.flags % 2 = 0), ↓reduceIte]
        exact rel_pc pc 21 11
      rw [hco, hcc]
      refine ⟨um, hsu1.trans hsm, hum_pc, (Emitted.nil s dst).congr hum_mem, ?_, hum_x21,
        rp_sub hum_rp (by decide)⟩
      · simpa using (hum_rp .x9 (by decide)).trans ((hu1_rp .x9 (by decide)).trans hx9)
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x21, hu2_rp⟩ := hcap
  set d0max := min td.c0 td.E
  have hd0i :
      ∃ u3, Steps im u2 1 1 u3 ∧ u3.pc = (pcL - W (4 * 18)) + W (4 * 38) ∧
        (∀ q, u3.getMem q = u2.getMem q) ∧
        u3.getReg .x26 = W d0max ∧ u3.getReg .x23 = W 0 ∧
        RegsPreserved [.x23] u2 u3 := by
    have hc0A : CodeAt im (pc + W (4 * 32)) dInit60 := by
      have h := CodeAt.sub hc 19 1 (by decide)
      rw [show (vloop60.drop 19).take 1 = dInit60 by decide,
          show pcL + BitVec.ofNat 64 (4 * 19) = pc + W (4 * 32) by simp only [pc, W]; bv_omega] at h
      exact h
    let p3 := bVI60.res.pc.eval u2 + ((pc + W (4 * 32)) - 0x1000#64)
    let u3 := bVI60.res.st.toState u2 p3
    have hs : Steps im u2 1 1 u3 := symRun_reloc bVI60 rfl hc0A u2 hu2_pc trivial
    have hu3_rp : RegsPreserved [.x23] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu2_26 : u2.getReg .x26 = W td.c0 := (hu2_rp .x26 (by decide)).trans hu1_26
    have hlt : td.c0 ≤ td.E := ord ti hti
    refine ⟨u3, hs, ?_, fun q => mem_toState_nil rfl u2 p3 q, ?_, rfl, hu3_rp⟩
    · simp only [u3, p3, SymState.toState_pc, bVI60.res, E.eval, pc, W]; bv_omega
    · rw [hu3_rp .x26 (by decide), show d0max = td.c0 from Nat.min_eq_left hlt]; exact hu2_26
  obtain ⟨u3, hsu3, hu3_pc, hu3_mem, hu3_x26, hu3_x23, hu3_rp⟩ := hd0i
  set r0 := runD0W wt td 0 (d0max + 1) bs
  have hdst0 : dst + 4 * capOut.length + 4 * r0.1.length ≤ 0xfff7b0 := by
    change dst + 4 * ((capOut ++ r0.1) ++ (if (td.flags / 2) % 2 = 1 then [0#32] else [])).length ≤ 0xfff7b0 at hdst
    simp only [List.length_append] at hdst; omega
  have hwt3 : DataAt (wordsLE wt) (src + off) u3 :=
    (he2.congr hu3_mem).keep_data hwt (by omega) (by rw [wordsLE_length]; omega)
  have hu3_14_22 : RegsPreserved [.x5, .x9, .x21, .x23] u1 u3 :=
    rp_sub (rp_trans hu2_rp hu3_rp) (by decide)
  have hu3_s : RegsPreserved [.x5, .x9, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x26] s u3 :=
    rp_sub (rp_trans hu1_rp hu3_14_22) (by decide)
  have hcD0 : CodeAt im ((pcL - W (4 * 18)) + W (4 * 38)) (sl 38 40) := by
    have h := CodeAt.sub hc 20 40 (by decide)
    rw [show (vloop60.drop 20).take 40 = sl 38 40 by decide,
        show pcL + BitVec.ofNat 64 (4 * 20) = (pcL - W (4 * 18)) + W (4 * 38) by simp only [W]; bv_omega] at h
    exact h
  obtain ⟨u4, hsu4, hu4_pc, he4, hu4_x9, hu4_x11, hu4_x12, hu4_x13, hu4_rp⟩ :=
    d0_run wt off hw ho oa (pc := pcL - W (4 * 18)) hcD0 hsrc_al hsrc_lo hsrc_hi hvd' (d0max + 1) 0 (dst + 4 * capOut.length) bs u3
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
  have hu4_pc' : u4.pc = pcL + 240#64 := by
    rw [hu4_pc]; simp only [W]; bv_omega
  have he24 : Emitted s u4 dst (capOut ++ r0.1) := (he2.congr hu3_mem).append he4 hd (by omega)
  have hu4_x22 : u4.getReg .x22 = W td.flags :=
    (hu4_rp .x22 (by decide)).trans ((hu3_14_22 .x22 (by decide)).trans hu1_22)
  have hu4_x8 : u4.getReg .x8 = W (src + 8 * ti) :=
    (hu4_rp .x8 (by decide)).trans ((hu3_s .x8 (by decide)).trans hx8)
  have hu4_x10 : u4.getReg .x10 = W (src + off) :=
    (hu4_rp .x10 (by decide)).trans ((hu3_s .x10 (by decide)).trans hx10)
  have hu4_x31 : u4.getReg .x31 = 0xffffffffff010000#64 :=
    (hu4_rp .x31 (by decide)).trans ((hu3_s .x31 (by decide)).trans hx31)
  exact ⟨u4, (hsu2.trans hsu3).trans hsu4, hu4_pc', he24, hu4_x9, hu4_x11, hu4_x12, hu4_x13,
    hu4_x8, hu4_x10, hu4_x31, hu4_x22,
    (hu4_rp .x2 (by decide)).trans (hu3_s .x2 (by decide)),
    (hu4_rp .x17 (by decide)).trans ((hu3_14_22 .x17 (by decide)).trans hu1_17)⟩

theorem vprefix60 {im : Image} {pcL : Word} (hc : CodeAt im pcL vloop60)
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    {ti dst : Nat} {bs : BitSt} {s : MachineState}
    (hti : ti < 6) (hav : bs.avail ≤ 64) (hd : dst % 4 = 0)
    (hidx : (runTab (descWords.getD ti 0) bs).2.2.idx ≤ 38)
    (hdst : dst + 4 * (runTab (descWords.getD ti 0) bs).1.length ≤ 0xfff7b0)
    (hdesc : DataAt (wordsLE descWords) src s)
    (hwt : DataAt (wordsLE weightWords) (src + 48) s)
    (blank : Clean s dst) (hpc : s.pc = pcL)
    (hx8 : s.getReg .x8 = W (src + 8 * ti))
    (hx9 : s.getReg .x9 = W dst)
    (hx10 : s.getReg .x10 = W (src + 48))
    (hx11 : s.getReg .x11 = W (src + 48 + 8 * bs.idx))
    (hx12 : bs.avail ≠ 0 → s.getReg .x12 = bs.buf)
    (hx13 : s.getReg .x13 = W bs.avail)
    (hx31 : s.getReg .x31 = 0xffffffffff010000#64) :
    let w := descWords.getD ti 0
    let td := decodeDesc w
    let capOut := if td.flags % 2 = 1 then capCells td else []
    let capCost := if td.flags % 2 = 1 then 19 else 13
    let d0max := min td.c0 td.E
    let r0 := runD0 td 0 (d0max + 1) bs
    let cost := capCost + 1 + r0.2.1
    ∃ u, Steps im s cost cost u ∧ u.pc = pcL + 240#64 ∧
      Emitted s u dst (capOut ++ r0.1) ∧
      u.getReg .x9 = W (dst + 4 * capOut.length + 4 * r0.1.length) ∧
      u.getReg .x11 = W (src + 48 + 8 * r0.2.2.idx) ∧
      (r0.2.2.avail ≠ 0 → u.getReg .x12 = r0.2.2.buf) ∧
      u.getReg .x13 = W r0.2.2.avail ∧
      u.getReg .x8 = W (src + 8 * ti) ∧
      u.getReg .x10 = W (src + 48) ∧
      u.getReg .x31 = 0xffffffffff010000#64 ∧
      u.getReg .x22 = W td.flags := by
  obtain ⟨u,a,b,c,d,e,f,g,h,i,j,k,_,_⟩ :=
    vprefix60W descWords weightWords 48 (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) descWords_valid (fun z hz => (desc_order60 z hz).le)
      hc hsrc_al hsrc_lo hsrc_hi (ti:=ti) (bs:=bs) hti hav hd hidx hdst hdesc hwt
      (fun _ => blank) hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
  exact ⟨u,a,b,c,d,e,f,g,h,i,j,k⟩
def vloadSg : List (BitVec 32) := [
  0x00ffd4b7#32, 0xf8048493#32, 0xff043283#32, 0xff843303#32, 0xfe54b823#32,
  0xfe64bc23#32, 0x03040513#32, 0x03040593#32, 0x00000693#32, 0xff010fb7#32]
def vfootSg : List (BitVec 32) := [
  0x002b7293#32, 0x00129293#32, 0x005484b3#32, 0x00840413#32, 0xf0a410e3#32]
def coreCode76 : List (BitVec 32) := vloadSg ++ vloop60 ++ vfootSg ++ [0x00058413#32]
theorem coreCode76_len : coreCode76.length = 76 := rfl

shrincs_block bLoadSg := symRun {} vloadSg 0x1000#64 10
shrincs_block bFootSg := symRun {} vfootSg 0x1000#64 5

private theorem flags_pad_add (f : Nat) (hf : f < 4) :
    ((W f &&& 2#64) <<< ((1#64).toNat % 64)) = W (if (f / 2) % 2 = 1 then 4 else 0) := by
  rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> decide

private theorem clean_after_emitted {s t : MachineState} {dst : Nat} {out : List Cell}
    (he : Emitted s t dst out) (blank : Clean s dst) : Clean t (dst + 4 * out.length) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro i hi hlo hhi
  rw [he.2.slot i hi (by omega) (Or.inr hlo)]
  exact blank i hi (by omega) hhi

private theorem tabs_run76 {im : Image} {pcL : Word}
    (hcL : CodeAt im pcL vloop60) (hcF : CodeAt im (pcL + 240#64) vfootSg)
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES) :
    ∀ (ti dst : Nat) (bs : BitSt) (s : MachineState),
      ti < 6 → bs.avail ≤ 64 → dst % 4 = 0 →
      (runTabs (descWords.drop ti) bs).2.2.idx ≤ 38 →
      dst + 4 * (runTabs (descWords.drop ti) bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE descWords) src s → DataAt (wordsLE weightWords) (src + 48) s →
      Clean s dst → s.pc = pcL →
      s.getReg .x8 = W (src + 8 * ti) → s.getReg .x9 = W dst →
      s.getReg .x10 = W (src + 48) → s.getReg .x11 = W (src + 48 + 8 * bs.idx) →
      (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) → s.getReg .x13 = W bs.avail →
      s.getReg .x31 = 0xffffffffff010000#64 →
      ∃ t steps, steps ≤ (runTabs (descWords.drop ti) bs).2.1 ∧ Steps im s steps steps t ∧
        t.pc = pcL + 260#64 ∧
        Emitted s t dst (runTabs (descWords.drop ti) bs).1 ∧
        t.getReg .x9 = W (dst + 4 * (runTabs (descWords.drop ti) bs).1.length) ∧
        t.getReg .x11 = W (src + 48 + 8 * (runTabs (descWords.drop ti) bs).2.2.idx) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro ti
  suffices h : ∀ k, ti = 5 - k → k ≤ 5 →
      ∀ (dst : Nat) (bs : BitSt) (s : MachineState),
        bs.avail ≤ 64 → dst % 4 = 0 →
        (runTabs (descWords.drop ti) bs).2.2.idx ≤ 38 →
        dst + 4 * (runTabs (descWords.drop ti) bs).1.length ≤ 0xfff7b0 →
        DataAt (wordsLE descWords) src s → DataAt (wordsLE weightWords) (src + 48) s →
        Clean s dst → s.pc = pcL →
        s.getReg .x8 = W (src + 8 * ti) → s.getReg .x9 = W dst →
        s.getReg .x10 = W (src + 48) → s.getReg .x11 = W (src + 48 + 8 * bs.idx) →
        (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) → s.getReg .x13 = W bs.avail →
        s.getReg .x31 = 0xffffffffff010000#64 →
        ∃ t steps, steps ≤ (runTabs (descWords.drop ti) bs).2.1 ∧ Steps im s steps steps t ∧
          t.pc = pcL + 260#64 ∧
          Emitted s t dst (runTabs (descWords.drop ti) bs).1 ∧
          t.getReg .x9 = W (dst + 4 * (runTabs (descWords.drop ti) bs).1.length) ∧
          t.getReg .x11 = W (src + 48 + 8 * (runTabs (descWords.drop ti) bs).2.2.idx) by
    intro dst bs s hti; exact h (5 - ti) (by omega) (by omega) dst bs s
  intro k
  induction k generalizing ti with
  | zero =>
    intro hti _ dst bs s hav hd hidx hdst hds hws blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    have hti5 : ti = 5 := by omega
    subst hti5
    have hdrop : descWords.drop 5 = [descWords.getD 5 0] := by decide
    have hrts : runTabs (descWords.drop 5) bs = runTab (descWords.getD 5 0) bs := by
      rw [hdrop]; simp [runTabs, runTabsW, runTab]
    rw [hrts] at hidx hdst ⊢
    obtain ⟨u, hsu, hupc, heu, hux9, hux11, _, _, hux8, hux10, _, hux22⟩ :=
      vprefix60 hcL hsrc_al hsrc_lo hsrc_hi (by decide) hav hd hidx hdst hds hws blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    set w := descWords.getD 5 0
    set td := decodeDesc w
    have hfl : td.flags < 4 := flags_lt4 5 (by decide)
    have hpad0 : (td.flags / 2) % 2 = 0 := pad5_zero
    let pf := bFootSg.res.pc.eval u + ((pcL + 240#64) - 0x1000#64)
    let t := bFootSg.res.st.toState u pf
    have hsf : Steps im u 5 5 t := symRun_reloc bFootSg rfl hcF u hupc trivial
    have htm : ∀ q, t.getMem q = u.getMem q := fun q => mem_toState_nil rfl u pf q
    have hne8 : (u.getReg .x8 + 8#64 != u.getReg .x10) = false := by
      rw [hux8, hux10, show (8#64 : Word) = W 8 from rfl, add_small]; simp
    have htpc : t.pc = pcL + 260#64 := by
      simp only [t, pf, SymState.toState_pc, bFootSg.res, E.eval, BinOp.eval, CmpOp.eval, hne8, Bool.false_eq_true, ↓reduceIte]
      bv_omega
    have htx9 : t.getReg .x9 = W (dst + 4 * (runTab w bs).1.length) := by
      simp only [t, SymState.toState_getReg, RegFile.get, bFootSg.res, E.eval, BinOp.eval, hux9, hux22]
      rw [flags_pad_add td.flags hfl]; simp only [hpad0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
      change W _ + 0#64 = _; rw [BitVec.add_zero]
      have hr1 : (runTab w bs).1 = (if td.flags % 2 = 1 then capCells td else []) ++ (runD0 td 0 (min td.c0 td.E + 1) bs).1 := by
        unfold runTab runTabW; dsimp only [td, runD0]; rw [hpad0]; simp
      rw [hr1, List.length_append]; apply W_congr; omega
    have htx11 : t.getReg .x11 = W (src + 48 + 8 * (runTab w bs).2.2.idx) := by
      have hp : RegsPreserved [.x5, .x8, .x9] u t := SymState.regsPreserved rfl u _
      rw [hp .x11 (by decide)]; exact hux11
    have hte : Emitted s t dst (runTab w bs).1 := by
      have heq : (runTab w bs).1 = (if td.flags % 2 = 1 then capCells td else []) ++ (runD0 td 0 (min td.c0 td.E + 1) bs).1 := by
        unfold runTab runTabW; dsimp only [td, runD0]; rw [hpad0]; simp
      rw [heq]; exact heu.congr htm
    have hle_cost : (if td.flags % 2 = 1 then 19 else 13) + 1 + (runD0 td 0 (min td.c0 td.E + 1) bs).2.1 + 5 ≤ (runTab w bs).2.1 := by
      have hc2 : (runTab w bs).2.1 = ((if td.flags % 2 = 1 then 21 else 13) + (if td.c0 < td.E then 3 else 4) + (runD0 td 0 (min td.c0 td.E + 1) bs).2.1 + 2) + 2 := by
        unfold runTab runTabW; dsimp only [td, runD0]; rw [hpad0]; simp
      rw [hc2]; split_ifs <;> omega
    exact ⟨t, _, hle_cost, hsu.trans hsf, htpc, hte, htx9, htx11⟩
  | succ k ih =>
    intro hti hk dst bs s hav hd hidx hdst hds hws blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    have hti6 : ti < 6 := by omega
    have hti5 : ti < 5 := by omega
    have hdrop : descWords.drop ti = descWords.getD ti 0 :: descWords.drop (ti + 1) := by
      have : ∀ j < 6, descWords.drop j = descWords.getD j 0 :: descWords.drop (j + 1) := by decide
      exact this ti hti6
    set w := descWords.getD ti 0
    set td := decodeDesc w
    set rt := runTab w bs
    set rest := runTabs (descWords.drop (ti + 1)) rt.2.2
    have hrt_eq : runTabs (descWords.drop ti) bs = (rt.1 ++ rest.1, rt.2.1 + rest.2.1, rest.2.2) := by
      rw [hdrop]; simp [runTabs, runTabsW, rt, rest, w]
    rw [hrt_eq] at hidx hdst ⊢
    simp only [List.length_append] at hdst
    have hidx1 : rt.2.2.idx ≤ 38 := by
      have hm_idx := runTabs_idx_le (descWords.drop (ti + 1)) rt.2.2
      change rest.2.2.idx ≤ 38 at hidx
      exact le_trans hm_idx hidx
    have hdst1 : dst + 4 * rt.1.length ≤ 0xfff7b0 := by omega
    obtain ⟨u, hsu, hupc, heu, hux9, hux11, hux12, hux13, hux8, hux10, hux31, hux22⟩ :=
      vprefix60 hcL hsrc_al hsrc_lo hsrc_hi hti6 hav hd hidx1 hdst1 hds hws blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    have hvd := descWords_valid ti hti6
    have hfl : td.flags < 4 := flags_lt4 ti hti6
    set capOut := if td.flags % 2 = 1 then capCells td else []
    set r0 := runD0 td 0 (min td.c0 td.E + 1) bs
    set padOut := if (td.flags / 2) % 2 = 1 then [0#32] else []
    have hrt1 : rt.1 = (capOut ++ r0.1) ++ padOut := by simp [rt, runTab, runTabW, td, w, capOut, r0, padOut, runD0]
    let pf := bFootSg.res.pc.eval u + ((pcL + 240#64) - 0x1000#64)
    let v := bFootSg.res.st.toState u pf
    have hsf : Steps im u 5 5 v := symRun_reloc bFootSg rfl hcF u hupc trivial
    have hvm : ∀ q, v.getMem q = u.getMem q := fun q => mem_toState_nil rfl u pf q
    have hvp : RegsPreserved [.x5, .x8, .x9] u v := SymState.regsPreserved rfl u _
    have hne8 : (u.getReg .x8 + 8#64 != u.getReg .x10) = true := by
      rw [hux8, hux10, show (8#64 : Word) = W 8 from rfl, add_small]
      have hne : W (src + 8 * ti + 8) ≠ W (src + 48) := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      simp [bne, hne]
    have hvpc : v.pc = pcL := by
      simp only [v, pf, SymState.toState_pc, bFootSg.res, E.eval, BinOp.eval, CmpOp.eval, hne8, ↓reduceIte]
      bv_omega
    have hvx8 : v.getReg .x8 = W (src + 8 * (ti + 1)) := by
      simp only [v, SymState.toState_getReg, RegFile.get, bFootSg.res, E.eval, BinOp.eval, hux8]
      rw [show (8#64 : Word) = W 8 from rfl, add_small]; exact W_congr (by omega)
    have hvx9 : v.getReg .x9 = W (dst + 4 * rt.1.length) := by
      simp only [v, SymState.toState_getReg, RegFile.get, bFootSg.res, E.eval, BinOp.eval, hux9, hux22]
      change W (dst + 4 * capOut.length + 4 * r0.1.length) + (W td.flags &&& 2#64) <<< ((1#64).toNat % 64) = _
      rw [flags_pad_add td.flags hfl, add_small, hrt1, List.length_append, List.length_append]
      apply W_congr; simp only [padOut]; split_ifs <;> simp <;> omega
    have hev : Emitted s v dst rt.1 := by
      rw [hrt1]
      have hcl : Clean u (dst + 4 * (capOut ++ r0.1).length) := clean_after_emitted heu blank
      by_cases hp1 : (td.flags / 2) % 2 = 1
      · have hpo : padOut = [0#32] := if_pos hp1
        have hpad : Emitted u u (dst + 4 * (capOut ++ r0.1).length) [0#32] := by
          refine ⟨fun i hi => ?_, ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩
          rw [List.length_singleton] at hi; obtain rfl : i = 0 := by omega
          rw [Nat.mul_zero, Nat.add_zero]
          have hlen_c : dst + 4 * (capOut ++ r0.1).length + 4 ≤ 0xfff7b0 := by
            rw [hrt1, hpo] at hdst1; simp only [List.length_append, List.length_singleton] at hdst1 ⊢; omega
          exact hcl _ (by omega) (le_refl _) hlen_c
        have hlen_c : dst + 4 * (capOut ++ r0.1).length + 4 * 1 ≤ MEMORY_BYTES := by
          have hm : MEMORY_BYTES = 2 ^ 24 := rfl
          rw [hrt1, hpo] at hdst1; simp only [List.length_append, List.length_singleton] at hdst1 ⊢; omega
        rw [hpo]; exact (heu.append hpad hd hlen_c).congr hvm
      · have hpo : padOut = [] := if_neg hp1
        rw [hpo, List.append_nil]; exact heu.congr hvm
    have hcl_v : Clean v (dst + 4 * rt.1.length) := clean_after_emitted hev blank
    have hds_v : DataAt (wordsLE descWords) src v :=
      hev.keep_data hds (by omega) (by rw [wordsLE_length, descWords_len]; omega)
    have hws_v : DataAt (wordsLE weightWords) (src + 48) v :=
      hev.keep_data hws (by omega) (by rw [wordsLE_length, weightWords_len]; omega)
    have hav1 : rt.2.2.avail ≤ 64 := runTab_avail_le w bs hav
    have hdst_rest : dst + 4 * rt.1.length + 4 * rest.1.length ≤ 0xfff7b0 := by omega
    obtain ⟨t, st_rest, hle_rest, hst_rest, htpc, hte_rest, htx9, htx11⟩ :=
      ih (ti := ti + 1) (by omega) (by omega) (dst + 4 * rt.1.length) rt.2.2 v
        hav1 (by omega) hidx hdst_rest hds_v hws_v hcl_v hvpc
        hvx8 hvx9
        ((hvp .x10 (by decide)).trans hux10)
        ((hvp .x11 (by decide)).trans hux11)
        (fun h => (hvp .x12 (by decide)).trans (hux12 h))
        ((hvp .x13 (by decide)).trans hux13)
        ((hvp .x31 (by decide)).trans hux31)
    have hle1 : (if td.flags % 2 = 1 then 19 else 13) + 1 + r0.2.1 + 5 ≤ rt.2.1 := by
      have hc2 : rt.2.1 = (((if td.flags % 2 = 1 then 21 else 13) + (if td.c0 < td.E then 3 else 4)) + r0.2.1 + (if (td.flags / 2) % 2 = 1 then 4 else 2)) + 2 := by
        unfold rt runTab runTabW; dsimp only [td, r0, runD0]
      rw [hc2]; split_ifs <;> omega
    have hst_tot : ((if td.flags % 2 = 1 then 19 else 13) + 1 + r0.2.1 + 5) + st_rest ≤ rt.2.1 + rest.2.1 := by
      change st_rest ≤ rest.2.1 at hle_rest; omega
    refine ⟨t, _, hst_tot, (hsu.trans hsf).trans hst_rest, htpc,
      hev.append hte_rest hd (by have hm : MEMORY_BYTES = 2 ^ 24 := rfl; omega), ?_, htx11⟩
    change t.getReg .x9 = W (dst + 4 * rt.1.length + 4 * rest.1.length) at htx9
    rw [htx9, List.length_append]; exact W_congr (by omega)

theorem cw_install_core76 {im : Image} {pc : Word} {s : MachineState} {src : Nat}
    (hc : CodeAt im pc coreCode76) (hp : s.pc = pc)
    (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7c0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    (hx8 : s.getReg .x8 = W src)
    (blank : Clean s 0xffcf80)
    (hm : DataAt (part 6) (src - 16) s)
    (hpkt : DataAt packet src s) :
    ∃ t steps, steps ≤ 23389 ∧ Steps im s steps steps t ∧ t.pc = pc + 304#64 ∧
      DataAt (part 6) 0xffcf70 t ∧
      DataAt (serial expectedCells) 0xffcf80 t ∧
      MemEqOutside [(0xffcf70, 0xfff7b0)] s t ∧
      t.getReg .x8 = W (src + 352) ∧ t.getReg .x9 = W 0xfff7b0 := by
  have hm_mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hm_len : (part 6).length = 16 := by decide +kernel
  have hcE : CodeAt im pc vloadSg := by
    have h := CodeAt.sub hc 0 10 (by rw [coreCode76_len]; decide)
    rw [show (coreCode76.drop 0).take 10 = vloadSg by decide, Nat.mul_zero,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hcL : CodeAt im (pc + 40#64) vloop60 := by
    have h := CodeAt.sub hc 10 60 (by rw [coreCode76_len]; decide)
    rw [show (coreCode76.drop 10).take 60 = vloop60 by decide] at h; exact h
  have hcF : CodeAt im (pc + 40#64 + 240#64) vfootSg := by
    have h := CodeAt.sub hc 70 5 (by rw [coreCode76_len]; decide)
    rw [show (coreCode76.drop 70).take 5 = vfootSg by decide,
        show pc + BitVec.ofNat 64 (4 * 70) = pc + 40#64 + 240#64 by bv_omega] at h
    exact h
  have hcFin : CodeAt im (pc + 40#64 + 260#64) (sl 84 1) := by
    have h := CodeAt.sub hc 75 1 (by rw [coreCode76_len])
    rw [show (coreCode76.drop 75).take 1 = sl 84 1 by decide,
        show pc + BitVec.ofNat 64 (4 * 75) = pc + 40#64 + 260#64 by bv_omega] at h
    exact h
  have ha_m16 : W src + 18446744073709551600#64 = W (src - 16) := by
    have h : W (src - 16) + W 16 = W src := (add_small _ _).trans (W_congr (by omega))
    rw [← h, BitVec.add_assoc]; simp [W]
  have ha_m8 : W src + 18446744073709551608#64 = W (src - 8) := by
    have h : W (src - 8) + W 8 = W src := (add_small _ _).trans (W_congr (by omega))
    rw [← h, BitVec.add_assoc]; simp [W]
  have hob : bLoadSg.res.obligs s := by
    have h0 : accessValid (W (src - 16)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have h8 : accessValid (W (src - 8)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    simp only [bLoadSg.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx8, ha_m16, ha_m8, h0, h8]
    decide
  let p1 := bLoadSg.res.pc.eval s + (pc - 0x1000#64)
  let u1 := bLoadSg.res.st.toState s p1
  have hs1 : Steps im s 10 10 u1 := symRun_reloc bLoadSg rfl hcE s hp hob
  have hu1_pc : u1.pc = pc + 40#64 := by
    simp only [u1, p1, SymState.toState_pc, bLoadSg.res, E.eval]; bv_omega
  have hu1_masks : DataAt (part 6) 0xffcf70 u1 := by
    intro i hi; rw [hm_len] at hi
    have h8eq : W (src - 8) = W (src - 16 + 8 * 1) := W_congr (by omega)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h0 : u1.getMem (W (0xffcf70 + 8 * 0)) = s.getMem (W (src - 16 + 8 * 0)) := by
        rw [show u1.getMem (W (0xffcf70 + 8 * 0)) = memEval s bLoadSg.res.st.mem (W (0xffcf70 + 8 * 0)) from
          SymState.toState_getMem bLoadSg.res.st s p1 _]
        simp only [bLoadSg.res, memEval, Addr.eval, E.eval, BinOp.eval, hx8]
        rw [if_neg (by decide), if_pos (by decide), ha_m16]
        exact congrArg s.getMem (W_congr (by omega))
      rw [h0]; exact hm 0 (by rw [hm_len]; decide)
    · have h1 : u1.getMem (W (0xffcf70 + 8 * 1)) = s.getMem (W (src - 16 + 8 * 1)) := by
        rw [show u1.getMem (W (0xffcf70 + 8 * 1)) = memEval s bLoadSg.res.st.mem (W (0xffcf70 + 8 * 1)) from
          SymState.toState_getMem bLoadSg.res.st s p1 _]
        simp only [bLoadSg.res, memEval, Addr.eval, E.eval, BinOp.eval, hx8]
        rw [if_pos (by decide), ha_m8, h8eq]
      rw [h1]; exact hm 1 (by rw [hm_len]; decide)
  have hu1_out : MemEqOutside [(0xffcf70, 0xffcf80)] s u1 := by
    change MemEqOutside _ s (bLoadSg.res.st.toState s p1)
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [bLoadSg.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have out := hb _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> rintro rfl
    · exact (by decide : ¬((W 0xffcf78).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf78).toNat)) out
    · exact (by decide : ¬((W 0xffcf70).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf70).toNat)) out
  have blank1 : Clean u1 0xffcf80 := by
    intro i hi hlo hhi
    rw [← blank i hi hlo hhi]; unfold RankBoot.read MachineState.getWord32
    rw [hu1_out _ (by simp only [List.forall_mem_singleton, alignToDword_toNat, W, bv_ofNat_toNat_of_lt (show i < 2^64 by omega)]; omega)]
  have hpkt_eq : packet = wordsLE descWords ++ wordsLE weightWords := by
    simp only [packet, descWords, weightWords, wordsLE, ← List.flatMap_append, List.take_append_drop]
  rw [hpkt_eq] at hpkt
  obtain ⟨hd0, hw0⟩ := split_data (b := src + 48) hpkt (by rw [wordsLE_length, descWords_len]) (by rw [wordsLE_length, descWords_len])
  have hdesc1 : DataAt (wordsLE descWords) src u1 :=
    DpBoot.keep_data hd0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, descWords_len]; omega)
  have hwt1 : DataAt (wordsLE weightWords) (src + 48) u1 :=
    DpBoot.keep_data hw0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, weightWords_len]; omega)
  have hu1_x8 : u1.getReg .x8 = W (src + 8 * 0) := by
    have hp8 : RegsPreserved [.x5, .x6, .x9, .x10, .x11, .x13, .x31] s u1 := SymState.regsPreserved rfl s _
    rw [hp8 .x8 (by decide), hx8]; simp
  have hu1_x9 : u1.getReg .x9 = W 0xffcf80 := by
    rw [show u1.getReg .x9 = (bLoadSg.res.st.regs.get .x9).eval s from SymState.toState_getReg bLoadSg.res.st s p1 .x9]
    simp only [bLoadSg.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_x10 : u1.getReg .x10 = W (src + 48) := by
    rw [show u1.getReg .x10 = (bLoadSg.res.st.regs.get .x10).eval s from SymState.toState_getReg bLoadSg.res.st s p1 .x10]
    simp only [bLoadSg.res, RegFile.get, E.eval, BinOp.eval, hx8]
    exact add_small src 48
  have hu1_x11 : u1.getReg .x11 = W (src + 48 + 8 * 0) := by
    rw [show u1.getReg .x11 = (bLoadSg.res.st.regs.get .x11).eval s from SymState.toState_getReg bLoadSg.res.st s p1 .x11]
    simp only [bLoadSg.res, RegFile.get, E.eval, BinOp.eval, hx8]
    exact (add_small src 48).trans (W_congr (by omega))
  have hu1_x13 : u1.getReg .x13 = 0#64 := by
    rw [show u1.getReg .x13 = (bLoadSg.res.st.regs.get .x13).eval s from SymState.toState_getReg bLoadSg.res.st s p1 .x13]
    simp only [bLoadSg.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_x31 : u1.getReg .x31 = 0xffffffffff010000#64 := by
    rw [show u1.getReg .x31 = (bLoadSg.res.st.regs.get .x31).eval s from SymState.toState_getReg bLoadSg.res.st s p1 .x31]
    simp only [bLoadSg.res, RegFile.get, E.eval, BinOp.eval]
  have hstats := expected_stats
  have hdrop0 : descWords.drop 0 = descWords := rfl
  obtain ⟨u2, st2, hst2_le, hs2, hu2_pc, he2, hu2_x9, hu2_x11⟩ :=
    tabs_run76 hcL hcF hsrc_al (by omega) hsrc_hi 0 0xffcf80 ⟨0, 0#64, 0⟩ u1
      (by decide) (by decide) (by decide)
      (by rw [hdrop0]; change allResult.2.2.idx ≤ 38; omega)
      (by rw [hdrop0]; change 0xffcf80 + 4 * expectedCells.length ≤ 0xfff7b0; omega)
      hdesc1 hwt1 blank1 hu1_pc hu1_x8 hu1_x9 hu1_x10 hu1_x11 (fun h => absurd rfl h) hu1_x13 hu1_x31
  let p3 := bFin.res.pc.eval u2 + ((pc + 40#64 + 260#64) - 0x1000#64)
  let t := bFin.res.st.toState u2 p3
  have hs3 : Steps im u2 1 1 t := symRun_reloc bFin rfl hcFin u2 hu2_pc trivial
  have ht_pc : t.pc = pc + 304#64 := by
    simp only [t, p3, SymState.toState_pc, bFin.res, E.eval]; bv_omega
  have ht_mem : ∀ q, t.getMem q = u2.getMem q := mem_toState_nil rfl u2 p3
  have he2t : Emitted u1 t 0xffcf80 expectedCells := he2.congr ht_mem
  have ht_ranks : DataAt (serial expectedCells) 0xffcf80 t :=
    (serial_iff expectedCells (by decide) (by rw [hstats.1]; decide) (by rw [hstats.1])).mpr he2t.1
  have hf_ranks : MemEqOutside [(0xffcf80, 0xfff7b0)] u1 t := by
    have h := he2t.2
    rw [hstats.1] at h
    exact h.outside (by decide)
  have ht_masks : DataAt (part 6) 0xffcf70 t :=
    DpBoot.keep_data hu1_masks (fun q hq _ => hf_ranks q (by simp; omega)) (by rw [hm_len]; decide)
  have ht_out : MemEqOutside [(0xffcf70, 0xfff7b0)] s t := by
    intro q hq; simp at hq
    exact (hf_ranks q (by simp; omega)).trans (hu1_out q (by simp; omega))
  have ht_x8 : t.getReg .x8 = W (src + 352) := by
    rw [show t.getReg .x8 = (bFin.res.st.regs.get .x8).eval u2 from SymState.toState_getReg bFin.res.st u2 p3 .x8]
    simp only [bFin.res, RegFile.get, BinOp.eval, E.eval, hu2_x11, hdrop0, BitVec.add_zero]
    change W (src + 48 + 8 * allResult.2.2.idx) = W (src + 352)
    rw [hstats.2.2]
  have ht_x9 : t.getReg .x9 = W 0xfff7b0 := by
    have h : t.getReg .x9 = u2.getReg .x9 := (show RegsPreserved [.x8] u2 t from SymState.regsPreserved rfl u2 p3) .x9 (by decide)
    rw [h, hu2_x9, hdrop0]; change W (0xffcf80 + 4 * expectedCells.length) = W 0xfff7b0; rw [hstats.1]
  have hle_tot : 10 + st2 + 1 ≤ 23389 := by
    rw [hdrop0] at hst2_le; change st2 ≤ allResult.2.1 at hst2_le; omega
  exact ⟨t, 10 + st2 + 1, hle_tot, (hs1.trans hs2).trans hs3, ht_pc, ht_masks, ht_ranks, ht_out, ht_x8, ht_x9⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot.CwGen
