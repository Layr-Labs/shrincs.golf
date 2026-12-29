-- Modified 2026-12-17. Track the final write pointer in loop_runE as in nakpolatpublic-creator PR 1013 (9052f3c2).
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): brought over unchanged from the PR 989 line for the signer data stage.
import ShrincsGolfCandidate.Match.Machine.Lz
set_option debug.skipKernelTC true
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
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x11 = W (B + e) ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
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
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', by rw [hx11, hdone], hxb, hxout⟩
        · rename_i hmore
          split at hrun
          · rename_i hlt
            rw [if_neg (by omega)] at hxpc
            obtain ⟨t, k2, hk2, st4, htpc, ht2, ht11, htb, htout⟩ :=
              ih M' r' (w + L) Mf x (by omega) hr'n hrun hxpc (hx10.trans (hv10.trans hu10))
                hx11 hx12 hxb
            exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
              ht2.trans hx2', ht11, htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
          · cases hrun
def lzRunER (n e : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    match lzHead n M r w with
    | none => none
    | some (L, src, r') =>
      match lzCopy n L M src w with
      | none => none
      | some M' =>
        if w + L = e then some (M', r') else if w + L < e then lzRunER n e f M' r' (w + L) else none
theorem loop_runER {im : Image} {base : Word} (hc : CodeAt im base lzLoopCode)
    {B n e : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) (he : e ≤ n) :
    ∀ (f M r w Mf rf : Nat) (s : MachineState), w ≤ e → r ≤ n →
      lzRunER n e f M r w = some (Mf, rf) →
      s.pc = base → s.getReg .x10 = W (B + r) → s.getReg .x11 = W (B + w) →
      s.getReg .x12 = W (B + e) → BytesAt s B n M →
      ∃ t k, k ≤ 6 * (e - w) + 8 * (n - r) ∧ Steps im s k k t ∧ t.pc = base + W (4 * 26) ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x10 = W (B + rf) ∧ t.getReg .x11 = W (B + e) ∧
        t.getReg .x12 = W (B + e) ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro f
  induction f with
  | zero => intro M r w Mf rf s _ _ h; rw [lzRunER] at h; cases h
  | succ f ih =>
    intro M r w Mf rf s hw hr hrun hp h10 h11 h12 hb
    rw [lzRunER] at hrun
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
        have hx10' : x.getReg .x10 = W (B + r') := hx10.trans (hv10.trans hu10)
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', hx10', by rw [hx11, hdone], hx12, hxb, hxout⟩
        · rename_i hmore
          split at hrun
          · rename_i hlt
            rw [if_neg (by omega)] at hxpc
            obtain ⟨t, k2, hk2, st4, htpc, ht2, ht10, ht11, ht12, htb, htout⟩ :=
              ih M' r' (w + L) Mf rf x (by omega) hr'n hrun hxpc hx10'
                hx11 hx12 hxb
            exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
              ht2.trans hx2', ht10, ht11, ht12, htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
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
namespace SgC
def lzEndCodeSg : List (BitVec 32) := [0xfac592e3#32]
shrincs_block lzEndBlockSg := symRun {} lzEndCodeSg 0x1000#64 1
theorem end_run_sg {im : Image} {base : Word} (hc : CodeAt im (base + W (4 * 23)) lzEndCodeSg)
    (s : MachineState) (hp : s.pc = base + W (4 * 23)) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h11 : s.getReg .x11 = W a) (h12 : s.getReg .x12 = W b) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = (if a = b then base + W (4 * 24) else base) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧ u.getReg .x12 = W b ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzEndBlockSg (by decide) hc s hp
    (by simp [Result.obligs, lzEndBlockSg.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzEndBlockSg.res.pc.eval s =
        if (W a != W b) = true then 4004#64 else 4100#64 := by
      simp only [lzEndBlockSg.res, E.eval, CmpOp.eval, h11, h12]
    rw [hev]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base (W (4 * 23)) 4100#64 (W (4 * 24)) (by decide)
    · have hne : (W a != W b) = true := by
        rw [bne_iff_ne]; exact fun e => h (W_inj ha hb e)
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off base (W (4 * 23)) 4004#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, lzEndBlockSg.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzEndBlockSg.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, lzEndBlockSg.res, RegFile.get, E.eval, h12]
  · simp only [SymState.toState_getReg, lzEndBlockSg.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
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
      ∃ t k, k ≤ 8 * (e - w) + 6 * (n - r) ∧ Steps im s k k t ∧ t.pc = base + W (4 * 24) ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x11 = W (B + e) ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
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
          copy_run (CodeAt.sub hc 17 6 (by decide)) hB hBn L M src w M' u hL1 hL2 hcopy hupc
            hu7 hu11 hu6 (hb.congr humem)
        rw [pc_add] at hvpc
        obtain ⟨x, st3, hxpc, hx10, hx11, hx12, hx2, hxmem⟩ :=
          end_run_sg (CodeAt.sub hc 23 1 (by decide)) v hvpc (a := B + (w + L)) (b := B + e)
            (by omega) (by omega) hv11 (hv12.trans (hu12.trans h12))
        have hxb : BytesAt x B n M' := hvb.congr hxmem
        have hxout : MemEqOutside [(B, B + n)] s x := fun a ha =>
          (hxmem a).trans ((hvout a ha).trans (humem a))
        have hx2' : x.getReg .x2 = s.getReg .x2 := by rw [hx2, hv2, hu2]
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', by rw [hx11, hdone], hxb, hxout⟩
        · rename_i hmore
          split at hrun
          · rename_i hlt
            rw [if_neg (by omega)] at hxpc
            obtain ⟨t, k2, hk2, st4, htpc, ht2, ht11, htb, htout⟩ :=
              ih M' r' (w + L) Mf x (by omega) hr'n hrun hxpc (hx10.trans (hv10.trans hu10))
                hx11 hx12 hxb
            exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
              ht2.trans hx2', ht11, htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
          · cases hrun
def lzRunER (n e : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    match lzHead n M r w with
    | none => none
    | some (L, src, r') =>
      match lzCopy n L M src w with
      | none => none
      | some M' =>
        if w + L = e then some (M', r') else if w + L < e then lzRunER n e f M' r' (w + L) else none
theorem loop_runER {im : Image} {base : Word} (hc : CodeAt im base lzLoopCode)
    {B n e : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) (he : e ≤ n) :
    ∀ (f M r w Mf rf : Nat) (s : MachineState), w ≤ e → r ≤ n →
      lzRunER n e f M r w = some (Mf, rf) →
      s.pc = base → s.getReg .x10 = W (B + r) → s.getReg .x11 = W (B + w) →
      s.getReg .x12 = W (B + e) → BytesAt s B n M →
      ∃ t k, k ≤ 8 * (e - w) + 6 * (n - r) ∧ Steps im s k k t ∧ t.pc = base + W (4 * 24) ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x10 = W (B + rf) ∧ t.getReg .x11 = W (B + e) ∧
        t.getReg .x12 = W (B + e) ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro f
  induction f with
  | zero => intro M r w Mf rf s _ _ h; rw [lzRunER] at h; cases h
  | succ f ih =>
    intro M r w Mf rf s hw hr hrun hp h10 h11 h12 hb
    rw [lzRunER] at hrun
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
          copy_run (CodeAt.sub hc 17 6 (by decide)) hB hBn L M src w M' u hL1 hL2 hcopy hupc
            hu7 hu11 hu6 (hb.congr humem)
        rw [pc_add] at hvpc
        obtain ⟨x, st3, hxpc, hx10, hx11, hx12, hx2, hxmem⟩ :=
          end_run_sg (CodeAt.sub hc 23 1 (by decide)) v hvpc (a := B + (w + L)) (b := B + e)
            (by omega) (by omega) hv11 (hv12.trans (hu12.trans h12))
        have hxb : BytesAt x B n M' := hvb.congr hxmem
        have hxout : MemEqOutside [(B, B + n)] s x := fun a ha =>
          (hxmem a).trans ((hvout a ha).trans (humem a))
        have hx2' : x.getReg .x2 = s.getReg .x2 := by rw [hx2, hv2, hu2]
        have hx10' : x.getReg .x10 = W (B + r') := hx10.trans (hv10.trans hu10)
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', hx10', by rw [hx11, hdone], hx12, hxb, hxout⟩
        · rename_i hmore
          split at hrun
          · rename_i hlt
            rw [if_neg (by omega)] at hxpc
            obtain ⟨t, k2, hk2, st4, htpc, ht2, ht10, ht11, ht12, htb, htout⟩ :=
              ih M' r' (w + L) Mf rf x (by omega) hr'n hrun hxpc hx10'
                hx11 hx12 hxb
            exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
              ht2.trans hx2', ht10, ht11, ht12, htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
          · cases hrun
end SgC
end ShrincsGolfCandidate.S2769.Machine.Lz
