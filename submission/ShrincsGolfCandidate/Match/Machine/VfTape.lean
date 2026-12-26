import ShrincsGolfCandidate.Match.Machine.BootPack

/- A verifier-only prelude. Save the last 512 disk bytes before sliding
   the 90 literal doublewords down. A 16-bit selector chooses a base word
   and a byte lane for the additive correction. All 104 iterations use
   the same straight-line code, including the all-zero correction. -/
namespace ShrincsGolfCandidate.S2769.Machine.VfTape
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open NttBoot Survive
open DpBoot (read_away split_data keep_data)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prefix_len : tapePrefix.length = 720 := rfl
private theorem table_len : tapeTable.length = 304 := rfl
private theorem tags_len : tapeTags.length = 208 := rfl
private def suffix := bytesLE (vfDiskNat >>> (8 * 720)) 832
private theorem suffix_len : suffix.length = 832 := rfl
private theorem full_disk : tapePrefix ++ suffix = BootPack.vfDiskPacked := by decide +kernel

private def cell (bs : List Byte) (i : Nat) : Word :=
  bytesToWordLE ((bs.drop (8*i)).take 8)
private def tag (i : Nat) : Word :=
  (extractHalfword (cell tapeTags (i/4)) (i%4)).zeroExtend 64
private def slot (i : Nat) := (tag i).toNat % 64
private def shift (x : Word) : Word := x <<< ((3#64 : Word).toNat % 64)
private def bias (x : Word) : Word :=
  (x >>> ((6#64 : Word).toNat % 64)) <<< ((shift x).toNat % 64)
private theorem selectors : ∀ i < 104,
    slot i < 38 ∧ (shift (tag i) &&& 504#64) + 0xff6000#64 = W (0xff6000 + 8 * slot i) ∧
    bias (tag i) + cell tapeTable (slot i) = cell suffix i := by decide +kernel

private def dst (i : Nat) := 0xfffcc0 + 8 * i
private def src (i : Nat) := 0xff6130 + 2 * i
private abbrev saveCode := tapeCode.take 4
private abbrev slideCode := (tapeCode.drop 4).take 5
private abbrev setupCode := (tapeCode.drop 9).take 3
private abbrev iterCode := (tapeCode.drop 13).take 11
shrincs_block saveBlk := symRun {} saveCode 0x3794#64 4
shrincs_block slideBlk := symRun {} slideCode 0x37a4#64 5
shrincs_block setupBlk := symRun {} setupCode 0x37b8#64 3
shrincs_block iterBlk := symRun {} iterCode 0x37c8#64 11
shrincs_block doneBlk := symRun {} [0x8e4ff06f#32] 0x37f4#64 1
shrincs_block entryBlk := symRun {} [0x7940206f#32] 0x1000#64 1

private structure Frame (s : MachineState) (i : Nat) : Prop where
  sp : s.getReg .x2 = 0xfff9f0
  sel : s.getReg .x6 = W (src i)
  out : s.getReg .x11 = W (dst i)
  base : s.getReg .x13 = 0xff6000
  last : s.getReg .x14 = 0x1000000#64
  table : DataAt tapeTable 0xff6000 s
  tags : DataAt tapeTags 0xff6130 s
  wrote : ∀ j < i, s.getMem (W (dst j)) = cell suffix j

private theorem nextPC {i : Nat} (hi : i < 104) :
    (W (dst i) + 8#64 != 0x1000000#64) = decide (i+1 ≠ 104) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  change W (dst i) + W 8 ≠ W 0x1000000 ↔ _
  unfold W Ne
  rw [← BitVec.ofNat_add, ← BitVec.toNat_inj,
    bv_ofNat_toNat_of_lt (by unfold dst; omega), bv_ofNat_toNat_of_lt (by decide)]
  unfold dst; omega

private theorem one {im : Image} (hc : CodeAt im 0x3794 tapeCode)
    {s : MachineState} {i : Nat} (hi : i < 104) (hp : s.pc = 0x37c4) (a : Frame s i) :
    ∃ u, Steps im s 12 12 u ∧ u.pc = (if i+1 = 104 then 0x37f4 else 0x37c4) ∧
      Frame u (i+1) ∧ MemEqOutside [(dst i, dst i + 8)] s u := by
  have max : MEMORY_BYTES = 2^24 := rfl
  have fetchL : fetch im s = some (.base (.LHU .x7 .x6 0#12)) := by
    rw [CodeAt.fetch_at hc 12 0x00035383#32 rfl s hp]; rfl
  have load := FoldGen.step_lhu fetchL (a := src i) (by rw [a.sel, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero])
    (by unfold src; omega) (by unfold src; omega)
  have tagEq : (s.getHalfword (W (src i))).zeroExtend 64 = tag i := by
    rw [src, FoldGen.half_of_dataAt a.tags (by decide) (by rw [tags_len]; decide) i
      (by rw [tags_len]; omega)]; rfl
  rw [tagEq] at load
  let t := (s.setReg .x7 (tag i)).setPC (s.pc + 4)
  have tpc : t.pc = 0x37c8 := by change s.pc + 4 = _; rw [hp]; rfl
  have reg (r : Reg) (h : Reg.x7 ≠ r) : t.getReg r = s.getReg r := by
    unfold t; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h]
  have t7 : t.getReg .x7 = tag i := by
    unfold t; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have t6 := (reg .x6 (by decide)).trans a.sel
  have t11 := (reg .x11 (by decide)).trans a.out
  have t13 := (reg .x13 (by decide)).trans a.base
  have t14 := (reg .x14 (by decide)).trans a.last
  have tm : ∀ q, t.getMem q = s.getMem q := fun _ => rfl
  obtain ⟨bound, addr, value⟩ := selectors i hi
  have address : (t.getReg .x7 <<< ((3#64 : Word).toNat % 64) &&& 504#64) + t.getReg .x13 =
      W (0xff6000 + 8 * slot i) := by rw [t7, t13]; exact addr
  have rd : t.getMem (W (0xff6000 + 8 * slot i)) = cell tapeTable (slot i) :=
    (tm _).trans (a.table _ (by rw [table_len]; omega))
  have body : CodeAt im 0x37c8 iterCode := CodeAt.sub hc 13 11 (by decide)
  let u := iterBlk.res.toState t
  have run : Steps im t 11 11 u := symRun_sound iterBlk body t tpc (by
    simp only [Result.obligs, iterBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      address, t11, W]
    exact ⟨safeWord (by unfold dst; omega) (by decide) (by unfold dst; omega),
      safeWord (by omega) (by decide) (by omega)⟩)
  have wr : u.getMem (W (dst i)) = cell suffix i := by
    unfold u Result.toState
    simp only [SymState.toState_getMem, iterBlk.res, memEval, Addr.eval, E.eval, BinOp.eval,
      t11, address, BitVec.add_zero, if_true, rd]
    rw [t7]
    exact value
  have mem : MemEqOutside [(dst i, dst i + 8)] s u := by
    have m : MemEqOutside [(dst i, dst i + 8)] t u := by
      apply region t _ .x11 t11 (len := 8) (by unfold dst; omega)
      intro kv hk
      simp only [iterBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    exact fun q h => (m q h).trans (tm q)
  have pres : RegsPreserved [.x6,.x7,.x8,.x9,.x11] t u := SymState.regsPreserved rfl t _
  refine ⟨u, load.trans run, ?_, ⟨(pres _ (by decide)).trans ((reg _ (by decide)).trans a.sp),
    ?_, ?_, (pres _ (by decide)).trans t13, (pres _ (by decide)).trans t14, ?_, ?_, ?_⟩, mem⟩
  · simp only [u, Result.toState_pc, iterBlk.res, E.eval, BinOp.eval, CmpOp.eval, t11, t14, nextPC hi]
    by_cases h : i+1 = 104
    · rw [if_pos h, decide_eq_false (not_not.mpr h)]; rfl
    · rw [if_neg h, decide_eq_true h]; rfl
  · change t.getReg .x6 + 2#64 = _
    rw [t6, show src (i+1) = src i + 2 by unfold src; omega]
    exact (BitVec.ofNat_add _ _).symm
  · change t.getReg .x11 + 8#64 = _
    rw [t11, show dst (i+1) = dst i + 8 by unfold dst; omega]
    exact (BitVec.ofNat_add _ _).symm
  · exact keep_data a.table (fun q _ h => mem q (by rw [table_len] at h; simp [dst]; omega))
      (by rw [table_len]; decide)
  · exact keep_data a.tags (fun q _ h => mem q (by rw [tags_len] at h; simp [dst]; omega))
      (by rw [tags_len]; decide)
  · intro j hj
    by_cases e : j = i
    · subst j; exact wr
    · exact (read_away mem (by unfold dst; omega) (.inl (by unfold dst; omega))).trans (a.wrote j (by omega))

private theorem loop {im : Image} (hc : CodeAt im 0x3794 tapeCode) :
    ∀ n i : Nat, n + i = 104 → ∀ s, Frame s i →
      s.pc = (if i = 104 then 0x37f4 else 0x37c4) →
      ∃ u, Steps im s (12*n) (12*n) u ∧ u.pc = 0x37f4 ∧ Frame u 104 ∧
        MemEqOutside [(0xfffcc0, 0x1000000)] s u := by
  intro n
  induction n with
  | zero =>
    intro i hi s a hp
    obtain rfl : i = 104 := by omega
    exact ⟨s, Steps.refl _, hp, a, fun _ _ => rfl⟩
  | succ k ih =>
    intro i hi s a hp
    rw [if_neg (by omega)] at hp
    obtain ⟨u, h, p, b, m⟩ := one hc (by omega : i < 104) hp a
    obtain ⟨v, r, q, c, l⟩ := ih (i+1) (by omega) u b p
    refine ⟨v, Steps.of_eq (h.trans r) (by omega) (by omega), q, c, ?_⟩
    intro x hx
    exact (l x hx).trans (m x (by simp [dst] at hx ⊢; omega))

theorem restore {im : Image} (he : CodeAt im 0x1000 [0x7940206f#32])
    (hc : CodeAt im 0x3794 tapeCode) (copy : CodeAt im 0x2b50 BootPack.copyWordsCode)
    {s : MachineState} (hp : s.pc = 0x1000) (sp : s.getReg .x2 = W vfDiskBase)
    (input : DataAt verifyDisk vfDiskBase s) :
    ∃ t, Steps im s 2038 2038 t ∧ t.pc = 0x28d8 ∧ t.getReg .x2 = W 0xfff9f0 ∧
      DataAt BootPack.vfDiskPacked 0xfff9f0 t ∧ MemEqOutside [(0xff6000,0x1000000)] s t := by
  have e := symRun_sound entryBlk he s hp trivial
  let z := entryBlk.res.toState s
  have zsp : z.getReg .x2 = W vfDiskBase := sp
  have st0 : CodeAt im 0x3794 saveCode := CodeAt.sub hc 0 4 (by decide)
  have sa := symRun_sound saveBlk st0 z rfl trivial
  let a := saveBlk.res.toState z
  have am : ∀ q, a.getMem q = s.getMem q := fun _ => rfl
  obtain ⟨b, sb, pb, rb, _, _, wb, mb⟩ := BootPack.copyWords_run copy (s := a)
    (src := 0xfffe00) (dst := 0xff6000) (n := 64) rfl
    (by change z.getReg .x2 + 720#64 = _; rw [zsp]; rfl) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have bpc : b.pc = 0x37a4 := by
    rw [pb]; change 0x37a4#64 &&& ~~~1#64 = _; decide
  have bsp : b.getReg .x2 = W vfDiskBase := (rb _ (by decide)).trans zsp
  have st1 : CodeAt im 0x37a4 slideCode := CodeAt.sub hc 4 5 (by decide)
  have sc := symRun_sound slideBlk st1 b bpc trivial
  let c := slideBlk.res.toState b
  have cm : ∀ q, c.getMem q = b.getMem q := fun _ => rfl
  have csp : c.getReg .x2 = W 0xfff9f0 := by
    change b.getReg .x2 + 0xfffffffffffffec0#64 = _; rw [bsp]; rfl
  obtain ⟨d, sd, pd, rd, _, d11, wd, md⟩ := BootPack.copyWords_run copy (s := c)
    (src := 0xfffb30) (dst := 0xfff9f0) (n := 90) rfl
    bsp csp rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have dpc : d.pc = 0x37b8 := by
    rw [pd]; change 0x37b8#64 &&& ~~~1#64 = _; decide
  have dsp : d.getReg .x2 = W 0xfff9f0 := (rd _ (by decide)).trans csp
  have st2 : CodeAt im 0x37b8 setupCode := CodeAt.sub hc 9 3 (by decide)
  have sf := symRun_sound setupBlk st2 d dpc trivial
  let f := setupBlk.res.toState d
  have fm : ∀ q, f.getMem q = d.getMem q := fun _ => rfl
  change DataAt (tapePrefix ++ (tapeTable ++ tapeTags)) 0xfffb30 s at input
  obtain ⟨head, tail⟩ := split_data (b := 0xfffe00) input (by rw [prefix_len]) (by rw [prefix_len])
  have tl : (tapeTable ++ tapeTags).length = 512 := by rw [List.length_append, table_len, tags_len]
  have saved : DataAt (tapeTable ++ tapeTags) 0xff6000 f := by
    intro i hi
    have h := hi; rw [tl] at h
    rw [fm, read_away md (by unfold MEMORY_BYTES; omega) (.inl (by omega)), cm, wb i (by omega), am]
    exact tail i hi
  obtain ⟨dict, tags⟩ := split_data (b := 0xff6130) saved (by rw [table_len]) (by rw [table_len])
  have init : Frame f 0 := ⟨dsp, rfl, d11, rfl, rfl, dict, tags, by intro j hj; omega⟩
  obtain ⟨g, sg, pg, frame, mg⟩ := loop hc 104 0 rfl f init rfl
  have sh := symRun_sound doneBlk (show CodeAt im 0x37f4 [0x8e4ff06f#32] from
    CodeAt.sub hc 24 1 (by decide)) g pg trivial
  let h := doneBlk.res.toState g
  have hm : ∀ q, h.getMem q = g.getMem q := fun _ => rfl
  have first : DataAt tapePrefix 0xfff9f0 h := by
    intro i hi
    have h' := hi; rw [prefix_len] at h'
    rw [hm, read_away mg (by unfold MEMORY_BYTES; omega) (.inl (by omega)), fm,
      wd i (by omega), cm, read_away mb (by unfold MEMORY_BYTES; omega) (.inr (by omega)), am]
    exact head i hi
  have last : DataAt suffix 0xfffcc0 h := by
    intro i hi
    rw [suffix_len] at hi
    exact frame.wrote i (by omega)
  have hchain := e |>.trans sa |>.trans sb |>.trans sc |>.trans sd |>.trans sf |>.trans sg |>.trans sh
  refine ⟨h, hchain, rfl, frame.sp, ?_, ?_⟩
  · rw [← full_disk]
    exact joinData first last (by rw [prefix_len]) (by rw [prefix_len])
  · intro x hx
    simp only [List.forall_mem_singleton] at hx
    rw [hm, mg _ (by simp; omega), fm, md _ (by simp; omega), cm, mb _ (by simp; omega), am]

end ShrincsGolfCandidate.S2769.Machine.VfTape
