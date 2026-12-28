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

private theorem add_small (a b : Nat) : W a + W b = W (a + b) := by
  simp only [W, ← BitVec.ofNat_add]

private theorem W_congr {a b : Nat} (h : a = b) : W a = W b := congrArg W h

private theorem mem_toState_nil {st : SymState} (h : st.mem = []) (s : MachineState) (p : Word) :
    ∀ q, (st.toState s p).getMem q = s.getMem q := fun _ => by
  simp [SymState.toState_getMem, h, memEval]

private theorem desc_order : ∀ i < 6,
    (decodeDesc (descWords.getD i 0)).c0 < (decodeDesc (descWords.getD i 0)).E := by decide +kernel

private theorem flags_lt4 : ∀ i < 6, (decodeDesc (descWords.getD i 0)).flags < 4 := by decide +kernel

private theorem pad_flag : ∀ i < 6,
    ((decodeDesc (descWords.getD i 0)).flags / 2) % 2 = 1 ↔ i < 2 := by decide +kernel

private theorem cap_flag : ∀ i < 6,
    (decodeDesc (descWords.getD i 0)).flags % 2 = 1 ↔ (2 ≤ i ∧ i < 5) := by decide +kernel

private theorem flags_pad_add (f : Nat) (hf : f < 4) :
    ((W f &&& 2#64) <<< ((1#64 : Word).toNat % 64)) = W (if (f / 2) % 2 = 1 then 4 else 0) := by
  rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> decide

private theorem clean_after_emitted {s u : MachineState} {dst : Nat} {cs : List Cell}
    (he : Emitted s u dst cs) (hclean : Clean s dst) :
    Clean u (dst + 4 * cs.length) :=
  fun i ha hlo hhi =>
    (he.2.slot i ha (by change i + 4 ≤ 2 ^ 24; omega) (.inr hlo)).trans (hclean i ha (by omega) hhi)

private def save (i : Nat) := if i < 5 then 2 else 0
private def leftCost (i : Nat) := (5 - i) * 2

def vend : List (BitVec 32) := [0x00129293#32, 0x005484b3#32, 0x00840413#32, 0x38a41063#32, 0x9a9fe06f#32]
def vcheck : List (BitVec 32) := [0x002b7293#32, 0xb81ff06f#32]
shrincs_block bVCheck := symRun {} vcheck 0x2b58#64 2
shrincs_block bVPadAdd := symRun {} (vend.take 2) 0x26dc#64 2
shrincs_block bVNext := symRun {} ((vend.drop 2).take 2) 0x26e4#64 2
shrincs_block bVFin := symRun {} (vend.drop 4) 0x26ec#64 1

private theorem vtab_run {im : Image} (hc : CodeAt im 0x2a68 vloop60)
    (hchk : CodeAt im 0x2b58 vcheck) (hend : CodeAt im 0x26dc vend)
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES)
    {ti dst : Nat} {bs : BitSt} {s : MachineState}
    (hti : ti < 6) (hav : bs.avail ≤ 64) (hd : dst % 4 = 0)
    (hidx : (runTab (descWords.getD ti 0) bs).2.2.idx ≤ 38)
    (hdst : dst + 4 * (runTab (descWords.getD ti 0) bs).1.length ≤ 0xfff7b0)
    (hdesc : DataAt (wordsLE descWords) src s)
    (hwt : DataAt (wordsLE weightWords) (src + 48) s)
    (blank : Clean s dst) (hpc : s.pc = 0x2a68)
    (hx8 : s.getReg .x8 = W (src + 8 * ti))
    (hx9 : s.getReg .x9 = W dst)
    (hx10 : s.getReg .x10 = W (src + 48))
    (hx11 : s.getReg .x11 = W (src + 48 + 8 * bs.idx))
    (hx12 : bs.avail ≠ 0 → s.getReg .x12 = bs.buf)
    (hx13 : s.getReg .x13 = W bs.avail)
    (hx31 : s.getReg .x31 = 0xffffffffff010000#64) :
    let res := runTab (descWords.getD ti 0) bs
    ∃ t, Steps im s (res.2.1 - 2 - save ti) (res.2.1 - 2 - save ti) t ∧ t.pc = 0x26e4 ∧
      Emitted s t dst res.1 ∧
      t.getReg .x8 = W (src + 8 * ti) ∧
      t.getReg .x9 = W (dst + 4 * res.1.length) ∧
      t.getReg .x10 = W (src + 48) ∧
      t.getReg .x11 = W (src + 48 + 8 * res.2.2.idx) ∧
      (res.2.2.avail ≠ 0 → t.getReg .x12 = res.2.2.buf) ∧
      t.getReg .x13 = W res.2.2.avail ∧
      t.getReg .x31 = 0xffffffffff010000#64 := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨u4, hsu4, hu4_pc, he24, hu4_x9, hu4_x11, hu4_x12, hu4_x13, hu4_x8, hu4_x10, hu4_x31, hu4_x22⟩ :=
    vprefix60 hc hsrc_al hsrc_lo hsrc_hi hti hav hd hidx hdst
      hdesc hwt blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
  set w := descWords.getD ti 0
  set td := decodeDesc w
  set capOut := if td.flags % 2 = 1 then capCells td else []
  set capCost := if td.flags % 2 = 1 then 19 else 13
  set d0max := min td.c0 td.E
  set r0 := runD0 td 0 (d0max + 1) bs
  set padOut := if (td.flags / 2) % 2 = 1 then [0#32] else []
  have hfl : td.flags < 4 := flags_lt4 ti hti
  have hu4_pc' : u4.pc = 0x2b58#64 := hu4_pc
  let u := bVCheck.res.toState u4
  have hs1 : Steps im u4 2 2 u := symRun_sound bVCheck hchk u4 hu4_pc' trivial
  have ur : RegsPreserved [.x5] u4 u := SymState.regsPreserved rfl u4 _
  have um : ∀ q, u.getMem q = u4.getMem q := fun _ => rfl
  have hu_pc : u.pc = 0x26dc#64 := rfl
  have hu_x5 : u.getReg .x5 = W td.flags &&& 2#64 := by
    simp only [u, Result.toState_getReg, RegFile.get, BinOp.eval, bVCheck.res, E.eval, hu4_x22]
  have hu_x9 : u.getReg .x9 = W (dst + 4 * capOut.length + 4 * r0.1.length) :=
    (ur .x9 (by decide)).trans hu4_x9
  let t := bVPadAdd.res.toState u
  have hs2 : Steps im u 2 2 t := symRun_sound bVPadAdd (CodeAt.sub hend 0 2 (by decide)) u hu_pc trivial
  have tr : RegsPreserved [.x5, .x9] u t := SymState.regsPreserved rfl u _
  have tm : ∀ q, t.getMem q = u4.getMem q := fun q => (show t.getMem q = u.getMem q from rfl).trans (um q)
  have htrp : RegsPreserved [.x5, .x9] u4 t := ur.trans tr (by decide) (fun _ h => h)
  have ht_x9 : t.getReg .x9 = W (dst + 4 * ((capOut ++ r0.1) ++ padOut).length) := by
    simp only [t, Result.toState_getReg, RegFile.get, BinOp.eval, bVPadAdd.res, E.eval, hu_x9, hu_x5]
    change W (dst + 4 * capOut.length + 4 * r0.1.length) + (W td.flags &&& 2#64) <<< ((1#64 : Word).toNat % 64) = _
    rw [flags_pad_add td.flags hfl, add_small, List.length_append, List.length_append]
    apply W_congr; simp only [padOut]; split_ifs <;> simp <;> omega
  have he_t : Emitted s t dst ((capOut ++ r0.1) ++ padOut) := by
    have hcl : Clean u4 (dst + 4 * (capOut ++ r0.1).length) := clean_after_emitted he24 blank
    by_cases hp1 : (td.flags / 2) % 2 = 1
    · have hpo : padOut = [0#32] := if_pos hp1
      have hpad : Emitted u4 u4 (dst + 4 * (capOut ++ r0.1).length) [0#32] := by
        refine ⟨fun i hi => ?_, ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩
        rw [List.length_singleton] at hi; obtain rfl : i = 0 := by omega
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
        have hlen_c : dst + 4 * (capOut ++ r0.1).length + 4 ≤ 0xfff7b0 := by
          change dst + 4 * ((capOut ++ r0.1) ++ padOut).length ≤ 0xfff7b0 at hdst
          rw [hpo, List.length_append, List.length_singleton] at hdst; omega
        exact hcl _ (by omega) (le_refl _) hlen_c
      have hlen_c : dst + 4 * (capOut ++ r0.1).length + 4 * 1 ≤ MEMORY_BYTES := by
        change dst + 4 * ((capOut ++ r0.1) ++ padOut).length ≤ 0xfff7b0 at hdst
        rw [hpo, List.length_append, List.length_singleton] at hdst; omega
      rw [hpo]; exact (he24.append hpad hd hlen_c).congr tm
    · have hpo : padOut = [] := if_neg hp1
      rw [hpo, List.append_nil]; exact he24.congr tm
  have flag : (td.flags / 2) % 2 = 1 ↔ ti < 2 := pad_flag ti hti
  have flag1 : td.flags % 2 = 1 ↔ (2 ≤ ti ∧ ti < 5) := cap_flag ti hti
  have lt : td.c0 < td.E := desc_order ti hti
  have hsteps_eq : (capCost + 1 + r0.2.1) + 2 + 2 = (runTab w bs).2.1 - 2 - save ti := by
    change _ = ((if td.flags % 2 = 1 then 21 else 13) + (if td.c0 < td.E then 3 else 4) + r0.2.1 +
        (if (td.flags / 2) % 2 = 1 then 4 else 2) + 2) - 2 - save ti
    dsimp only [capCost, save]
    split_ifs <;> omega
  refine ⟨t, by rw [← hsteps_eq]; exact (hsu4.trans hs1).trans hs2, rfl, he_t,
    (htrp .x8 (by decide)).trans hu4_x8, ht_x9,
    (htrp .x10 (by decide)).trans hu4_x10,
    (htrp .x11 (by decide)).trans hu4_x11,
    fun h => (htrp .x12 (by decide)).trans (hu4_x12 h),
    (htrp .x13 (by decide)).trans hu4_x13,
    (htrp .x31 (by decide)).trans hu4_x31⟩

private theorem vtabs_run {im : Image} (hc : CodeAt im 0x2a68 vloop60)
    (hchk : CodeAt im 0x2b58 vcheck) (hend : CodeAt im 0x26dc vend)
    {src : Nat} (hsrc_al : src % 8 = 0) (hsrc_lo : 0xfff7b0 ≤ src) (hsrc_hi : src + 352 ≤ MEMORY_BYTES) :
    ∀ (k ti dst : Nat) (bs : BitSt) (s : MachineState),
      1 ≤ k → ti + k = 6 → bs.avail ≤ 64 → dst % 4 = 0 →
      (runTabs (descWords.drop ti) bs).2.2.idx ≤ 38 →
      dst + 4 * (runTabs (descWords.drop ti) bs).1.length ≤ 0xfff7b0 →
      DataAt (wordsLE descWords) src s →
      DataAt (wordsLE weightWords) (src + 48) s →
      Clean s dst → s.pc = 0x2a68 →
      s.getReg .x8 = W (src + 8 * ti) →
      s.getReg .x9 = W dst →
      s.getReg .x10 = W (src + 48) →
      s.getReg .x11 = W (src + 48 + 8 * bs.idx) →
      (bs.avail ≠ 0 → s.getReg .x12 = bs.buf) →
      s.getReg .x13 = W bs.avail →
      s.getReg .x31 = 0xffffffffff010000#64 →
      let res := runTabs (descWords.drop ti) bs
      ∃ t, Steps im s (res.2.1 - leftCost ti) (res.2.1 - leftCost ti) t ∧ t.pc = 0x26ec ∧
        Emitted s t dst res.1 ∧
        t.getReg .x9 = W (dst + 4 * res.1.length) ∧
        t.getReg .x11 = W (src + 48 + 8 * res.2.2.idx) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro ti dst bs s _ htik hav hd hidx hdst hdesc hwt blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    have hti : ti < 6 := by omega
    have hdrop : descWords.drop ti = descWords.getD ti 0 :: descWords.drop (ti + 1) := by
      have hlen : ti < descWords.length := by rw [descWords_len]; exact hti
      rw [List.drop_eq_getElem_cons hlen, List.getD_eq_getElem _ _ hlen]
    rw [hdrop]; dsimp only [runTabs]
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
      vtab_run hc hchk hend hsrc_al hsrc_lo hsrc_hi hti hav hd hidx1 hdst1 hdesc hwt blank hpc hx8 hx9 hx10 hx11 hx12 hx13 hx31
    change Emitted s u1 dst rt.1 at he1
    change u1.getReg .x9 = W (dst + 4 * rt.1.length) at hu1_x9
    change u1.getReg .x11 = W (src + 48 + 8 * rt.2.2.idx) at hu1_x11
    change (rt.2.2.avail ≠ 0 → u1.getReg .x12 = rt.2.2.buf) at hu1_x12
    change u1.getReg .x13 = W rt.2.2.avail at hu1_x13
    let p2 := bVNext.res.pc.eval u1
    let u2 := bVNext.res.st.toState u1 p2
    have hs2 : Steps im u1 2 2 u2 := symRun_sound bVNext (CodeAt.sub hend 2 2 (by decide)) u1 hu1_pc trivial
    have hu2_rp : RegsPreserved [.x8] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_x8 : u2.getReg .x8 = W (src + 8 * (ti + 1)) := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bVNext.res, E.eval, hu1_x8]
      exact (add_small _ 8).trans (W_congr (by omega))
    have hbeq : (u1.getReg .x8 + 8#64 == u1.getReg .x10) = decide (k = 0) := by
      have h : u1.getReg .x8 + 8#64 = W (src + 8 * (ti + 1)) := by
        rw [hu1_x8]; exact (add_small _ 8).trans (W_congr (by omega))
      rw [h, hu1_x10]
      by_cases hk0 : k = 0
      · rw [decide_eq_true hk0]; have : ti + 1 = 6 := by omega
        rw [this, beq_iff_eq]
      · rw [decide_eq_false hk0, beq_eq_false_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega
    have he2 : Emitted s u2 dst rt.1 := he1.congr (mem_toState_nil rfl u1 p2)
    have hrt_cost : 4 ≤ rt.2.1 := by
      have h1 : 4 ≤ (if (decodeDesc (descWords.getD ti 0)).flags % 2 = 1 then 21 else 13) := by split_ifs <;> omega
      change 4 ≤ (if (decodeDesc (descWords.getD ti 0)).flags % 2 = 1 then 21 else 13) + _ + _ + _ + 2
      omega
    cases k with
    | zero =>
      have hdrop_nil : descWords.drop (ti + 1) = [] := List.drop_eq_nil_of_le (by rw [descWords_len]; omega)
      have hu2_pc : u2.pc = 0x26ec#64 := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVNext.res, E.eval, hbeq, decide_true]
        rfl
      have hti5 : ti = 5 := by omega
      have hsteps : rt.2.1 - 2 - save ti + 2 = (rt.2.1 + 0) - leftCost ti := by
        subst hti5; dsimp only [save, leftCost]; split_ifs <;> omega
      have hrest0 : rest = ([], 0, rt.2.2) := by simp only [rest, hdrop_nil, runTabs]
      refine ⟨u2, ?_, hu2_pc, ?_, ?_, ?_⟩
      · rw [hrest0]; exact Steps.of_eq (hsu1.trans hs2) hsteps hsteps
      · rw [hrest0, List.append_nil]; exact he2
      · rw [hrest0, List.append_nil]; exact (hu2_rp .x9 (by decide)).trans hu1_x9
      · rw [hrest0]; exact (hu2_rp .x11 (by decide)).trans hu1_x11
    | succ k' =>
      have hu2_pc : u2.pc = 0x2a68#64 := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bVNext.res, E.eval, hbeq,
          decide_eq_false (Nat.succ_ne_zero k'), Bool.not_false, ↓reduceIte]
      have hdesc2 : DataAt (wordsLE descWords) src u2 :=
        he2.keep_data hdesc (by omega) (by rw [wordsLE_length, descWords_len]; omega)
      have hwt2 : DataAt (wordsLE weightWords) (src + 48) u2 :=
        he2.keep_data hwt (by omega) (by rw [wordsLE_length, weightWords_len]; omega)
      have blank2 : Clean u2 (dst + 4 * rt.1.length) := clean_after_emitted he2 blank
      have hav2 : rt.2.2.avail ≤ 64 := runTab_avail_le (descWords.getD ti 0) bs hav
      obtain ⟨t, hst, htpc, het, htx9, htx11⟩ :=
        ih (ti + 1) (dst + 4 * rt.1.length) rt.2.2 u2 (by omega) (by omega) hav2 (by omega)
          (by rw [hdrop] at hidx; exact hidx) hdst_all hdesc2 hwt2 blank2 hu2_pc hu2_x8
          ((hu2_rp .x9 (by decide)).trans hu1_x9)
          ((hu2_rp .x10 (by decide)).trans hu1_x10)
          ((hu2_rp .x11 (by decide)).trans hu1_x11)
          (fun h => (hu2_rp .x12 (by decide)).trans (hu1_x12 h))
          ((hu2_rp .x13 (by decide)).trans hu1_x13)
          ((hu2_rp .x31 (by decide)).trans hu1_x31)
      have hrest_ge : leftCost (ti + 1) ≤ rest.2.1 := by
        have hlen : (descWords.drop (ti + 1)).length = k' + 1 := by rw [List.length_drop, descWords_len]; omega
        have hge : ∀ (l : List Nat) (b : BitSt), 10 * l.length ≤ (runTabs l b).2.1 := by
          intro l; induction l with
          | nil => intro _; simp [runTabs]
          | cons a as ihl =>
            intro b
            have h1 : 10 ≤ (runTab a b).2.1 := by
              have hc : 10 ≤ (if (decodeDesc a).flags % 2 = 1 then 21 else 13) := by split_ifs <;> omega
              change 10 ≤ (if (decodeDesc a).flags % 2 = 1 then 21 else 13) + _ + _ + _ + 2; omega
            have h2 := ihl (runTab a b).2.2
            change 10 * (as.length + 1) ≤ (runTab a b).2.1 + (runTabs as (runTab a b).2.2).2.1
            omega
        have hrest_lb : 10 * (descWords.drop (ti + 1)).length ≤ rest.2.1 := hge (descWords.drop (ti + 1)) rt.2.2
        dsimp only [leftCost]; omega
      have hsteps : rt.2.1 - 2 - save ti + 2 + (rest.2.1 - leftCost (ti + 1)) =
          (rt.2.1 + rest.2.1) - leftCost ti := by
        dsimp only [save, leftCost] at hrest_ge ⊢; split_ifs <;> omega
      refine ⟨t, Steps.of_eq ((hsu1.trans hs2).trans hst) hsteps hsteps, htpc,
        he2.append het hd (by change dst + 4 * (rt.1.length + rest.1.length) ≤ 2 ^ 24; omega), ?_, htx11⟩
      rw [htx9, List.length_append]
      change W (dst + 4 * rt.1.length + 4 * rest.1.length) = W (dst + 4 * (rt.1.length + rest.1.length))
      exact W_congr (by omega)

def vload : List (BitVec 32) := [0xd1a10413#32, 0x00ffd4b7#32, 0xf8048493#32, 0xff043283#32, 0xff843303#32, 0xfe54b823#32, 0xfe64bc23#32, 0x03040513#32, 0x03040593#32, 0x00000693#32, 0xff010fb7#32]
shrincs_block bLoad := symRun {} vload 0x2a3c#64 11
def coreCode : List (BitVec 32) := vload ++ vloop60 ++ vcheck
theorem coreCode_len : coreCode.length = 73 := rfl

theorem cw_install_core {im : Image} {s : MachineState}
    (hc : CodeAt im 0x2a3c coreCode) (hend : CodeAt im 0x26dc vend) (hp : s.pc = 0x2a3c)
    (hx2 : s.getReg .x2 = 0xffffc6#64)
    (blank : Clean s 0xffcf80)
    (hm : DataAt (part 6) 0xfffcd0 s)
    (hpkt : DataAt packet 0xfffce0 s) :
    ∃ t, Steps im s 23379 23379 t ∧ t.pc = 0x1094 ∧
      DataAt (part 6) 0xffcf70 t ∧
      DataAt (serial expectedCells) 0xffcf80 t ∧
      MemEqOutside [(0xffcf70, 0xfff7b0)] s t ∧
      t.getReg .x11 = W (0xfffce0 + 352) ∧ t.getReg .x9 = W 0xfff7b0 := by
  have hm_mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hm_len : (part 6).length = 16 := by decide +kernel
  let src : Nat := 0xfffce0
  have hsrc_al : src % 8 = 0 := by unfold src; decide
  have hsrc_lo : 0xfff7c0 ≤ src := by unfold src; decide
  have hsrc_hi : src + 352 ≤ MEMORY_BYTES := by unfold src; decide
  change DataAt packet src s at hpkt
  have hcE : CodeAt im 0x2a3c vload := CodeAt.sub hc 0 11 (by decide)
  have hcLoop : CodeAt im 0x2a68 vloop60 := CodeAt.sub hc 11 60 (by decide)
  have hcChk : CodeAt im 0x2b58 vcheck := CodeAt.sub hc 71 2 (by decide)
  have hob : bLoad.res.obligs s := by
    simp only [bLoad.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx2]
    decide
  let u1 := bLoad.res.toState s
  have hs1 : Steps im s 11 11 u1 := symRun_sound bLoad hcE s hp hob
  have hu1_masks : DataAt (part 6) 0xffcf70 u1 := by
    intro i hi
    rw [hm_len] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h0 : u1.getMem (W (0xffcf70 + 8 * 0)) = s.getMem (W (0xfffcd0 + 8 * 0)) := by
        rw [show u1.getMem (W (0xffcf70 + 8 * 0)) = memEval s bLoad.res.st.mem (W (0xffcf70 + 8 * 0)) from
          Result.toState_getMem bLoad.res s _]
        simp only [bLoad.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2]
        rw [if_neg (by decide), if_pos (by decide)]
        exact congrArg s.getMem (by decide)
      rw [h0]; exact hm 0 (by rw [hm_len]; decide)
    · have h1 : u1.getMem (W (0xffcf70 + 8 * 1)) = s.getMem (W (0xfffcd0 + 8 * 1)) := by
        rw [show u1.getMem (W (0xffcf70 + 8 * 1)) = memEval s bLoad.res.st.mem (W (0xffcf70 + 8 * 1)) from
          Result.toState_getMem bLoad.res s _]
        simp only [bLoad.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2]
        rw [if_pos (by decide)]
        exact congrArg s.getMem (by decide)
      rw [h1]; exact hm 1 (by rw [hm_len]; decide)
  have hu1_out : MemEqOutside [(0xffcf70, 0xffcf80)] s u1 := by
    unfold u1 Result.toState
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [bLoad.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have out := hb _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> simp only [Addr.eval,E.eval,hx2] <;> rintro rfl
    · exact (by decide : ¬((W 0xffcf78).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf78).toNat)) out
    · exact (by decide : ¬((W 0xffcf70).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf70).toNat)) out
  have blank1 : Clean u1 0xffcf80 := by
    intro i ha hb hz
    rw [← blank i ha hb hz]
    unfold RankBoot.read MachineState.getWord32
    rw [hu1_out _ (by simp only [List.forall_mem_singleton,alignToDword_toNat,W,bv_ofNat_toNat_of_lt (show i < 2^64 by omega)];omega)]
  have hpkt_eq : packet = wordsLE descWords ++ wordsLE weightWords := by
    simp only [packet, descWords, weightWords, wordsLE, ← List.flatMap_append, List.take_append_drop]
  rw [hpkt_eq] at hpkt
  obtain ⟨hd0, hw0⟩ := split_data (b := src + 48) hpkt (by rw [wordsLE_length, descWords_len]) (by rw [wordsLE_length, descWords_len])
  have hdesc1 : DataAt (wordsLE descWords) src u1 :=
    DpBoot.keep_data hd0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, descWords_len]; omega)
  have hwt1 : DataAt (wordsLE weightWords) (src + 48) u1 :=
    DpBoot.keep_data hw0 (fun q hq _ => hu1_out q (by simp; omega)) (by rw [wordsLE_length, weightWords_len]; omega)
  have hu1_x8 : u1.getReg .x8 = W (src + 8 * 0) := by
    simp only [u1, Result.toState_getReg, RegFile.get, BinOp.eval, bLoad.res, E.eval, hx2]; unfold src; decide
  have hu1_x10 : u1.getReg .x10 = W (src + 48) := by
    simp only [u1, Result.toState_getReg, RegFile.get, BinOp.eval, bLoad.res, E.eval, hx2]; unfold src; decide
  have hu1_x11 : u1.getReg .x11 = W (src + 48 + 8 * 0) := hu1_x10
  have hstats := expected_stats
  have hdrop0 : descWords.drop 0 = descWords := rfl
  obtain ⟨u2, hsu2, hu2_pc, he2, hu2_x9, hu2_x11⟩ :=
    vtabs_run hcLoop hcChk hend (src := src) hsrc_al (by omega) hsrc_hi
      6 0 0xffcf80 ⟨0, 0#64, 0⟩ u1 (by decide) rfl (by decide) (by decide)
      (by rw [hdrop0]; exact hstats.2.2.le)
      (by rw [hdrop0]; change 0xffcf80 + 4 * expectedCells.length ≤ 0xfff7b0; rw [hstats.1])
      hdesc1 hwt1 blank1 rfl hu1_x8
      (by simp only [u1,Result.toState_getReg,RegFile.get,BinOp.eval,bLoad.res,E.eval,hx2])
      hu1_x10 hu1_x11
      (by intro h; exact absurd rfl h)
      (by simp only [u1,Result.toState_getReg,RegFile.get,BinOp.eval,bLoad.res,E.eval,hx2])
      rfl
  let t := bVFin.res.toState u2
  have hs3 : Steps im u2 1 1 t := symRun_sound bVFin (CodeAt.sub hend 4 1 (by decide)) u2 hu2_pc trivial
  have ht_pc : t.pc = 0x1094 := rfl
  have ht_mem : ∀ q, t.getMem q = u2.getMem q := fun _ => rfl
  have htot : Steps im s 23379 23379 t := by
    have h := (hs1.trans hsu2).trans hs3
    rw [hdrop0] at h
    have hlc0 : leftCost 0 = 10 := rfl
    rw [hlc0] at h
    change Steps im s (11 + (allResult.2.1 - 10) + 1) (11 + (allResult.2.1 - 10) + 1) t at h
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
  have ht_x8 : t.getReg .x11 = W (src + 352) := by
    change u2.getReg .x11 = _
    rw [hu2_x11, hdrop0]
    change W (src + 48 + 8 * allResult.2.2.idx) = W (src + 352)
    rw [hstats.2.2]
  have ht_x9 : t.getReg .x9 = W 0xfff7b0 := by
    have h : t.getReg .x9 = u2.getReg .x9 := rfl
    rw [h, hu2_x9, hdrop0]
    change W (0xffcf80 + 4 * expectedCells.length) = W 0xfff7b0
    rw [hstats.1]
  exact ⟨t, htot, ht_pc, ht_masks, ht_ranks, ht_out, ht_x8, ht_x9⟩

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

variable {im : Image} {s t : MachineState} {i : Nat}

def headH : List (BitVec 32) := [0x0005b283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x2b048513#32, 0x24d0006f#32]
def patchA : List (BitVec 32) := [0x00058413#32, 0x0a048593#32, 0x29048613#32, 0x2dc0006f#32]
def patchB : List (BitVec 32) := [0x01de0e33#32, 0x4110006f#32]
def vmidCode : List (BitVec 32) := [0x00846283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x00b4e463#32, 0xfec4e6e3#32, 0x00440413#32, 0xfea492e3#32, 0x00300e93#32, 0x038e9e93#32, 0xfa300f13#32, 0x3490006f#32]
def vendCode : List (BitVec 32) := [0x01c4b023#32, 0x00848493#32, 0x17f4e2e3#32, 0x25048513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32]
def vlateCode : List (BitVec 32) := [0x34048f93#32, 0x00000293#32, 0x00840383#32, 0x00140413#32, 0x00729293#32, 0x007282b3#32, 0xfe03d8e3#32, 0x05c28e13#32, 0xe67e6c63#32, 0x003e1e13#32, 0x009e0e33#32, 0x000e3e03#32, 0xe7e39463#32, 0xa51fe06f#32]

shrincs_block limitV := symRun {} ((headH.drop 0).take 6) 0x1094#64 6
shrincs_block argsV := symRun {} ((patchA.drop 0).take 4) 0x1af4#64 4
shrincs_block divV := symRun {} ((vmidCode.drop 1).take 4) 0x1de0#64 4
shrincs_block testV := symRun {} ((vmidCode.drop 5).take 1) 0x1df0#64 1
shrincs_block advV := symRun {} ((vmidCode.drop 6).take 2) 0x1df4#64 2
shrincs_block setupV := symRun {} ((vmidCode.drop 8).take 4) 0x1dfc#64 4
shrincs_block endV := symRun {} ((vlateCode.drop 0).take 1) 0x2950#64 1
shrincs_block resetV := symRun {} ((vlateCode.drop 1).take 1) 0x2954#64 1
shrincs_block digitV := symRun {} ((vlateCode.drop 3).take 4) 0x295c#64 4
shrincs_block dispatchV := symRun {} ((vlateCode.drop 7).take 2) 0x296c#64 2
shrincs_block copyV := symRun {} ((vlateCode.drop 9).take 4) 0x2974#64 4
shrincs_block hopV := symRun {} ((vlateCode.drop 13).take 1) 0x2984#64 1
shrincs_block incV := symRun {} ((patchB.drop 0).take 2) 0x13d4#64 2
shrincs_block storeV := symRun {} ((vendCode.drop 0).take 3) 0x1fe8#64 3
shrincs_block padV := symRun {} ((vendCode.drop 3).take 1) 0x1ff4#64 1
shrincs_block clearV := symRun {} ((vendCode.drop 4).take 3) 0x1ff8#64 3

def vdivCells : List (BitVec 32) := divCells.take 10 ++ (divCells.drop 41).take 2
def vpacked := limit ++ (serial vdivCells ++ rodec)
theorem hvdiv : vdivCells.length = 12 := by decide +kernel
theorem hvdivs : (serial vdivCells).length = 48 := by rw [size,hvdiv]
theorem hstream : rodec.length = 301 := by decide +kernel
theorem vlen : vpacked.length = 357 := by
  rw [vpacked,List.length_append,List.length_append,hlimit,hvdivs,hstream]

def rows := infoBlock ++ (List.replicate 136 0 ++ rounds)
theorem rows_len : rows.length = 832 := by
  rw [rows,List.length_append,List.length_append,hmeta,hrnd,List.length_replicate]

def row (i : Nat) : Word := bytesToWordLE ((rows.drop (8*i)).take 8)
def start (i : Nat) : Nat := ([0, 1, 3, 4, 5, 6, 8, 11, 12, 17, 26, 33, 43, 47, 48, 50, 59, 60, 62, 63, 64, 65, 67, 70, 71, 76, 86, 93, 103, 110, 112, 114, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 143, 144, 145, 146, 147, 150, 151, 156, 166, 173, 183, 187, 189, 191, 192, 198, 206, 209, 216, 219, 224, 227, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 263, 272, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 301] : List Nat).getD i 0
def digits (i : Nat) := start (i+1) - start i - 1
def digit (p : Nat) : Word := (rodec[p]?.getD 0).signExtend 64
def more (p : Nat) := !BitVec.slt (digit p) 0#64
def acc (p : Nat) : Nat → Word
  | 0 => 0
  | n+1 => (acc p n <<< 7) + digit (p+n)
def lastDigit (i : Nat) := digit (start i + digits i)
def encoded (i : Nat) := acc (start i) (digits i + 1) + 92#64
def plain (i : Nat) := BitVec.ult (encoded i) (lastDigit i)
def bump (i : Nat) := lastDigit i == 0xffffffffffffffa3#64
def refIndex (i : Nat) := i - (-(encoded i)).toNat
def dispatchCost (i : Nat) := if plain i then 2 else if bump i then 9 else 6
def rowCost (i : Nat) := 1 + 5 * (digits i + 1) + dispatchCost i + 3
def bill : Nat → Nat
  | 0 => 0
  | i+1 => bill i + rowCost i

-- Check the variable-length boundaries and both targets of the unsigned comparison.
theorem boundaries : ∀ i < 104,
    start i + digits i + 1 = start (i+1) ∧ start (i+1) ≤ 301 ∧
    (∀ j < digits i, more (start i+j) = true) ∧ more (start i + digits i) = false := by
  decide +kernel

theorem values : ∀ i < 104,
    if plain i then encoded i = row i else
      refIndex i < i ∧ (encoded i <<< 3) + W (0xfffa70 + 8*i) = W (0xfffa70 + 8*refIndex i) ∧
      (if bump i then row (refIndex i) + 0x0300000000000000#64 else row (refIndex i)) = row i := by
  decide +kernel

theorem bill_eq : bill 104 = 2258 := by decide +kernel

structure Fixed (s : MachineState) (i : Nat) : Prop where
  dst : s.getReg .x9 = W (0xfffa70 + 8*i)
  inc : s.getReg .x29 = 0x0300000000000000#64
  tag : s.getReg .x30 = 0xffffffffffffffa3#64
  stop : s.getReg .x31 = W 0xfffdb0

structure Input (s : MachineState) (i j : Nat) : Prop extends Fixed s i where
  src : s.getReg .x8 = W (0xfffe70 + (start i + j))
  val : s.getReg .x5 = acc (start i) j

theorem oneDigit (hc : CodeAt im 0x2950 vlateCode) (hp : s.pc = 0x2958)
    {suf : List Byte} (hsuf : suf.length ≤ 88) (ld : DataAt (rodec ++ suf) 0xfffe78 s) {j : Nat} (r : Input s i j) (hb : start i + j < 301) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if more (start i+j) then 0x2958 else 0x296c) ∧
      Input t i (j+1) ∧ t.getReg .x7 = digit (start i+j) ∧ ∀ q, t.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.LB .x7 .x8 8#12)) :=
    (CodeAt.fetch_at hc 2 0x00840383#32 rfl s hp).trans rfl
  have a : s.getReg .x8 + signExtend12 8#12 = W (0xfffe78 + (start i+j)) := by
    rw [r.src,show signExtend12 8#12 = W 8 from rfl,W,W,W,bv_ofNat_add]
    congr 1
    omega
  have valid : accessValid (s.getReg .x8 + signExtend12 8#12) 1 = true := by
    rw [a]
    apply accessValid_of_nat _ 1 _ (Nat.mod_one _)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    unfold MEMORY_BYTES
    omega
  let u := (s.setReg .x7 (digit (start i+j))).setPC 0x295c
  have su : Steps im s 1 1 u := by
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (m := .load .b .x7 .x8 (signExtend12 8#12)) rfl s]
    rw [a] at valid
    simp only [Micro.exec, LoadKind.width, valid, if_true, LoadKind.read,a,hp,
      Lz.getByte_of_dataAt (by decide : 0xfffe78 % 8 = 0) ld (start i+j) (by rw [List.length_append, hstream]; omega) (by omega),
      List.getElem?_append_left (show start i + j < rodec.length by rw [hstream]; omega)]
    rfl
  have go := symRun_sound digitV (CodeAt.sub hc 3 4 (by decide)) u rfl trivial
  let t := digitV.res.toState u
  have h7 : u.getReg .x7 = digit (start i+j) := rfl
  refine ⟨t,su.trans go,?_,⟨⟨r.dst,r.inc,r.tag,r.stop⟩,?_,?_⟩,h7,fun _ => rfl⟩
  · change (if !BitVec.slt (u.getReg .x7) 0#64 then _ else _) = _
    rw [h7]
    rfl
  · change s.getReg .x8 + 1#64 = _
    rw [r.src,← Nat.add_assoc,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  · change (s.getReg .x5 <<< 7) + digit (start i+j) = _
    rw [r.val,acc]

theorem readRow (hc : CodeAt im 0x2950 vlateCode) (hp : s.pc = 0x2958)
    {suf : List Byte} (hsuf : suf.length ≤ 88) (ld : DataAt (rodec ++ suf) 0xfffe78 s) (hi : i < 104) (r : Input s i 0) :
    ∃ t, Steps im s (5*(digits i+1)) (5*(digits i+1)) t ∧ t.pc = 0x296c ∧
      Input t i (digits i+1) ∧ t.getReg .x7 = lastDigit i ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨h1,h2,h3,h4⟩ := boundaries i hi
  have run : ∀ n ≤ digits i, ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = 0x2958 ∧
      Input t i n ∧ ∀ q, t.getMem q = s.getMem q := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,fun _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨u,su,up,ru,mu⟩ := ih (by omega)
      obtain ⟨v,uv,vp,rv,_,mv⟩ := oneDigit hc up hsuf (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
      rw [h3 n hn,if_pos rfl] at vp
      rw [Nat.mul_succ]
      exact ⟨v,su.trans uv,vp,rv,fun q => (mv q).trans (mu q)⟩
  obtain ⟨u,su,up,ru,mu⟩ := run _ le_rfl
  obtain ⟨v,uv,vp,rv,v7,mv⟩ := oneDigit hc up hsuf (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
  rw [h4,if_neg (by decide)] at vp
  rw [Nat.mul_succ]
  exact ⟨v,su.trans uv,vp,rv,v7,fun q => (mv q).trans (mu q)⟩

def WrittenRows (s : MachineState) (i : Nat) : Prop :=
  ∀ j < i, s.getMem (W (0xfffa70 + 8*j)) = row j

theorem dispatch (hc : CodeAt im 0x2950 vlateCode) (hb : CodeAt im 0x13d4 patchB)
    (hp : s.pc = 0x296c) (hi : i < 104) (r : Input s i (digits i+1))
    (h7 : s.getReg .x7 = lastDigit i) (w : WrittenRows s i) :
    ∃ t, Steps im s (dispatchCost i) (dispatchCost i) t ∧ t.pc = 0x1fe8 ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffe70 + start (i+1)) ∧ t.getReg .x28 = row i ∧
      ∀ q, t.getMem q = s.getMem q := by
  have h8 : s.getReg .x8 = W (0xfffe70 + start (i+1)) := by
    rw [r.src,← Nat.add_assoc (start i),(boundaries i hi).1]
  let u := dispatchV.res.toState s
  have su := symRun_sound dispatchV (CodeAt.sub hc 7 2 (by decide)) s hp trivial
  have up : u.pc = if plain i then 0x1fe8 else 0x2974 := by
    change (if BitVec.ult (s.getReg .x5 + 92#64) (s.getReg .x7) then 0x1fe8#64 else 0x2974#64) = _
    rw [r.val,h7]
    rfl
  have uv : u.getReg .x28 = encoded i := by
    change s.getReg .x5 + 92#64 = _
    rw [r.val]; rfl
  have ok := values i hi
  unfold dispatchCost
  split
  next h =>
    rw [if_pos h] at ok up
    exact ⟨u,su,up,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,uv.trans ok,fun _ => rfl⟩
  next h =>
    rw [if_neg h] at ok up
    obtain ⟨lt,addr,out⟩ := ok
    have a : (u.getReg .x28 <<< 3) + u.getReg .x9 = W (0xfffa70 + 8*refIndex i) := by
      rw [uv,show u.getReg .x9 = _ from r.dst,addr]
    let v := copyV.res.toState u
    have hvalid : accessValid ((u.getReg .x28 <<< 3) + u.getReg .x9 + 0#64) 8 = true := by
      rw [a]
      exact safeWord (off := 0) (by omega) (by decide) (by unfold MEMORY_BYTES; omega)
    have step := symRun_sound copyV (CodeAt.sub hc 9 4 (by decide)) u up (by exact hvalid)
    have vv : v.getReg .x28 = row (refIndex i) := by
      change u.getMem ((u.getReg .x28 <<< 3) + u.getReg .x9) = _
      rw [a]
      exact w _ lt
    have vp : v.pc = if bump i then 0x2984 else 0x1fe8 := by
      change (if (s.getReg .x7 != s.getReg .x30) then 0x1fe8#64 else 0x2984#64) = _
      rw [h7,r.tag]
      simp only [bne, bump, Bool.not_eq_true']
      by_cases b : (lastDigit i == 0xffffffffffffffa3#64) = true
      · simp only [b, Bool.true_eq_false, ↓reduceIte]; rfl
      · simp only [Bool.eq_false_iff.mpr b, Bool.false_eq_true, ↓reduceIte]; rfl
    split
    next b =>
      rw [if_pos b] at out vp
      let x := hopV.res.toState v
      have vx := symRun_sound hopV (CodeAt.sub hc 13 1 (by decide)) v vp trivial
      have xt := symRun_sound incV hb x rfl trivial
      refine ⟨_,((su.trans step).trans vx).trans xt,rfl,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,?_,fun _ => rfl⟩
      change v.getReg .x28 + s.getReg .x29 = _
      rw [vv,r.inc,out]
    next b =>
      rw [if_neg b] at out vp
      exact ⟨v,su.trans step,vp,⟨r.dst,r.inc,r.tag,r.stop⟩,h8,vv.trans out,fun _ => rfl⟩

theorem writeRow (hc : CodeAt im 0x1fe8 vendCode) (hp : s.pc = 0x1fe8)
    (hi : i < 104) (r : Fixed s i) (hv : s.getReg .x28 = row i)
    (w : WrittenRows s i) (h8 : s.getReg .x8 = W (0xfffe70 + start (i+1))) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if i+1 < 104 then 0x2954 else 0x1ff4) ∧
      Fixed t (i+1) ∧ t.getReg .x8 = W (0xfffe70 + start (i+1)) ∧ WrittenRows t (i+1) ∧
      MemEqOutside [(0xfffa70+8*i,0xfffa70+8*(i+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  let t := storeV.res.toState s
  have st := symRun_sound storeV (CodeAt.sub hc 0 3 (by decide)) s hp (by
    change accessValid (s.getReg .x9 + 0#64) 8 = true
    rw [r.dst]
    exact safeWord (off := 0) (by omega) (by decide) (by omega))
  have dn : s.getReg .x9 + 8#64 = W (0xfffa70 + 8*(i+1)) := by
    rw [r.dst, Nat.mul_succ,← Nat.add_assoc]
    exact bv_ofNat_add _ 8
  have f : MemEqOutside [(0xfffa70+8*i,0xfffa70+8*(i+1))] s t := by
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply region s _ .x9 r.dst (len:=8) (by omega)
    intro kv hk
    simp only [storeV.res,List.mem_singleton] at hk
    exact ⟨0,by decide,hk ▸ rfl⟩
  refine ⟨t,st,?_,⟨dn,r.inc,r.tag,r.stop⟩,h8,?_,f⟩
  · change (if BitVec.ult (s.getReg .x9 + 8#64) (s.getReg .x31) then 0x2954#64 else 0x1ff4#64) = _
    rw [dn,r.stop,BitVec.ult, bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  · intro j hj
    by_cases eq : j = i
    · subst j
      simp only [t,Result.toState_getMem,storeV.res,memEval,Addr.eval,E.eval,r.dst,hv,BitVec.add_zero,if_true]
    · exact (read_away f (by omega) (.inl (by omega))).trans (w j (by omega))

theorem runRows (hc : CodeAt im 0x2950 vlateCode) (hb : CodeAt im 0x13d4 patchB)
    (he : CodeAt im 0x1fe8 vendCode) (hp : s.pc = 0x2954) (r : Fixed s 0)
    (src : s.getReg .x8 = W 0xfffe70) {suf : List Byte} (hsuf : suf.length ≤ 88) (ld : DataAt (rodec ++ suf) 0xfffe78 s) :
    ∃ t, Steps im s 2258 2258 t ∧ t.pc = 0x1ff4 ∧ t.getReg .x9 = W 0xfffdb0 ∧
      DataAt rows 0xfffa70 t ∧ MemEqOutside [(0xfffa70,0xfffdb0)] s t := by
  have run : ∀ i ≤ 104, ∃ t, Steps im s (bill i) (bill i) t ∧
      t.pc = (if i < 104 then 0x2954 else 0x1ff4) ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffe70 + start i) ∧ WrittenRows t i ∧
      MemEqOutside [(0xfffa70,0xfffa70+8*i)] s t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,src,fun _ h => by omega,fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u,su,up,ru,u8,wu,fu⟩ := ih (by omega)
      rw [if_pos (show i < 104 from hi)] at up
      have lu := keep ld fu (by unfold MEMORY_BYTES; rw [List.length_append, hstream]; omega) (.inr (by omega))
      let v := resetV.res.toState u
      have uv := symRun_sound resetV (CodeAt.sub hc 1 1 (by decide)) u up trivial
      have rv : Input v i 0 := ⟨⟨ru.dst,ru.inc,ru.tag,ru.stop⟩,u8,rfl⟩
      obtain ⟨a,va,ap,ra,a7,ma⟩ := readRow hc (s:=v) rfl hsuf (fun j hj => lu j hj) hi rv
      obtain ⟨b,ab,bp,rb,b8,b28,mb⟩ := dispatch hc hb ap hi ra a7
        (fun j hj => (ma _).trans (wu j hj))
      obtain ⟨t,bt,tp,rt,t8,wt,ft⟩ := writeRow he bp hi rb b28
        (fun j hj => (mb _).trans ((ma _).trans (wu j hj))) b8
      have fb : MemEqOutside [(0xfffa70,0xfffa70+8*i)] s b :=
        fun q hq => (mb q).trans ((ma q).trans (fu q hq))
      exact ⟨t,su.trans (((uv.trans va).trans ab).trans bt),tp,rt,t8,wt,merge fb ft (by omega) (by omega)⟩
  obtain ⟨t,st,tp,rt,_,wt,ft⟩ := run 104 le_rfl
  rw [bill_eq] at st
  refine ⟨t,st,tp,rt.dst,?_,ft⟩
  intro j hj
  rw [rows_len] at hj
  exact wt j (by omega)

theorem clearEnd (hc : CodeAt im 0x1fe8 vendCode) (hp : s.pc = 0x1ff4)
    (h9 : s.getReg .x9 = W 0xfffdb0) :
    ∃ t, Steps im s 223 223 t ∧ t.pc = 0x2004 ∧ DataAt (List.replicate 592 0) 0xfffdb0 t ∧
      MemEqOutside [(0xfffdb0,0x1000000)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have run : ∀ i ≤ 74, ∃ t, Steps im s (1+3*i) (1+3*i) t ∧
      t.pc = (if i < 74 then 0x1ff8 else 0x2004) ∧
      t.getReg .x9 = W (0xfffdb0+8*i) ∧ t.getReg .x10 = W 0x1000000 ∧
      (∀ j < i, t.getMem (W (0xfffdb0+8*j)) = 0) ∧
      MemEqOutside [(0xfffdb0,0xfffdb0+8*i)] s t := by
    intro i
    induction i with
    | zero =>
      intro _
      have go := symRun_sound padV (CodeAt.sub hc 3 1 (by decide)) s hp trivial
      refine ⟨_,go,rfl,h9,?_,fun _ h => by omega,fun _ _ => rfl⟩
      change s.getReg .x9 + 592#64 = _
      rw [h9];rfl
    | succ i ih =>
      intro hi
      obtain ⟨u,su,up,u9,u10,wu,fu⟩ := ih (by omega)
      rw [if_pos (show i < 74 from hi)] at up
      let t := clearV.res.toState u
      have ut := symRun_sound clearV (CodeAt.sub hc 4 3 (by decide)) u up (by
        change accessValid (u.getReg .x9 + 0#64) 8 = true
        rw [u9]
        exact safeWord (off:=0) (by omega) (by decide) (by omega))
      have dn : u.getReg .x9 + 8#64 = W (0xfffdb0 + 8*(i+1)) := by
        rw [u9,Nat.mul_succ,← Nat.add_assoc]
        exact bv_ofNat_add _ 8
      have f : MemEqOutside [(0xfffdb0+8*i,0xfffdb0+8*(i+1))] u t := by
        rw [Nat.mul_succ,← Nat.add_assoc]
        apply region u _ .x9 u9 (len:=8) (by omega)
        intro kv hk
        simp only [clearV.res,List.mem_singleton] at hk
        exact ⟨0,by decide,hk ▸ rfl⟩
      have st : Steps im s (1+3*(i+1)) (1+3*(i+1)) t := by
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact su.trans ut
      refine ⟨t,st,?_,dn,u10,?_,merge fu f (by omega) (by omega)⟩
      · change (if (u.getReg .x9 + 8#64 != u.getReg .x10) then 0x1ff8#64 else 0x2004#64) = _
        simp only [dn,u10,bne_iff_ne,ne_eq,← BitVec.toNat_inj]
        rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
        split_ifs <;> first | rfl | omega
      · intro j hj
        by_cases eq : j = i
        · subst j
          simp only [t,Result.toState_getMem,clearV.res,memEval,Addr.eval,E.eval,u9,BitVec.add_zero,if_true]
          rfl
        · exact (read_away f (by omega) (.inl (by omega))).trans (wu j (by omega))
  obtain ⟨t,st,tp,_,_,wt,ft⟩ := run 74 le_rfl
  refine ⟨t,st,tp,?_,ft⟩
  intro j hj
  rw [List.length_replicate] at hj
  rw [List.drop_replicate,List.take_replicate,min_eq_left (by omega)]
  exact wt j (by omega)

def vix (i : Nat) : Nat := if i < 10 then i else if i < 41 then 9 else i-31
def divCost (i : Nat) := if i+1 < 10 then 7 else if i+1 < 41 then 6 else 8
def divBill : Nat → Nat
  | 0 => 0
  | i+1 => divBill i + divCost i

theorem vcell : ∀ i < 43, divCells.getD i 0 = vdivCells.getD (vix i) 0 := by decide +kernel
theorem divBill_eq : divBill 43 = 273 := by decide +kernel

structure Dregs (s : MachineState) (i : Nat) : Prop where
  src : s.getReg .x8 = W (0xfffe40 + 4*vix i)
  dst : s.getReg .x9 = W (0xfff7c0 + 16*i)
  stop : s.getReg .x10 = W 0xfffa70
  lo : s.getReg .x11 = W 0xfff860
  hi : s.getReg .x12 = W 0xfffa50

theorem divNext (hc : CodeAt im 0x1ddc vmidCode) (hi : i < 43)
    (hp : s.pc = if i+1 < 10 then 0x1df4 else 0x1df0)
    (hx : s.getReg .x8 = W (0xfffe40 + 4*vix i))
    (hd : s.getReg .x9 = W (0xfff7c0 + 16*(i+1)))
    (he : s.getReg .x10 = W 0xfffa70) (hl : s.getReg .x11 = W 0xfff860)
    (hh : s.getReg .x12 = W 0xfffa50) :
    ∃ t, Steps im s (divCost i - 5) (divCost i - 5) t ∧
      t.pc = (if i+1 < 43 then 0x1ddc else 0x1dfc) ∧ Dregs t (i+1) ∧
      ∀ q, t.getMem q = s.getMem q := by
  have adv : ∀ u : MachineState, u.pc = 0x1df4 →
      u.getReg .x8 = W (0xfffe40 + 4*vix i) →
      u.getReg .x9 = W (0xfff7c0+16*(i+1)) → u.getReg .x10 = W 0xfffa70 →
      u.getReg .x11 = W 0xfff860 → u.getReg .x12 = W 0xfffa50 →
      vix (i+1) = vix i + 1 →
      ∃ t, Steps im u 2 2 t ∧ t.pc = (if i+1 < 43 then 0x1ddc else 0x1dfc) ∧
        Dregs t (i+1) ∧ ∀ q, t.getMem q = u.getMem q := by
    intro u up u8 u9 u10 u11 u12 shift
    have go := symRun_sound advV (CodeAt.sub hc 6 2 (by decide)) u up trivial
    refine ⟨_,go,?_,⟨?_,u9,u10,u11,u12⟩,fun _ => rfl⟩
    · change (if u.getReg .x9 != u.getReg .x10 then 0x1ddc#64 else 0x1dfc#64) = _
      simp only [u9,u10,bne_iff_ne,ne_eq,← BitVec.toNat_inj]
      rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
      split_ifs <;> first | rfl | omega
    · change u.getReg .x8 + 4#64 = _
      rw [u8,shift,Nat.mul_succ,← Nat.add_assoc]
      exact bv_ofNat_add _ 4
  unfold divCost
  split
  next h =>
    rw [if_pos h] at hp
    exact adv s hp hx hd he hl hh (by unfold vix;split_ifs <;> omega)
  next h =>
    rw [if_neg h] at hp
    let u := testV.res.toState s
    have su := symRun_sound testV (CodeAt.sub hc 5 1 (by decide)) s hp trivial
    have up : u.pc = if i+1 < 41 then 0x1ddc else 0x1df4 := by
      change (if BitVec.ult (s.getReg .x9) (s.getReg .x12) then 0x1ddc#64 else 0x1df4#64) = _
      rw [hd,hh,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
      simp only [decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
    split
    next h' =>
      rw [if_pos h'] at up
      rw [if_pos (by omega : i+1 < 43)]
      refine ⟨u,su,up,⟨?_,hd,he,hl,hh⟩,fun _ => rfl⟩
      rw [show vix (i+1) = vix i by unfold vix;split_ifs <;> omega]
      exact hx
    next h' =>
      rw [if_neg h'] at up
      obtain ⟨t,ut,tp,rt,mt⟩ := adv u up hx hd he hl hh (by unfold vix;split_ifs <;> omega)
      exact ⟨t,su.trans ut,tp,rt,fun q => mt q⟩

def DivRows (s : MachineState) (i : Nat) : Prop :=
  ∀ j < i, s.getMem (W (0xfff7c0+16*j)) = (divCells.getD j 0).zeroExtend 64 ∧
    s.getMem (W (0xfff7c0+16*j+8)) = 0

theorem divBody (hc : CodeAt im 0x1ddc vmidCode) (hi : i < 43)
    (hp : s.pc = 0x1ddc) (r : Dregs s i) (w : DivRows s i)
    (ld : DataAt (serial vdivCells) 0xfffe48 s) :
    ∃ t, Steps im s (divCost i) (divCost i) t ∧
      t.pc = (if i+1 < 43 then 0x1ddc else 0x1dfc) ∧ Dregs t (i+1) ∧ DivRows t (i+1) ∧
      MemEqOutside [(0xfff7c0+16*i,0xfff7c0+16*(i+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hk : vix i < 12 := by unfold vix; split_ifs <;> omega
  have c := (serial_iff vdivCells (a:=0xfffe48) (by decide)
    (by rw [hvdiv];decide) (by rw [hvdiv])).mp ld
  have val : read s (0xfffe48 + 4*vix i) = divCells.getD i 0 := by
    have idx : vix i < vdivCells.length := by rw [hvdiv]; exact hk
    rw [vcell i hi,c _ idx,List.getD_eq_getElem _ _ idx]
  have hf : fetch im s = some (.base (.LWU .x5 .x8 8#12)) :=
    (CodeAt.fetch_at hc 0 0x00846283#32 rfl s hp).trans rfl
  have a : s.getReg .x8 + 8#64 = W (0xfffe48+4*vix i) := by
    rw [r.src,show (8#64 : Word) = W 8 from rfl,W,W,W,bv_ofNat_add];congr 1;omega
  have hv : accessValid (W (0xfffe48+4*vix i)) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let u := (s.setReg .x5 ((divCells.getD i 0).zeroExtend 64)).setPC 0x1de0
  have su : Steps im s 1 1 u := by
    refine Steps.step hf ?_ (Steps.refl _)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 8#12 = 8#64 from rfl,a,hv,if_true,hp,u,← val,RankBoot.read]
    rfl
  have u9 : u.getReg .x9 = W (0xfff7c0+16*i) := r.dst
  let v := divV.res.toState u
  have uv := symRun_sound divV (CodeAt.sub hc 1 4 (by decide)) u rfl (by
    simp only [Result.obligs,divV.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u9,W]
    repeat' first | apply And.intro | apply safeWord <;> first | decide | omega)
  have dn : u.getReg .x9 + 16#64 = W (0xfff7c0+16*(i+1)) := by
    rw [u9,Nat.mul_succ,← Nat.add_assoc]
    exact bv_ofNat_add _ 16
  have vp : v.pc = if i+1 < 10 then 0x1df4 else 0x1df0 := by
    change (if BitVec.ult (u.getReg .x9 + 16#64) (s.getReg .x11) then 0x1df4#64 else 0x1df0#64) = _
    rw [dn,r.lo,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  have f : MemEqOutside [(0xfff7c0+16*i,0xfff7c0+16*(i+1))] s v := by
    rw [Nat.mul_succ,← Nat.add_assoc]
    change MemEqOutside _ u v
    apply region u _ .x9 u9 (len:=16) (by omega)
    intro kv hk'
    simp only [divV.res,List.mem_cons,List.not_mem_nil,or_false] at hk'
    rcases hk' with rfl | rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
  obtain ⟨t,vt,tp,rt,mt⟩ := divNext hc hi vp r.src dn r.stop r.lo r.hi
  have st : Steps im s (divCost i) (divCost i) t := by
    have total := (su.trans uv).trans vt
    have n : 1+divV.res.steps+(divCost i - 5) = divCost i := by
      change 1+4+(divCost i-5) = _
      unfold divCost
      split_ifs <;> decide
    change Steps im s (1+divV.res.steps+(divCost i-5)) (1+divV.res.steps+(divCost i-5)) t at total
    rwa [n] at total
  refine ⟨t,st,tp,rt,?_,fun q hq => (mt q).trans (f q hq)⟩
  intro j hj
  rw [mt,mt]
  by_cases eq : j = i
  · subst j
    have ne : W (0xfff7c0+16*i) ≠ W (0xfff7c0+16*i+8) := by
      rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    have add : W (0xfff7c0+16*i) + 8#64 = W (0xfff7c0+16*i+8) := bv_ofNat_add _ 8
    simp only [v,Result.toState_getMem,divV.res,memEval,Addr.eval,E.eval,u9,BitVec.add_zero,
      add,ne,Ne.symm ne,if_true,if_false]
    exact ⟨rfl,rfl⟩
  · rw [read_away f (by omega) (.inl (by omega)),read_away f (by omega) (.inl (by omega))]
    exact w j (by omega)

theorem divRun (hc : CodeAt im 0x1ddc vmidCode) (hp : s.pc = 0x1ddc) (r : Dregs s 0)
    (ld : DataAt (serial vdivCells) 0xfffe48 s) :
    ∃ t, Steps im s 273 273 t ∧ t.pc = 0x1dfc ∧ Dregs t 43 ∧ DataAt (part 17) 0xfff7c0 t ∧
      MemEqOutside [(0xfff7c0,0xfffa70)] s t := by
  have run : ∀ i ≤ 43, ∃ t, Steps im s (divBill i) (divBill i) t ∧
      t.pc = (if i < 43 then 0x1ddc else 0x1dfc) ∧ Dregs t i ∧ DivRows t i ∧
      MemEqOutside [(0xfff7c0,0xfff7c0+16*i)] s t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨s,Steps.refl _,hp,r,fun _ h => by omega,fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u,su,up,ru,wu,fu⟩ := ih (by omega)
      rw [if_pos (show i < 43 from hi)] at up
      have lu := keep ld fu (by rw [hvdivs];decide) (.inr (by omega))
      obtain ⟨v,uv,vp,rv,wv,fv⟩ := divBody hc hi up ru wu lu
      exact ⟨v,su.trans uv,vp,rv,wv,merge fu fv (by omega) (by omega)⟩
  obtain ⟨t,st,tp,rt,wt,ft⟩ := run 43 le_rfl
  rw [divBill_eq] at st
  refine ⟨t,st,tp,rt,?_,ft⟩
  intro j hj
  rw [hwide] at hj
  rw [div_value j (by omega)]
  obtain ⟨lo,high⟩ := wt (j/2) (by omega)
  split
  · rw [show 0xfff7c0+8*j = 0xfff7c0+16*(j/2) by omega]; exact lo
  · rw [show 0xfff7c0+8*j = 0xfff7c0+16*(j/2)+8 by omega]; exact high

theorem vinstall (hM : CodeAt im 0x1ddc vmidCode) (hE : CodeAt im 0x1fe8 vendCode)
    (hLa : CodeAt im 0x2950 vlateCode) (hH : CodeAt im 0x1094 headH)
    (hA : CodeAt im 0x1af4 patchA) (hB : CodeAt im 0x13d4 patchB)
    (hp : s.pc = 0x1094) (hx11 : s.getReg .x11 = W 0xfffe40) (hx9 : s.getReg .x9 = W 0xfff7b0)
    {suf : List Byte} (hsuf : suf.length ≤ 88) (ld : DataAt (vpacked ++ suf) 0xfffe40 s) :
    ∃ t, Steps im s 2769 2769 t ∧ t.pc = 0x2004 ∧ DataAt layout 0xfff7b0 t ∧
      MemEqOutside [(0xfff7b0,0x1000000)] s t := by
  unfold vpacked at ld; simp only [List.append_assoc] at ld
  obtain ⟨l,x⟩ := DpBoot.split_data (b:=0xfffe48) ld (by rw [hlimit]) (by rw [hlimit])
  obtain ⟨d,m⟩ := DpBoot.split_data (b:=0xfffe78) x (by rw [hvdivs]) (by rw [hvdivs])
  let u := limitV.res.toState s
  have su := symRun_sound limitV hH s hp (by
    simp only [Result.obligs,limitV.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hx11,hx9]
    decide)
  let v := argsV.res.toState u
  have uv := symRun_sound argsV hA u rfl trivial
  have fv : MemEqOutside [(0xfff7b0,0xfff7c0)] s v := by
    change MemEqOutside _ s u
    apply region s _ .x9 hx9 (len:=16) (by decide)
    intro kv hk
    simp only [limitV.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
  have top : DataAt (part 16) 0xfff7b0 v := by
    intro i hi
    rw [htop] at hi
    have h0 := l 0 (by rw [hlimit];decide)
    change u.getMem _ = _
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;>
      simp only [u,Result.toState_getMem,limitV.res,memEval,Addr.eval,E.eval,BinOp.eval,hx9,hx11,BitVec.add_zero]
    · exact h0
    · rfl
  have rv : Dregs v 0 := by
    constructor <;> simp only [v,u,Result.toState_getReg,argsV.res,limitV.res,RegFile.get,
      E.eval,BinOp.eval,hx9,hx11] <;> rfl
  obtain ⟨a,va,ap,ra,divs,fa⟩ := divRun hM (s:=v) rfl rv
    (keep d fv (by rw [hvdivs];decide) (.inr (by decide)))
  let b := setupV.res.toState a
  have ab := symRun_sound setupV (CodeAt.sub hM 8 4 (by decide)) a ap trivial
  let c := endV.res.toState b
  have bc := symRun_sound endV (CodeAt.sub hLa 0 1 (by decide)) b rfl trivial
  have rc : Fixed c 0 := by
    refine ⟨ra.dst,rfl,rfl,?_⟩
    change a.getReg .x9 + 832#64 = _
    rw [ra.dst]
    rfl
  have fc : MemEqOutside [(0xfff7c0,0xfffa70)] v c := fun q hq => fa q hq
  have mc := keep m (merge fv fc (by decide) (by decide)) (by unfold MEMORY_BYTES; rw [List.length_append, hstream]; omega) (.inr (by decide))
  obtain ⟨e,ce,ep,e9,rowsE,fe⟩ := runRows hLa hB hE (s:=c) rfl rc ra.src hsuf mc
  obtain ⟨t,et,tp,zeros,ft⟩ := clearEnd hE ep e9
  have fct := merge fe ft (by decide) (by decide)
  have fvt := merge fc fct (by decide) (by decide)
  have zrows := keep rowsE ft (by rw [rows_len];decide) (.inl (by rw [rows_len]))
  have zdivs := keep divs fct (by rw [hwide];decide) (.inl (by rw [hwide]))
  have ztop := keep top fvt (by rw [htop];decide) (.inl (by rw [htop]))
  have j := joinData zrows zeros (by rw [rows_len]) (by rw [rows_len])
  have k := joinData zdivs j (by rw [hwide]) (by rw [hwide])
  refine ⟨t,((((((su.trans uv).trans va).trans ab).trans bc).trans ce).trans et),tp,?_,
    merge fv fvt (by decide) (by decide)⟩
  have out := joinData ztop k (by rw [htop]) (by rw [htop])
  simpa only [rows,layout,List.append_assoc] using out

end ShrincsGolfCandidate.S2769.Machine.RankVf.Tail

namespace ShrincsGolfCandidate.S2769.Machine.RankVf
open RankBoot (masks masks_len ranks ranks_len orig rest)

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

/-- Yukon Y1: the verifier's stored rank part (at 0xfffcd0): masks, generator packet and its own
packed tail (twelve divisor cells). -/
def vsgCompact := masks ++ (RankBoot.CwGen.packet ++ Tail.vpacked)

abbrev Tail.vearlyCode := CwGen.vend

def vsgCode := CwGen.coreCode

theorem vsgCompact_len : vsgCompact.length = 725 := by
  rw [vsgCompact,List.length_append,List.length_append,masks_len,RankBoot.CwGen.packet_len,Tail.vlen]

theorem vsgCode_len : vsgCode.length = 73 := CwGen.coreCode_len

theorem vsg_install (hc : CodeAt im pc vsgCode) (hM : CodeAt im 0x1ddc Tail.vmidCode) (hE : CodeAt im 0x1fe8 Tail.vendCode)
    (hEa : CodeAt im 0x26dc Tail.vearlyCode) (hLa : CodeAt im 0x2950 Tail.vlateCode) (hH : CodeAt im 0x1094 Tail.headH) (hA : CodeAt im 0x1af4 Tail.patchA)
    (hB : CodeAt im 0x13d4 Tail.patchB) (hpc : pc = 0x2a3c) (hp : s.pc = pc)
    (hx2 : s.getReg .x2 = 0xffffc6#64)
    (blank : RankBoot.CwGen.Clean s 0xffcf80)
    {suf : List Byte} (hsuf : suf.length ≤ 88) (d : DataAt (vsgCompact ++ suf) 0xfffcd0 s) :
    ∃ t, Steps im s 26148 26148 t ∧ t.pc = 0x2004 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  subst pc
  rw [vsgCompact, List.append_assoc, List.append_assoc] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffce0) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffe40) z (by rw [RankBoot.CwGen.packet_len])
    (by rw [RankBoot.CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx11,tx9⟩ :=
    CwGen.cw_install_core hc hEa hp hx2 blank m x
  change DataAt masks 0xffcf70 t at tm
  rw [RankBoot.cw_ranks] at td
  have ty := RankBoot.Tail.keep y ft (by unfold MEMORY_BYTES; rw [List.length_append, Tail.vlen]; omega) (by right; decide)
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.vinstall hM hE hLa hH hA hB tp tx11 tx9 hsuf ty
  have vm := RankBoot.Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := RankBoot.Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=RankBoot.Tail.layout from RankBoot.Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  refine ⟨v,st.trans tv,?_,joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),?_⟩
  · exact vp
  · exact fun q hq => (RankBoot.Tail.merge ft vf (by decide) (by decide) q hq)

end ShrincsGolfCandidate.S2769.Machine.RankVf
