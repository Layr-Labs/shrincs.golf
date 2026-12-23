-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.DigCwModel
import ShrincsGolfCandidate.S2795.Machine.FieldRunCoef

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun

set_option maxRecDepth 8000

theorem plain_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat} (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc (by rw [Result.obligs, hobl]; trivial), fun r => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _,    SymState.memEq_of_nil hmem s _⟩

theorem bv_ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

end ShrincsGolfCandidate.S2769.Machine.Dig

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8192

def rankCode : List (BitVec 32) := [
  0x00ffd337#32, 0x00100293#32, 0x02548663#32, 0x00048e63#32, 0x00e00293#32, 0x00548663#32, 0xf8030313#32, 0x0500006f#32, 0x38030313#32, 0x0480006f#32,
  0x00fff337#32, 0xfb030313#32, 0x03c0006f#32, 0x000012b7#32, 0x1182b283#32, 0xffc28293#32, 0x00028663#32, 0x79030313#32, 0x01c0006f#32, 0x060b3293#32,
  0x00ffe337#32, 0x00029663#32, 0x7b030313#32, 0x0080006f#32, 0xfa030313#32, 0xff030293#32, 0x06513423#32, 0x00259593#32, 0x00b30333#32, 0x00430393#32,
  0x00034283#32, 0x00563023#32, 0x00130313#32, 0x00860613#32, 0xfe7318e3#32, 0x00008067#32]

theorem codeAt_rank : CodeAt verifyImage VF_PC_rank_lookup rankCode := by
  have eq : (helperWords.drop 69).take 36 = rankCode := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_helpers 69 36 (by rw [helperWords_length]; decide)

private def rankPC (i : Nat) := VF_PC_rank_lookup + BitVec.ofNat 64 (4*i)
private def rankCut (i n : Nat) := (rankCode.drop i).take n

private theorem rank_code (i n : Nat) (h : i+n ≤ 36) :
    CodeAt verifyImage (rankPC i) (rankCut i n) := CodeAt.sub codeAt_rank i n h

shrincs_block rankB0 := symRun {} (rankCut 0 3) (rankPC 0) 3
shrincs_block rankB3 := symRun {} (rankCut 3 1) (rankPC 3) 1
shrincs_block rankB4 := symRun {} (rankCut 4 2) (rankPC 4) 2
shrincs_block rankB6 := symRun {} (rankCut 6 2) (rankPC 6) 2
shrincs_block rankB8 := symRun {} (rankCut 8 2) (rankPC 8) 2
shrincs_block rankB10 := symRun {} (rankCut 10 3) (rankPC 10) 3
shrincs_block rankB13 := symRun {} (rankCut 13 4) (rankPC 13) 4
shrincs_block rankB17 := symRun {} (rankCut 17 2) (rankPC 17) 2
shrincs_block rankB19 := symRun {} (rankCut 19 3) (rankPC 19) 3
shrincs_block rankB22 := symRun {} (rankCut 22 2) (rankPC 22) 2
shrincs_block rankB24 := symRun {} (rankCut 24 1) (rankPC 24) 1
shrincs_block rankBCap := symRun {} (rankCut 25 2) (rankPC 25) 2
shrincs_block rankB41 := symRun {} (rankCut 27 2) (rankPC 27) 2

def rankClob : List Reg := [.x5,.x6,.x7,.x11,.x12]

private theorem rankPC_next (i : Nat) : rankPC (i+1) = rankPC i + 4#64 := by
  rw [rankPC, rankPC, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

shrincs_block rankB4End := symRun {} (rankCut 29 1) (rankPC 29) 1
shrincs_block rankB4Tail := symRun {} (rankCut 31 4) (rankPC 31) 4

private theorem emit_loop (U ow r k : Nat) (hr : r < 15) (hk : k < CodeW.roundN r) :
    ∀ (rem j : Nat) (s : MachineState), rem + j = 4 → 0 < rem →
      s.pc = rankPC 30 → RodataAt s →
      s.getReg .x6 = BitVec.ofNat 64 (rankBase U ow r + 4*k + j) →
      s.getReg .x7 = BitVec.ofNat 64 (rankBase U ow r + 4*k + 4) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1240 + 8*j) →
      ∃ t, Steps verifyImage s (5*rem) (5*rem) t ∧ t.pc = rankPC 35 ∧
        RegsPreserved rankClob s t ∧ MemEqOutside [(0x1240 + 8*j, 0x1260)] s t ∧
        ∀ d < rem, t.getMem (BitVec.ofNat 64 (0x1240 + 8*(j+d))) =
          BitVec.ofNat 64 ((CodeW.digitsAt U ow r k).getD (j+d) 0) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ m ih =>
    intro j s hj _ hp hro u6 u7 u12
    have rb := rankBase_bounds U ow r
    have bk : k < 512 := by unfold CodeW.roundN at hk; split at hk <;> omega
    have bl : 0x1260 ≤ rankBase U ow r ∧ rankBase U ow r + 2048 ≤ MEMORY_BYTES :=
      ⟨le_trans (by decide) rb.2.1, le_trans rb.2.2 (by decide)⟩
    have hf : fetch verifyImage s = some (.base (.LBU .x5 .x6 0#12)) :=
      (CodeAt.fetch_at codeAt_rank 30 0x00034283#32 rfl s hp).trans rfl
    have ha_ok : accessValid (s.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, u6]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bl; omega)]; omega
      · exact Nat.mod_one _
    have ld := Steps.of_lbu hf ha_ok
    have val : (s.getByte (s.getReg .x6 + signExtend12 0#12)).zeroExtend 64 =
        BitVec.ofNat 64 ((CodeW.digitsAt U ow r k).getD j 0) := by
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, u6, Nat.add_assoc]
      exact hro.rankDigit U ow r k j hr hk (by omega)
    rw [val, hp, ← rankPC_next] at ld
    let v := (s.setReg .x5 (BitVec.ofNat 64 ((CodeW.digitsAt U ow r k).getD j 0))).setPC (rankPC 31)
    have hd_ok : accessValid (v.getReg .x12 + 0#64) 8 = true := by
      change accessValid (s.getReg .x12 + 0#64) 8 = true
      rw [BitVec.add_zero, u12]
      exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
    have st := symRun_sound rankB4Tail (rank_code 31 4 (by decide)) v rfl (by
      simp only [Result.obligs, rankB4Tail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact hd_ok)
    let u := rankB4Tail.res.toState v
    have ru : RegsPreserved rankClob s u :=
      (setReg_regsPreserved (rd := .x5) (by decide) s _).trans (SymState.regsPreserved rfl v _)
        (fun _ h => h) (fun _ h => h)
    have mu_eq : u.getMem (BitVec.ofNat 64 (0x1240 + 8*j)) =
        BitVec.ofNat 64 ((CodeW.digitsAt U ow r k).getD j 0) := by
      simp only [u, Result.toState_getMem, rankB4Tail.res, memEval, Addr.eval, E.eval, BitVec.add_zero]
      rw [show v.getReg .x12 = BitVec.ofNat 64 (0x1240 + 8*j) from u12, if_pos rfl]; rfl
    have mu_out : MemEqOutside [(0x1240 + 8*j, 0x1240 + 8*j + 8)] s u := by
      intro x hx
      rw [show u = rankB4Tail.res.toState v from rfl, Result.toState_getMem]
      refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
      simp only [rankB4Tail.res, List.mem_singleton] at hkv; subst hkv
      simp only [Addr.eval, E.eval, BitVec.add_zero]
      rw [show v.getReg .x12 = BitVec.ofNat 64 (0x1240 + 8*j) from u12]
      intro eq
      have hb := hx _ (List.mem_singleton_self _)
      rw [eq, bv_ofNat_toNat_of_lt (by omega)] at hb
      omega
    have u6' : u.getReg .x6 = BitVec.ofNat 64 (rankBase U ow r + 4*k + (j+1)) := by
      change s.getReg .x6 + 1#64 = _; rw [u6, bv_ofNat_add]; congr 1
    have u7' : u.getReg .x7 = BitVec.ofNat 64 (rankBase U ow r + 4*k + 4) := u7
    have u12' : u.getReg .x12 = BitVec.ofNat 64 (0x1240 + 8*(j+1)) := by
      change s.getReg .x12 + 8#64 = _; rw [u12, bv_ofNat_add]; congr 1
    have hne : (BitVec.ofNat 64 (rankBase U ow r + 4*k + (j+1)) != BitVec.ofNat 64 (rankBase U ow r + 4*k + 4)) = decide (m ≠ 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bl; omega),
        bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bl; omega)]
      omega
    have upc : u.pc = if m = 0 then rankPC 35 else rankPC 30 := by
      simp only [u, Result.toState_pc, rankB4Tail.res, E.eval, BinOp.eval, CmpOp.eval]
      have hcmp : (v.getReg .x6 + 1#64 != v.getReg .x7) = decide (m ≠ 0) := by
        rw [show v.getReg .x6 + 1#64 = BitVec.ofNat 64 (rankBase U ow r + 4*k + (j+1)) by change s.getReg .x6 + 1#64 = _; rw [u6, bv_ofNat_add]; congr 1,
          show v.getReg .x7 = _ from u7, hne]
      simp only [hcmp]
      by_cases hm : m = 0
      · subst hm; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true]; rfl
      · simp only [ne_eq, hm, not_false_eq_true, decide_true, if_true, if_false]; rfl
    have hst5 : Steps verifyImage s 5 5 u := Steps.of_eq (ld.trans st) (by decide) (by decide)
    by_cases hm : m = 0
    · subst hm; rw [if_pos rfl] at upc
      refine ⟨u, hst5, upc, ru, ?_, ?_⟩
      · intro x hx; exact mu_out x (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; have := hx _ (List.mem_singleton_self _); omega)
      · intro d hd; obtain rfl : d = 0 := by omega
        simpa only [Nat.add_zero] using mu_eq
    · rw [if_neg hm] at upc
      have hro_u : RodataAt u := by
        intro q hq
        refine (mu_out (BitVec.ofNat 64 (RO_FOLD_ODD + 8 * q)) ?_).trans (hro q hq)
        intro rng hr; simp only [List.mem_singleton] at hr; subst hr
        right
        have hlen := verifyData_length
        rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
        unfold RO_FOLD_ODD; omega
      obtain ⟨t, htu, tpc, tr, tm, td⟩ := ih (j+1) u (by omega) (by omega) upc hro_u u6' u7' u12'
      refine ⟨t, Steps.of_eq (hst5.trans htu) (by omega) (by omega), tpc,
        ru.trans tr (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro x hx
        exact (tm x (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; have := hx _ (List.mem_singleton_self _); omega)).trans
          (mu_out x (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; have := hx _ (List.mem_singleton_self _); omega))
      · intro d hd
        cases d with
        | zero =>
          simp only [Nat.add_zero]
          refine (tm _ ?_).trans mu_eq
          intro rng hr; simp only [List.mem_singleton] at hr; subst hr
          left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        | succ d' =>
          have hstep := td d' (by omega)
          rwa [show j + 1 + d' = j + (d' + 1) by omega] at hstep

private theorem emit_word {s : MachineState} (U ow r k : Nat) (hr : r < 15) (hk : k < CodeW.roundN r)
    (hp : s.pc = rankPC 27) (h6 : s.getReg .x6 = BitVec.ofNat 64 (rankBase U ow r))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 k) (h12 : s.getReg .x12 = ADDR_BGS_DIGS)
    (hro : RodataAt s) :
    ∃ t, Steps verifyImage s 24 24 t ∧ Ret s t rankClob [(0x1240,0x1260)] ∧
      FDigs t r (CodeW.digitsAt U ow r k) := by
  let u := rankB41.res.toState s
  have st := symRun_sound rankB41 (rank_code 27 2 (by decide)) s hp (by
    simp [Result.obligs, rankB41.res, Oblig.all])
  have ru : RegsPreserved rankClob s u := SymState.regsPreserved rfl s _
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (rankBase U ow r + 4*k) := by
    have bk : k < 512 := by unfold CodeW.roundN at hk; split at hk <;> omega
    change s.getReg .x6 + (s.getReg .x11 <<< 2) = _
    rw [h6, h11, bv_shl_ofNat_eq _ 2 (by decide) (by omega), bv_ofNat_add, Nat.mul_comm k, show (2:Nat)^2 = 4 from rfl]
  let u1 := rankB4End.res.toState u
  have st1 := symRun_sound rankB4End (rank_code 29 1 (by decide)) u rfl trivial
  have ru1 : RegsPreserved rankClob u u1 := SymState.regsPreserved rfl u _
  have u1_6 : u1.getReg .x6 = BitVec.ofNat 64 (rankBase U ow r + 4*k + 0) := by
    change u.getReg .x6 = _; simpa only [Nat.add_zero] using u6
  have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 (rankBase U ow r + 4*k + 4) := by
    change u.getReg .x6 + 4#64 = _; rw [u6, bv_ofNat_add]
  have u1_12 : u1.getReg .x12 = BitVec.ofNat 64 (0x1240 + 8*0) := by
    change s.getReg .x12 = _; simpa only [Nat.mul_zero, Nat.add_zero] using h12
  obtain ⟨v, stv, pv, rv, mv, digits⟩ := emit_loop U ow r k hr hk 4 0 u1 rfl (by decide) rfl hro u1_6 u1_7 u1_12
  have ret := Steps.of_ret codeAt_rank 35 rfl v pv
  refine ⟨_, Steps.of_eq (((st.trans st1).trans stv).trans ret) (by decide) (by decide), ⟨?_, ?_, ?_⟩, ?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [rv _ (by decide), ru1 _ (by decide), ru _ (by decide)]
  · exact (ru.trans ru1 (fun _ h => h) (fun _ h => h)).trans rv (fun _ h => h) (by decide)
  · intro x hx
    exact mv x (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; have := hx _ (List.mem_singleton_self _); omega)
  · intro j hj
    have hj4 : j < 4 := by unfold ShrincsGolfCandidate.S2795.caps at hj; split_ifs at hj <;> simp at hj <;> omega
    have hdj := digits j hj4
    change v.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * j)) = _
    have haddr : ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1240 + 8 * j) := by
      change BitVec.ofNat 64 0x1240 + _ = _; exact bv_ofNat_add 0x1240 _
    rw [haddr]; exact (by simpa only [Nat.zero_add] using hdj)

private def rankChoice (U ow r : Nat) :=
  if r = 0 then 10 else if r = 1 then
    if U = 16 then (if CodeW.lane1 ow < 3 then 24 else 22) else 17
  else if r = 14 then 8 else 6

private def selectClob : List Reg := [.x5,.x6]

private theorem rank_eq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy]

private theorem rank_select (s : MachineState) (u ow r : Nat) (hr : r < 15) (hu : 4 ≤ u ∧ u ≤ 6)
    (ho : ow < CodeW.nOwners (2^u) r) (hp : s.pc = VF_PC_rank_lookup)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h22 : s.getReg .x22 = BitVec.ofNat 64 ow)
    (huLog : s.getMem 0x1118#64 = BitVec.ofNat 64 u) :
    ∃ t n, n ≤ 10 ∧ Steps verifyImage s n n t ∧ t.pc = rankPC (rankChoice (2^u) ow r) ∧
      t.getReg .x6 = (if r = 1 ∧ 2^u = 16 then 0xffe000#64 else 0xffd000#64) ∧
      RegsPreserved selectClob s t ∧ t.mem = s.mem := by
  let a := rankB0.res.toState s
  have ha := symRun_sound rankB0 (rank_code 0 3 (by decide)) s hp (by
    simp [Result.obligs, rankB0.res, Oblig.all])
  have ra : RegsPreserved selectClob s a := SymState.regsPreserved rfl s _
  have pa : a.pc = if r = 1 then rankPC 13 else rankPC 3 := by
    change (if (s.getReg .x9 == 1#64) = true then rankPC 13 else rankPC 3) = _
    simp only [h9, beq_iff_eq, rank_eq (by omega : r < 2^64) (by decide : 1 < 2^64)]
  have a6 : a.getReg .x6 = 0xffd000#64 := rfl
  by_cases h1 : r = 1
  · rw [if_pos h1] at pa
    let b := rankB13.res.toState a
    have hb := symRun_sound rankB13 (rank_code 13 4 (by decide)) a pa (by
      simp [Result.obligs, rankB13.res, Oblig.all])
    have rb : RegsPreserved selectClob s b :=
      ra.trans (SymState.regsPreserved (clob := selectClob) rfl a _) (fun _ h => h) (fun _ h => h)
    have b6 : b.getReg .x6 = 0xffd000#64 := (SymState.regsPreserved (clob := [.x5]) rfl a _ .x6 (by decide)).trans a6
    have pb : b.pc = if 2^u = 16 then rankPC 19 else rankPC 17 := by
      have haM : a.getMem 0x1118#64 = s.getMem 0x1118#64 := SymState.memEq_of_nil rfl s _ _
      simp only [b, Result.toState, SymState.toState_pc, rankB13.res, E.eval, BinOp.eval, CmpOp.eval,
        haM, huLog]
      obtain ⟨hu₁, hu₂⟩ := hu
      interval_cases u <;> rfl
    rw [rankChoice, if_neg (by omega), if_pos h1]
    by_cases hn : 2^u = 16
    · rw [if_pos hn] at pb ⊢
      let c := rankB19.res.toState b
      have hc := symRun_sound rankB19 (rank_code 19 3 (by decide)) b pb (by
        simp [Result.obligs, rankB19.res, Oblig.all])
      have rc : RegsPreserved selectClob s c :=
        rb.trans (SymState.regsPreserved (clob := selectClob) rfl b _) (fun _ h => h) (fun _ h => h)
      have bound : ow < 256 := by rw [hn, h1] at ho; exact ho
      have pc : c.pc = if CodeW.lane1 ow < 3 then rankPC 24 else rankPC 22 := by
        change (if ((if (b.getReg .x22).ult 96#64 then 1#64 else 0#64) != 0#64) = true
          then rankPC 24 else rankPC 22) = _
        rw [rb .x22 (by decide), h22, Dig.bv_ult_nat (by omega) (by decide)]
        unfold CodeW.lane1
        rw [Nat.mod_eq_of_lt (by omega : ow/32 < 8)]
        by_cases hl : ow/32 < 3
        · have hl' : ow < 96 := by omega
          rw [if_pos hl, if_pos (decide_eq_true hl')]; rfl
        · have hl' : ¬ ow < 96 := by omega
          rw [if_neg hl, if_neg (by simpa using hl' : ¬decide (ow < 96) = true)]; rfl
      have c6 : c.getReg .x6 = 0xffe000#64 := by
        simp only [c, Result.toState, SymState.toState_getReg, rankB19.res, RegFile.get, E.eval]
      exact ⟨c, 10, le_rfl, (ha.trans hb).trans hc, by rw [pc]; split_ifs <;> rfl,
        by rw [if_pos ⟨h1, hn⟩]; exact c6, rc, rfl⟩
    · rw [if_neg hn] at pb ⊢
      exact ⟨b, 7, by decide, ha.trans hb, pb, by rw [if_neg (fun h => hn h.2)]; exact b6, rb, rfl⟩
  rw [if_neg h1] at pa
  let b := rankB3.res.toState a
  have hb := symRun_sound rankB3 (rank_code 3 1 (by decide)) a pa (by
    simp [Result.obligs, rankB3.res, Oblig.all])
  have rb : RegsPreserved selectClob s b :=
    ra.trans (SymState.regsPreserved (clob := selectClob) rfl a _) (fun _ h => h) (fun _ h => h)
  have b6 : b.getReg .x6 = 0xffd000#64 := (SymState.regsPreserved (clob := []) rfl a _ .x6 (by decide)).trans a6
  have pb : b.pc = if r = 0 then rankPC 10 else rankPC 4 := by
    change (if (a.getReg .x9 == 0#64) = true then rankPC 10 else rankPC 4) = _
    rw [ra .x9 (by decide), h9]
    simp only [beq_iff_eq, rank_eq (by omega : r < 2^64) (by decide : 0 < 2^64)]
  by_cases h0 : r = 0
  · rw [if_pos h0] at pb
    exact ⟨b, 4, by decide, ha.trans hb, by rw [rankChoice, if_pos h0, pb], by rw [if_neg (fun h => h1 h.1)]; exact b6, rb, rfl⟩
  rw [if_neg h0] at pb
  let c := rankB4.res.toState b
  have hc := symRun_sound rankB4 (rank_code 4 2 (by decide)) b pb (by
    simp [Result.obligs, rankB4.res, Oblig.all])
  have rc : RegsPreserved selectClob s c :=
    rb.trans (SymState.regsPreserved (clob := selectClob) rfl b _) (fun _ h => h) (fun _ h => h)
  have c6 : c.getReg .x6 = 0xffd000#64 := (SymState.regsPreserved (clob := [.x5]) rfl b _ .x6 (by decide)).trans b6
  have pc : c.pc = if r = 14 then rankPC 8 else rankPC 6 := by
    change (if (b.getReg .x9 == 14#64) = true then rankPC 8 else rankPC 6) = _
    rw [rb .x9 (by decide), h9]
    simp only [beq_iff_eq, rank_eq (by omega : r < 2^64) (by decide : 14 < 2^64)]
  rw [rankChoice, if_neg h0, if_neg h1]
  exact ⟨c, 6, by decide, (ha.trans hb).trans hc, by rw [pc]; split_ifs <;> rfl, by rw [if_neg (fun h => h1 h.1)]; exact c6, rc, rfl⟩

def rankCap (U ow : Nat) : Nat := rankBase U ow 1 - 16

def roundCap (U ow r : Nat) : Nat :=
  if r = 1 then rankCap U ow else RO_F_ROUNDS + 8*r

def roundField (U ow r j : Nat) : Nat :=
  if j < 4 then CodeW.capAt U ow r j
  else if j = 4 then (CodeW.capsAt U ow r).length
  else if j = 5 ∧ r = 1 then 9
  else if j = 7 then 1 + S2795.Scheme.ftsEdgeOff r else 0

private def capBytes (U ow r : Nat) :=
  (List.range 8).map (fun j => BitVec.ofNat 8 (roundField U ow r j))

private theorem cap_section (U ow r : Nat) (hr : r < 15) :
    ∃ b bs i, (b,bs) ∈ dataSections ∧ b % 8 = 0 ∧ roundCap U ow r = b + i ∧
      b + i + 8 ≤ 2^64 ∧ (bs.drop i).take 8 = capBytes U ow r := by
  by_cases h : r = 1
  · subst r
    simp only [roundCap, rankCap, rankBase, capBytes, roundField, CodeW.capAt,
      CodeW.capsAt, Nat.one_ne_zero, if_false, if_true]
    by_cases hw : U = 16
    · simp only [if_pos hw]
      by_cases hl : CodeW.lane1 ow < 3
      · simp only [if_pos hl]
        exact ⟨RO_F_R1_SYN_CAP, (dataSections.getD 11 (0, [])).2, 0,
          List.mem_of_getElem? (i := 11) rfl, rfl, rfl, by decide, rfl⟩
      · simp only [if_neg hl]
        exact ⟨RO_F_R1_RAW_CAP, (dataSections.getD 13 (0, [])).2, 0,
          List.mem_of_getElem? (i := 13) rfl, rfl, rfl, by decide, rfl⟩
    · simp only [if_neg hw]
      exact ⟨RO_F_R1_WIDE_CAP, (dataSections.getD 9 (0, [])).2, 0,
        List.mem_of_getElem? (i := 9) rfl, rfl, rfl, by decide, rfl⟩
  refine ⟨RO_META, (dataSections.getD 18 (0, [])).2, 712 + 8*r,
    List.mem_of_getElem? (i := 18) rfl, rfl, ?_, ?_, ?_⟩
  · rw [roundCap, if_neg h, ← Nat.add_assoc]
  · change 0xfffa70 + (712 + 8*r) + 8 ≤ 2^64
    omega
  · simp only [capBytes, roundField, CodeW.capAt, CodeW.capsAt, if_neg h]
    interval_cases r <;> first | contradiction | decide +kernel

theorem RodataAt.roundCapByte {s : MachineState} (h : RodataAt s) (U ow r j : Nat)
    (hr : r < 15) (hj : j < 8) :
    (s.getByte (BitVec.ofNat 64 (roundCap U ow r + j))).zeroExtend 64 =
      BitVec.ofNat 64 (roundField U ow r j) := by
  obtain ⟨b, bs, i, mem, ha, eq, hu, row⟩ := cap_section U ow r hr
  have len := congrArg List.length row
  simp only [capBytes, List.length_map, List.length_range, List.length_take, List.length_drop] at len
  have hb := congrArg (fun l => l[j]?) row
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop, capBytes, List.getElem?_map,
    List.getElem?_range hj, Option.map_some] at hb
  rw [eq, Nat.add_assoc, (h.section mem).byte ha (by omega) (by omega), hb, Option.getD_some]
  have lt : roundField U ow r j < 256 := by
    have limits : (CodeW.capsAt U ow r).length < 256 ∧ ∀ x ∈ CodeW.capsAt U ow r, x < 256 := by
      unfold CodeW.capsAt CodeW.caps
      split_ifs <;> decide
    unfold roundField
    split
    · rw [CodeW.capAt, List.getD_eq_getElem?_getD]
      by_cases hj' : j < (CodeW.capsAt U ow r).length
      · rw [List.getElem?_eq_getElem hj']
        exact limits.2 _ (List.getElem_mem _)
      · rw [List.getElem?_eq_none (by omega)]; decide
    · have := limits.1
      unfold S2795.Scheme.ftsEdgeOff
      split_ifs <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem rank_load (s : MachineState) (U ow r : Nat)
    (hp : s.pc = rankPC (rankChoice U ow r))
    (h6 : s.getReg .x6 = (if r = 1 ∧ U = 16 then 0xffe000#64 else 0xffd000#64))
    (hv : accessValid (s.getReg .x2 + 104#64) 8 = true) :
    ∃ t n, n ≤ 4 ∧ Steps verifyImage s n n t ∧ t.pc = rankPC 27 ∧
      RegsPreserved selectClob s t ∧ t.getReg .x6 = BitVec.ofNat 64 (rankBase U ow r) ∧
      ∀ a, t.getMem a = if r = 1 ∧ a = s.getReg .x2 + 104#64
        then BitVec.ofNat 64 (rankCap U ow) else s.getMem a := by
  have doCap : ∀ (u : MachineState) (base : Nat), u.pc = rankPC 25 →
      u.getReg .x6 = BitVec.ofNat 64 base → accessValid (u.getReg .x2 + 104#64) 8 = true →
      ∃ t, Steps verifyImage u 2 2 t ∧ t.pc = rankPC 27 ∧ RegsPreserved selectClob u t ∧
        t.getReg .x6 = BitVec.ofNat 64 base ∧
        ∀ a, t.getMem a = if a = u.getReg .x2 + 104#64 then BitVec.ofNat 64 base + 0xfffffffffffffff0#64 else u.getMem a := by
    intro u base up u6 uv
    have hc := symRun_sound rankBCap (rank_code 25 2 (by decide)) u up (by
      simp [Result.obligs, rankBCap.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, uv])
    refine ⟨rankBCap.res.toState u, hc, rfl, SymState.regsPreserved rfl u _, u6, fun a => ?_⟩
    simp only [Result.toState_getMem, rankBCap.res, memEval, Addr.eval, E.eval, BinOp.eval, u6]
  by_cases h1 : r = 1
  · subst r
    simp only [rankChoice, rankCap, rankBase, Nat.one_ne_zero, if_false, if_true, true_and] at hp h6 ⊢
    by_cases hu : U = 16
    · rw [if_pos hu] at hp h6 ⊢
      by_cases hl : CodeW.lane1 ow < 3
      · rw [if_pos hl] at hp ⊢
        have h := symRun_sound rankB24 (rank_code 24 1 (by decide)) s hp (by simp [Result.obligs, rankB24.res, Oblig.all])
        let u := rankB24.res.toState s
        have ru : RegsPreserved selectClob s u := SymState.regsPreserved rfl s _
        have u6 : u.getReg .x6 = BitVec.ofNat 64 0xffdfa0 := by
          change s.getReg .x6 + 0xffffffffffffffa0#64 = _; rw [h6]; rfl
        obtain ⟨t, st, pt, rt, t6, mt⟩ := doCap u 0xffdfa0 rfl u6 (by rw [ru .x2 (by decide)]; exact hv)
        refine ⟨t, 3, by decide, h.trans st, pt, ru.trans rt (fun _ h => h) (fun _ h => h), t6, fun a => ?_⟩
        rw [mt, ru .x2 (by decide)]; rfl
      · rw [if_neg hl] at hp ⊢
        have h := symRun_sound rankB22 (rank_code 22 2 (by decide)) s hp (by simp [Result.obligs, rankB22.res, Oblig.all])
        let u := rankB22.res.toState s
        have ru : RegsPreserved selectClob s u := SymState.regsPreserved rfl s _
        have u6 : u.getReg .x6 = BitVec.ofNat 64 0xffe7b0 := by
          change s.getReg .x6 + 1968#64 = _; rw [h6]; rfl
        obtain ⟨t, st, pt, rt, t6, mt⟩ := doCap u 0xffe7b0 rfl u6 (by rw [ru .x2 (by decide)]; exact hv)
        refine ⟨t, 4, le_rfl, h.trans st, pt, ru.trans rt (fun _ h => h) (fun _ h => h), t6, fun a => ?_⟩
        rw [mt, ru .x2 (by decide)]; rfl
    · rw [if_neg hu] at hp h6 ⊢
      have h := symRun_sound rankB17 (rank_code 17 2 (by decide)) s hp (by simp [Result.obligs, rankB17.res, Oblig.all])
      let u := rankB17.res.toState s
      have ru : RegsPreserved selectClob s u := SymState.regsPreserved rfl s _
      have u6 : u.getReg .x6 = BitVec.ofNat 64 0xffd790 := by
        change s.getReg .x6 + 1936#64 = _; rw [h6]; rfl
      obtain ⟨t, st, pt, rt, t6, mt⟩ := doCap u 0xffd790 rfl u6 (by rw [ru .x2 (by decide)]; exact hv)
      refine ⟨t, 4, le_rfl, h.trans st, pt, ru.trans rt (fun _ h => h) (fun _ h => h), t6, fun a => ?_⟩
      rw [mt, ru .x2 (by decide)]; rfl
  simp only [rankChoice, rankBase, h1, false_and, if_false] at hp h6 ⊢
  by_cases h0 : r = 0
  · rw [if_pos h0] at hp ⊢
    have h := symRun_sound rankB10 (rank_code 10 3 (by decide)) s hp (by simp [Result.obligs, rankB10.res, Oblig.all])
    exact ⟨_, 3, by decide, h, rfl, SymState.regsPreserved rfl s _, rfl, fun _ => rfl⟩
  rw [if_neg h0] at hp ⊢
  by_cases h14 : r = 14
  · rw [if_pos h14] at hp ⊢
    have h := symRun_sound rankB8 (rank_code 8 2 (by decide)) s hp (by simp [Result.obligs, rankB8.res, Oblig.all])
    refine ⟨_, 2, by decide, h, rfl, SymState.regsPreserved rfl s _, ?_, fun _ => rfl⟩
    change s.getReg .x6 + 896#64 = _; rw [h6]; rfl
  · rw [if_neg h14] at hp ⊢
    have h := symRun_sound rankB6 (rank_code 6 2 (by decide)) s hp (by simp [Result.obligs, rankB6.res, Oblig.all])
    refine ⟨_, 2, by decide, h, rfl, SymState.regsPreserved rfl s _, ?_, fun _ => rfl⟩
    change s.getReg .x6 + 0xffffffffffffff80#64 = _; rw [h6]; rfl

theorem rankLookup_spec (s : MachineState) (u ow r k : Nat) (hr : r < 15) (hu : 4 ≤ u ∧ u ≤ 6)
    (ho : ow < CodeW.nOwners (2^u) r) (hk : k < CodeW.roundN r)
    (hp : s.pc = VF_PC_rank_lookup) (hro : RodataAt s)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h22 : s.getReg .x22 = BitVec.ofNat 64 ow)
    (huLog : s.getMem 0x1118#64 = BitVec.ofNat 64 u)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 k) (h12 : s.getReg .x12 = ADDR_BGS_DIGS)
    (hsp : StackOK s 0) (hhi : (s.getReg .x2).toNat + 112 ≤ RO_FOLD_ODD) :
    let a := (s.getReg .x2).toNat + 104
    ∃ t n, n ≤ 38 ∧ Steps verifyImage s n n t ∧
      Ret s t rankClob [(0x1240,0x1260), (a,a+8)] ∧ FDigs t r (CodeW.digitsAt (2^u) ow r k) ∧
      t.getMem (s.getReg .x2 + 104#64) = if r = 1 then BitVec.ofNat 64 (rankCap (2^u) ow)
        else s.getMem (s.getReg .x2 + 104#64) := by
  intro a
  obtain ⟨x, i, hi, st, px, x6, rx, mx⟩ := rank_select s u ow r hr hu ho hp h9 h22 huLog
  have eq : (s.getReg .x2 + 104#64).toNat = a := by
    rw [BitVec.toNat_add, show (104#64 : Word).toNat = 104 from rfl, Nat.mod_eq_of_lt]
    · unfold RO_FOLD_ODD at hhi; omega
  have hv : accessValid (x.getReg .x2 + 104#64) 8 = true := by
    rw [rx _ (by decide)]
    obtain ⟨ha, _, _⟩ := hsp
    apply accessValid_of_nat
    · rw [eq]; exact le_trans hhi (by decide)
    · rw [eq]; unfold a; omega
  obtain ⟨y, j, hj, st', py, ry, y6, my⟩ := rank_load x (2^u) ow r px x6 hv
  have rsy : RegsPreserved selectClob s y := rx.trans ry (fun _ h => h) (fun _ h => h)
  have read (z : Word) : y.getMem z = if r = 1 ∧ z = s.getReg .x2 + 104#64
      then BitVec.ofNat 64 (rankCap (2^u) ow) else s.getMem z := by
    rw [my, rx _ (by decide), show x.getMem z = s.getMem z from congrFun mx z]
  have ro : RodataAt y := by
    intro w hw
    have hl := verifyData_length
    rw [read, if_neg, hro w hw]
    rintro ⟨_, e⟩
    have := congrArg BitVec.toNat e
    unfold RO_FOLD_ODD at *
    rw [bv_ofNat_toNat_of_lt (by omega), eq] at this
    unfold a at this
    omega
  obtain ⟨t, stt, ⟨pt, rt, mt⟩, digits⟩ := emit_word (2^u) ow r k hr hk py y6
    ((rsy _ (by decide)).trans h11) ((rsy _ (by decide)).trans h12) ro
  refine ⟨t, _, by omega, (st.trans st').trans stt, ⟨?_, ?_, ?_⟩, digits, ?_⟩
  · rw [pt, rsy _ (by decide)]
  · exact rsy.trans rt (by decide) (fun _ h => h)
  · intro z hz
    rw [mt z (by intro b hb; exact hz b (by simp [List.mem_singleton.1 hb])), read, if_neg]
    rintro ⟨_, e⟩
    have h : z.toNat < a ∨ a+8 ≤ z.toNat := hz (a,a+8) (by simp)
    rw [e, eq] at h
    omega
  · rw [mt _ (by
      intro b hb
      rw [List.mem_singleton.1 hb, eq]
      right
      have := hsp.2.1
      change 0x1260 ≤ a
      unfold a; omega), read]
    simp

theorem rankLookup_digest (s : MachineState) (gd : GoodDigest) (r : Fin 15)
    (hp : s.pc = VF_PC_rank_lookup) (hro : RodataAt s)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 r.val)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r.val))
    (huLog : s.getMem 0x1118#64 = BitVec.ofNat 64 gd.pos.uLog)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (gd.ch.wd r).val) (h12 : s.getReg .x12 = ADDR_BGS_DIGS)
    (hsp : StackOK s 0) (hhi : (s.getReg .x2).toNat + 112 ≤ RO_FOLD_ODD)
    (hsaved : r.val ≠ 1 → s.getMem (s.getReg .x2 + 104#64) =
      BitVec.ofNat 64 (RO_F_ROUNDS + 8*r.val)) :
    let a := (s.getReg .x2).toNat + 104
    ∃ t n, n ≤ 38 ∧ Steps verifyImage s n n t ∧
      Ret s t rankClob [(0x1240,0x1260), (a,a+8)] ∧ FDigs t r.val (gd.ch.digitsAt gd.pos.U r.val) ∧
      t.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 (roundCap gd.pos.U (gd.owner r.val) r.val) := by
  have hu : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by
    unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have ho : gd.owner r.val < CodeW.nOwners gd.pos.U r.val := by
    obtain ⟨h0, h1, hall⟩ := CodeW.Mean.owner_lt hU gd.ch
    unfold GoodDigest.owner CodeW.nOwners
    split_ifs with h h'
    · rw [h]; exact h0
    · rw [h']; exact lt_min h1 (hall 1)
    · exact hall _
  obtain ⟨t, n, hn, st, ret, dig, cap⟩ := rankLookup_spec s gd.pos.uLog (gd.owner r.val)
    r.val (gd.ch.wd r).val r.isLt hu ho (gd.ch.wd r).isLt hp hro h9 h22 huLog h11 h12 hsp hhi
  refine ⟨t, n, hn, st, ret, ?_, ?_⟩
  · rw [CodeW.Choice.digitsAt, dif_pos r.isLt]; exact dig
  · rw [cap, roundCap]
    split_ifs with h
    · rfl
    · exact hsaved h

end ShrincsGolfCandidate.S2769.Machine.Survive
