-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.HtVerPath
import ShrincsGolfCandidate.Match.Machine.FtsVerLevel
import ShrincsGolfCandidate.Match.Machine.PkWords


namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

shrincs_block b174 := symRun { noAlias := true } (sl 155 2) (pcv 155) 60
shrincs_block b181 := symRun { noAlias := true } (sl 162 4) (pcv 162) 60
shrincs_block b185 := symRun { noAlias := true } (sl 166 5) (pcv 166) 60
shrincs_block b190 := symRun { noAlias := true } (sl 171 4) (pcv 171) 60
shrincs_block b194 := symRun { noAlias := true } (sl 175 12) (pcv 175) 60
shrincs_block b206 := symRun { noAlias := true } (sl 187 1) (pcv 187) 60
shrincs_block b207 := symRun { noAlias := true } (sl 188 4) (pcv 188) 60

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

def climbN (l : Nat) : Nat := if l = 3 then 9 else htHeight l - 1
theorem climbN_le : ∀ l < 4, climbN l ≤ 9 := by decide

def atPc (l k : Nat) : Word := if k < climbN l then pcv 155 else pcv 192

def keyResidue (s : MachineState) := (s.getMem 0x3530#64).toNat

def topResidue (lo hi key : Word) : Word :=
  let r := residue lo hi 2621440#64 1048576#64
  let q := r >>> 19
  r + ((rv64_remu (key + 5#64 - q) 5#64 - q) <<< 19)

theorem topResidue_eq {x : Node} (hx : nodeHiBit x = 0) {k : Nat} (hk : k < 5) :
    (topResidue (nodeLo0 x) (nodeLo1 x) (BitVec.ofNat 64 k)).toNat =
      x.toNat % 524288 + (k + 5 - x.toNat / 524288 % 5) % 5 * 524288 := by
  let a := x.toNat % 2621440
  have ha : a < 2621440 := Nat.mod_lt _ (by decide)
  have he : residue (nodeLo0 x) (nodeLo1 x) 2621440#64 1048576#64 = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    exact residue_eq (m := 2621440) (by decide) (by decide) (Pk.noHigh hx)
  have hshr : BitVec.ofNat 64 a >>> 19 = BitVec.ofNat 64 (a / 524288) := by
    simpa only [show 2 ^ 19 = 524288 from rfl] using bv_shr_ofNat_eq a 19 (by omega)
  have hsh : ∀ q < 5, ∀ q' < 5,
      ((BitVec.ofNat 64 q' - BitVec.ofNat 64 q) <<< 19).toNat =
        if q ≤ q' then (q' - q) * 524288 else 2 ^ 64 - (q - q') * 524288 := by decide
  have hmod : a / 524288 = x.toNat / 524288 % 5 := by unfold a; omega
  have hr : a % 524288 = x.toNat % 524288 := by unfold a; omega
  rw [topResidue, he, hshr, show (5#64 : Word) = BitVec.ofNat 64 5 from rfl, bv_ofNat_add,
    bv_ofNat_sub (by omega) (by omega), rv64_remu_ofNat _ 5 (by omega) (by decide) (by decide),
    BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), hsh _ (by omega) _ (Nat.mod_lt _ (by decide))]
  rw [← hr, ← hmod]
  split_ifs <;> omega

def Sib (s : MachineState) (A : Nat) (cur sib : Node) : Prop :=
  let a := BitVec.ofNat 64 A
  let r := if A = mnodeA 36 then topResidue (nodeLo0 cur) (nodeLo1 cur) (s.getMem (a + 16#64))
    else residue (nodeLo0 cur) (nodeLo1 cur) (s.getMem (a + 16#64)) (s.getMem (a + 24#64))
  let lo := s.getMem a + r
  lo = nodeLo0 sib ∧ s.getMem (a + 8#64) + (if lo.ult r then 1#64 else 0#64) = nodeLo1 sib ∧
    nodeHiBit sib = 0

theorem slot_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {j : Nat}
    (hj : j < 36) (cur : Node) (hc : nodeHiBit cur = 0) :
    Sib s (mnodeA j) cur (sibAt gd.pos p j cur) := by
  obtain ⟨hl,hh,hb⟩ := V.slots.join V.enc.2.2.2.2.2.2.1 hj (Pk.noHigh hc)
  have keep (i : Nat) (hi : i ≤ 24) : s.getMem (BitVec.ofNat 64 (mnodeA j) + BitVec.ofNat 64 i) =
      s0.getMem (BitVec.ofNat 64 (mnodeA j + i)) := by
    rw [bv_ofNat_add]
    exact V.get hF _ (by unfold Saf mnodeA; omega)
  simp only [Sib, if_neg (show mnodeA j ≠ mnodeA 36 by unfold mnodeA; omega)]
  rw [keep 8 (by decide), keep 16 (by decide), keep 24 (by decide), V.get hF _ (by unfold Saf mnodeA; omega)]
  exact ⟨hl, hh, Machine.HtVer.slot_hi (nodeHiBit_lt2 _) hb⟩

theorem key_lt (V : Env s0 gd p authTop) : keyResidue s0 < 5 := by
  obtain ⟨pk,ht⟩ := V.top
  have h : pkUnpackSum pk < 5 := Nat.mod_lt _ (by decide)
  rw [keyResidue, ht.residue, bv_ofNat_toNat_of_lt (by omega)]
  exact h

private theorem fit (a b : Nat) (ha : a * 2621440 < 135 * 2^120) (hb : b < 2^64) : a * 2621440 + b < 2^128 :=
  lt_trans (Nat.add_lt_add ha hb) (by decide)

theorem top_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s)
    (cur : Node) (hc : nodeHiBit cur = 0) :
    Sib s (mnodeA 36) cur (topJoin (keyResidue s0) authTop cur) := by
  obtain ⟨pk,ht⟩ := V.top
  have h0 : s.getMem 0x3520#64 = BitVec.ofNat 64 (authTop * 2621440) :=
    (V.get hF 0x3520 (by unfold Saf; decide)).trans ht.base.1
  have h8 : s.getMem 0x3528#64 = BitVec.ofNat 64 (authTop * 2621440 / 2^64) :=
    (V.get hF 0x3528 (by unfold Saf; decide)).trans ht.base.2
  have h16 : s.getMem 0x3530#64 = BitVec.ofNat 64 (keyResidue s0) := by
    rw [keyResidue, BitVec.ofNat_toNat]
    exact V.get hF 0x3530 (by unfold Saf; decide)
  let r := topResidue (nodeLo0 cur) (nodeLo1 cur) (BitVec.ofNat 64 (keyResidue s0))
  have hk := key_lt V
  have er : r.toNat = _ := topResidue_eq hc hk
  have hu : authTop * 2621440 < 135 * 2^120 := V.topOk
  have he : BitVec.ofNat 129 (authTop * 2621440 + r.toNat) = topJoin (keyResidue s0) authTop cur := by
    change _ = BitVec.ofNat 129 ((authTop * 5 + (keyResidue s0 % 5 + 5 - cur.toNat / 524288 % 5) % 5) * 524288 + cur.toNat % 524288)
    rw [Nat.mod_eq_of_lt hk]
    apply congrArg (BitVec.ofNat 129)
    rw [er]
    generalize (keyResidue s0 + 5 - cur.toNat / 524288 % 5) % 5 = b
    omega
  have hj := join_add (v := authTop * 2621440) (r := r) (fit _ _ hu r.isLt)
  dsimp only at hj
  rw [he] at hj
  simp only [Sib, if_true]
  change s.getMem 0x3520#64 + topResidue _ _ (s.getMem 0x3530#64) = _ ∧ s.getMem 0x3528#64 + _ = _ ∧ _
  simp only [show BitVec.ofNat 64 (mnodeA 36) = 0x3520#64 from rfl,
    show (0x3520#64 + 16#64 : Word) = 0x3530#64 from rfl, h0, h8, h16]
  exact ⟨hj.1, hj.2.1, Machine.HtVer.slot_hi (nodeHiBit_lt2 _) hj.2.2⟩

abbrev jp (i : Nat) := 0x2610#64 + BitVec.ofNat 64 (4 * i)
def js (i n : Nat) := (helperWords.drop i).take n

theorem jstep {r : Result} {i n : Nat} (hr : symRun {} (js i n) (jp i) n = some r)
    (h : i + n ≤ 130) (s : MachineState) (hpc : s.pc = jp i) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_helpers i n (by rw [helperWords_length]; exact h)) s hpc ho

shrincs_block j176 := symRun ⟨true⟩ (sl 157 1) (pcv 157) 60
shrincs_block jHtCheck := symRun {} (js 3 3) (jp 3) 3
shrincs_block jHtSlot := symRun {} (js 6 15) (jp 6) 15
shrincs_block jTop := symRun {} (js 21 16) (jp 21) 16
shrincs_block jCarry := symRun {} (js 15 6) (jp 15) 6

private theorem shl20_eq_mul (x : Word) : x <<< 20 = x * 1048576#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]

abbrev joinClob : List Reg := [.x1,.x6,.x7,.x28,.x29,.x30,.x31]

set_option maxHeartbeats 1500000 in
theorem join_run {s : MachineState} {A : Nat} {cur sib : Node}
    (hpc : s.pc = pcv 157) (h5 : s.getReg .x5 = BitVec.ofNat 64 A)
    (h20 : s.getReg .x20 = nodeLo0 cur) (h21 : s.getReg .x21 = nodeLo1 cur)
    (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    ∃ t n c, n ≤ 26 ∧ c ≤ (if A = mnodeA 36 then 38 else 31) ∧
      Steps verifyImage s n c t ∧ t.pc = pcv 162 ∧ t.getReg .x6 = nodeLo0 sib ∧
      t.getReg .x7 = nodeLo1 sib ∧ nodeHiBit sib = 0 ∧ RegsPreserved joinClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ joinClob, r ∈ joinClob := fun _ h => h
  have st := stp j176 (by decide) s hpc trivial
  have b := jstep jHtCheck (by decide) (j176.res.toState s) rfl trivial
  let u := jHtCheck.res.toState (j176.res.toState s)
  have r0 : RegsPreserved joinClob s (j176.res.toState s) := SymState.regsPreserved rfl s _
  have ru : RegsPreserved joinClob s u := r0.trans (SymState.regsPreserved (clob := joinClob) rfl _ _) idr idr
  have mu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u1 : u.getReg .x1 = pcv 158 := rfl
  have u5 : u.getReg .x5 = BitVec.ofNat 64 A := h5
  have pc : u.pc = if A = mnodeA 36 then jp 21 else jp 6 := by
    simp only [u, Result.toState_pc, jHtCheck.res, E.eval, CmpOp.eval, Result.toState_getReg, j176.res, RegFile.get]
    simp only [h5]
    have eq : BitVec.ofNat 64 A = 13600#64 ↔ A = mnodeA 36 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (n := A) (by omega)] at this
        exact this
      · rintro rfl; rfl
    simp only [beq_iff_eq, eq]
    split_ifs <;> rfl
  have su : Steps verifyImage s 4 4 u := st.trans b
  clear_value u
  by_cases ht : A = mnodeA 36
  · subst A
    rw [if_pos rfl] at pc ⊢
    simp only [Sib, if_true] at hs
    have jt := jstep jTop (by decide) u pc (by
      simp only [Result.obligs, jTop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5]; decide)
    let v := jTop.res.toState u
    have rv : RegsPreserved joinClob s v := ru.trans (SymState.regsPreserved (clob := joinClob) rfl u _) idr idr
    have mv : ∀ a, v.getMem a = s.getMem a := mu
    have pv : v.pc = jp 15 := rfl
    have v1 : v.getReg .x1 = pcv 158 := u1
    have v5 : v.getReg .x5 = BitVec.ofNat 64 (mnodeA 36) := u5
    have v30 : v.getReg .x30 = topResidue (nodeLo0 cur) (nodeLo1 cur) (s.getMem (BitVec.ofNat 64 (mnodeA 36) + 16#64)) := by
      simp only [v, Result.toState_getReg, jTop.res, RegFile.get, E.eval, BinOp.eval, u5, mu,
        ru .x20 (by decide), ru .x21 (by decide), h20, h21, topResidue, residue, BitVec.reduceToNat, Nat.reduceMod, shl20_eq_mul]
    have hjt_c : jTop.res.cycles ≤ 28 := by decide
    have jt' : Steps verifyImage u 16 jTop.res.cycles v := jt
    clear_value v
    have jc := jstep jCarry (by decide) v pv (by
      simp only [Result.obligs, jCarry.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v5]; decide)
    have hjc_s : jCarry.res.steps = 6 := rfl
    have hjc_c : jCarry.res.cycles = 6 := rfl
    refine ⟨_,_,_, by change 4 + 16 + jCarry.res.steps ≤ 26; omega,
      by change 4 + jTop.res.cycles + jCarry.res.cycles ≤ 38; omega, (su.trans jt').trans jc, ?_, ?_, ?_, hs.2.2,
      rv.trans (SymState.regsPreserved (clob := joinClob) rfl v _) idr idr, mv⟩
    · simp only [Result.toState_pc, jCarry.res, E.eval, BinOp.eval, v1]; rfl
    · refine Eq.trans ?_ hs.1
      simp only [Result.toState_getReg, jCarry.res, RegFile.get, E.eval, BinOp.eval, v5, mv, v30]
    · refine Eq.trans ?_ hs.2.1
      simp only [Result.toState_getReg, jCarry.res, RegFile.get, E.eval, BinOp.eval, v5, mv, v30]
      rfl
  · rw [if_neg ht] at pc ⊢
    simp only [Sib, if_neg ht] at hs
    have valid (i : Nat) (hi : i % 8 = 0) (hi' : i ≤ 24) :
        accessValid (BitVec.ofNat 64 A + BitVec.ofNat 64 i) 8 = true := by
      rw [bv_ofNat_add]
      exact ofNat_valid (by omega) (by omega)
    have k := jstep jHtSlot (by decide) u pc (by
      simp only [Result.obligs, jHtSlot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5]
      repeat' first | constructor | exact valid 0 (by decide) (by decide) | exact valid 8 (by decide) (by decide) |
        exact valid 16 (by decide) (by decide) | exact valid 24 (by decide) (by decide))
    refine ⟨_,_,_, by decide, by decide, su.trans k, ?_, ?_, ?_, hs.2.2,
      ru.trans (SymState.regsPreserved (clob := joinClob) rfl u _) idr idr, mu⟩
    · simp only [Result.toState_pc, jHtSlot.res, E.eval, BinOp.eval, u1]; rfl
    · refine Eq.trans ?_ hs.1
      simp only [Result.toState_getReg, jHtSlot.res, RegFile.get, E.eval, BinOp.eval, u5, mu,
        ru .x20 (by decide), ru .x21 (by decide), h20, h21, residue]
    · refine Eq.trans ?_ hs.2.1
      simp only [Result.toState_getReg, jHtSlot.res, RegFile.get, E.eval, BinOp.eval, u5, mu,
        ru .x20 (by decide), ru .x21 (by decide), h20, h21, residue]
      rfl

structure Nd (s0 : MachineState) (l tree lf P k idx nc : Nat) (cur : Node) (s : MachineState) : Prop where
  lr : LR s0 l tree lf s
  x20 : s.getReg .x20 = nodeLo0 cur
  x21 : s.getReg .x21 = nodeLo1 cur
  hb : nodeHiBit cur = 0
  x22 : s.getReg .x22 = BitVec.ofNat 64 nc <<< 33
  x23 : s.getReg .x23 = BitVec.ofNat 64 (climbN l)
  x24 : s.getReg .x24 = BitVec.ofNat 64 (mnodeA P)
  x25 : s.getReg .x25 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 k

theorem children {s : MachineState} {A l tree lf P k idx nc : Nat} {cur sib : Node} (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 157)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    ∃ t n c, n ≤ 35 ∧ c ≤ (if A = mnodeA 36 then 47 else 40) ∧ Steps verifyImage s n c t ∧ t.pc = pcv 175 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur sib).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur sib).2 ∧ RegsPreserved [.x1, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ ([.x1, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] : List Reg), r ∈ ([.x1, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] : List Reg) := fun _ h => h
  obtain ⟨v,n,c,hn,hc,st,pv,v6,v7,gh,rv,mv⟩ := join_run hpc hx5 H.x20 H.x21 h8 hA hs
  have b := stp b181 (by decide) v pv trivial
  have s1 := st.trans b
  have p1 : (b181.res.toState v).pc = if idx % 2 = 0 then pcv 166 else pcv 171 := by
    simp only [Result.toState_pc, b181.res, E.eval, BinOp.eval, CmpOp.eval, rv .x25 (by decide), H.x25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have r1 : RegsPreserved [.x1, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s (b181.res.toState v) :=
    rv.trans (SymState.regsPreserved (clob := [.x14,.x17,.x28]) rfl v _) (by decide) (by decide)
  have m1 : ∀ a, (b181.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have u6 : (b181.res.toState v).getReg .x6 = nodeLo0 sib := v6
  have u7 : (b181.res.toState v).getReg .x7 = nodeLo1 sib := v7
  have u14 : (b181.res.toState v).getReg .x14 = 0#64 := rfl
  have u17 : (b181.res.toState v).getReg .x17 = 0#64 := rfl
  generalize b181.res.toState v = u at *
  have u20 := (r1 .x20 (by decide)).trans H.x20
  have u21 := (r1 .x21 (by decide)).trans H.x21
  rcases Nat.mod_two_eq_zero_or_one idx with h | h
  · rw [if_pos h] at p1
    have s2 := stp b185 (by decide) u p1 (by simp [Result.obligs, b185.res, Oblig.all])
    refine ⟨_, _, _, by simp only [b181.res, b185.res]; omega, by simp only [b181.res, b185.res]; split_ifs at hc ⊢ <;> omega, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) rfl u _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩ <;> simp only [order, if_pos h]
    · exact ⟨u20, u21, by rw [H.hb]; exact u14⟩
    · exact ⟨u6, u7, by rw [gh]; exact u17⟩
  · rw [if_neg (by omega)] at p1
    have s2 := stp b190 (by decide) u p1 (by simp [Result.obligs, b190.res, Oblig.all])
    refine ⟨_, _, _, by simp only [b181.res, b190.res]; omega, by simp only [b181.res, b190.res]; split_ifs at hc ⊢ <;> omega, s1.trans s2, rfl, ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) rfl u _) hid hid,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩ <;> simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
    · exact ⟨u6, u7, by rw [gh]; exact u14⟩
    · exact ⟨u20, u21, by rw [H.hb]; exact u17⟩

theorem hdr_node (l idx k nc : Nat) (hl : l < 4) (hi : idx < 1024) (hk : k < 9) (hn : nc < 128) :
    ((((512#64 ||| (BitVec.ofNat 64 l <<< 12)) ||| (BitVec.ofNat 64 (idx / 2) <<< 16)) ||| (BitVec.ofNat 64 k <<< 28)) ||| (BitVec.ofNat 64 nc <<< 33)) =
      packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
  rw [← hdr_nonce KIND_H_HT l (idx / 2) k nc hn]
  have hm := packHdr0_or_fields 0 KIND_H_HT l (idx / 2) k 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  rw [← hm]
  simp [KIND_H_HT]

abbrev bodyClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x22, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

shrincs_block hmmHt := symRun {} (Survive.CODE_hash_merge_m.take 17) VF_PC_hash_merge_m 20

private theorem hashMergeN_input_p6e (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r) (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    SimRun verifyImage s (hQuery q) 19
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧ t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧ MemEqOutside hashBufRange s t ∧ RootInput t (l, r) ∧
        c = ⟨19, 18 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hobl : hmmHt.res.obligs s := by simp [Result.obligs, hmmHt.res, Oblig.all]
  have hst1 := symRun_sound hmmHt (CodeAt.sub codeAt_VF_hash_merge_m 0 17 (by decide)) s hpc hobl
  set u := hmmHt.res.toState s
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved rfl s _
  have hmem1 : MemEqOutside hashBufRange s u :=
    SymState.memEqOutside s _ fun kv hkv a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [hmmHt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hu5 : u.getReg .x5 = 0#64 := rfl
  have hu10 : u.getReg .x10 = ADDR_HBUF := rfl
  have hu11 : u.getReg .x11 = 64#64 := rfl
  have hu12 : u.getReg .x12 = ADDR_HOUT := rfl
  have buf : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = packet kind layer word1 idx1 idx2 step l r j := by
    unfold packet; intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, ha0, ha4, ha7]
      exact packHdr0_or_pair_hiN kind layer idx1 idx2 step l r
    · simp [u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
    · simp [u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [u, Result.toState_getMem, hmmHt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  have hf_ec : fetch verifyImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_VF_hash_merge_m 17 0x00000073#32 rfl u rfl, decode_ecall]
  have hv := hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r] :=
    hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide) buf
  have hcomb := (SimRun.steps_then hst1 (SimRun.of_hash hf_ec hu5 hv hq)).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      exact Steps.of_ret codeAt_VF_hash_merge_m 18 rfl (writeHash u ans) (by rw [writeHash_pc]; rfl))
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  have hkeep : ∀ j < 8, (writeHash u ans |>.setPC ((writeHash u ans).getReg .x1 &&& ~~~1#64)).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
      packet kind layer word1 idx1 idx2 step l r j := fun j hj => by
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _]
    · exact buf j hj
    all_goals (rw [hu12]; rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨by change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [writeHash_getReg, hregs1 .x1 (by decide)],
    by rw [MachineState.getMem_setPC]; exact hw.1, by rw [MachineState.getMem_setPC]; exact hw.2.1,
    by rw [MachineState.getMem_setPC]; exact hw.2.2.1, by rw [MachineState.getMem_setPC]; exact hw.2.2.2,
    fun reg hreg => by rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg,
    fun a ha => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
      · exact hmem1 a ha
      all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega),
    ⟨by simpa [packet, nodesPayloadWord, ADDR_HBUF] using hkeep 2 (by decide),
     by simpa [packet, nodesPayloadWord, ADDR_HBUF] using hkeep 3 (by decide),
     by simpa [packet, nodesPayloadWord, ADDR_HBUF] using hkeep 4 (by decide),
     by simpa [packet, nodesPayloadWord, ADDR_HBUF] using hkeep 5 (by decide)⟩,
    by simp [ExecCost.add, hmmHt.res, wireCircuit, mkQuery_blocks]; decide⟩

theorem body_spec {l k idx nc A tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hnc : nc < 128)
    (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 157) (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k nc (order idx cur sib).1 (order idx cur sib).2)) 91 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf P (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧ RootInput t (order idx cur sib) ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (if A = mnodeA 36 then 104 else 97) 1) := by
  have h9 := climbN_le l hl
  have hid : ∀ r ∈ bodyClob, r ∈ bodyClob := fun _ h => h
  obtain ⟨u, n, cyc, hn, hcy, s1, p1, a1, a2, r1, m1⟩ := children H hpc hx5 h8 hA hs
  have s2 := stp b194 (by decide) u p1 (by simp [Result.obligs, b194.res, Oblig.all])
  have r2 : RegsPreserved bodyClob s (b194.res.toState u) := r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x10, .x11, .x22, .x25]) rfl u _) (by decide) (by decide)
  have e25 : (b194.res.toState u).getReg .x25 = BitVec.ofNat 64 (idx / 2) := by
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have e10 : (b194.res.toState u).getReg .x10 = packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
    rw [← hdr_node l idx k nc hl hi (by omega) hnc, ← pow_one 2, ← bv_shr_ofNat_eq idx 1 (by omega), ← H.x22]
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25, r1 .x8 (by decide), H.lr.x8,
      r1 .x26 (by decide), H.x26, r1 .x22 (by decide)]
    rfl
  have e11 : (b194.res.toState u).getReg .x11 = BitVec.ofNat 64 tree := (r1 .x18 (by decide)).trans H.lr.x18
  have a1' : NodeRegs (b194.res.toState u) .x12 .x13 .x14 _ := a1
  have a2' : NodeRegs (b194.res.toState u) .x15 .x16 .x17 _ := a2
  have m2 : ∀ a, (b194.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  have p2 : (b194.res.toState u).pc = VF_PC_hash_merge_m := rfl
  have x1 : (b194.res.toState u).getReg .x1 = pcv 187 := rfl
  have e22 : (b194.res.toState u).getReg .x22 = 0#64 := rfl
  have e23 : (b194.res.toState u).getReg .x23 = BitVec.ofNat 64 (climbN l) := (r1 .x23 (by decide)).trans H.x23
  have e24 : (b194.res.toState u).getReg .x24 = BitVec.ofNat 64 (mnodeA P) := (r1 .x24 (by decide)).trans H.x24
  have e26 : (b194.res.toState u).getReg .x26 = BitVec.ofNat 64 k := (r1 .x26 (by decide)).trans H.x26
  have s12 := s1.trans s2
  generalize b194.res.toState u = v at *
  have hm := hashMergeN_input_p6e v p2 KIND_H_HT l tree (idx / 2) k nc _ _ e10 e11 a1'.1 a1'.2.1 a1'.2.2 a2'.1 a2'.2.1 a2'.2.2
  refine (SimRun.then_exists_steps (k := 23) (simPre s12 hm (Q := fun w ans c => w.pc = pcv 187 ∧ HoutAt w ans ∧ RootInput w (order idx cur sib) ∧ RegsPreserved hashMergeMClob v w ∧
    MemEqOutside hashBufRange v w ∧ Cost c (cyc + 12 + 19) 1) ?_) (Q := _) ?_).conseq (by change n + 12 + 19 + 23 ≤ 91; omega) (fun _ _ _ h _ => h)
  · rintro w ans c ⟨wpc, w0, w8, w16, w24, wr, wm, inp, rfl⟩
    refine ⟨by rw [wpc, x1]; decide, fun i hi4 => ?_, inp, wr, wm, costMono (costAdd (costSteps _ _) (show Cost _ 19 1 from by simp [Cost, ORACLE_QUERY_RISCV_CYCLES])) le_rfl (by decide)⟩
    interval_cases i
    · simpa using w0
    · exact w8
    · exact w16
    · exact w24
  · rintro w ans c ⟨wpc, wh, inp, wr, wm, wc⟩ _
    have s3 := stp b206 (by decide) w wpc (by simp [Result.obligs, b206.res, Oblig.all])
    have m3 : ∀ a, (b206.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have r3 : RegsPreserved [.x1] w (b206.res.toState w) := SymState.regsPreserved rfl w _
    obtain ⟨y, s4, yp, y10, y11, -, yr, ym⟩ := houtNodeM_p6e (b206.res.toState w) rfl ans ((m3 _).trans (by simpa using wh 0 (by decide)))
      ((m3 _).trans (wh 1 (by decide))) ((m3 _).trans (wh 2 (by decide)))
    have ry : RegsPreserved (hashMergeMClob ++ .x1 :: .x13 :: .x14 :: houtNodeC1Clob) v y := (wr.trans r3 (by decide) (by decide)).trans yr (fun _ h => h) (by decide)
    have s5 := stp b207 (by decide) y (yp.trans (show pcv 188 &&& ~~~1#64 = pcv 188 by decide)) (by simp [Result.obligs, b207.res, Oblig.all])
    have m5 : ∀ a, (b207.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
    have r5 : RegsPreserved [.x20, .x21, .x26] y (b207.res.toState y) := SymState.regsPreserved rfl y _
    have rA : RegsPreserved bodyClob s (b207.res.toState y) := (r2.trans ry hid (by decide)).trans r5 hid (by decide)
    have y26 := (ry .x26 (by decide)).trans e26
    have y23 := (ry .x23 (by decide)).trans e23
    refine ⟨_, _, _, by decide, (s3.trans s4).trans s5, ?_, ⟨H.lr.keep rA (by decide), y10, y11, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, y23,
      (ry .x24 (by decide)).trans e24, (ry .x25 (by decide)).trans e25, ?_⟩, fun i hi4 => ((m5 _).trans ((ym _).trans (m3 _))).trans (wh i hi4), by simpa only [RootInput, m5, ym, m3] using inp, rA, fun a ha => ?_, ?_⟩
    · simp only [Result.toState, SymState.toState_pc, b207.res, E.eval, BinOp.eval, CmpOp.eval, y26, y23]
      rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [decide_eq_true_eq]; rfl
    · exact ((ry .x22 (by decide)).trans e22).trans (by decide)
    · simp only [Result.toState, SymState.toState_getReg, b207.res, RegFile.get, E.eval, BinOp.eval, y26]
      exact bv_ofNat_add _ _
    · rw [m5, ym, m3, wm a ha, m2]
    · exact costMono (costAdd wc (costSteps _ _)) (by change cyc + 12 + 19 + (1 + 21 + 4) ≤ _; split_ifs at hcy ⊢ <;> omega) (by decide)

theorem turn_spec {l k idx tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hP : P ≤ 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hpc : s.pc = atPc l k) (hs : Sib s (mnodeA P) cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k 0 (order idx cur sib).1 (order idx cur sib).2)) 93 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf (P + 1) (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧ RootInput t (order idx cur sib) ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (if P = 36 then 106 else 99) 1) := by
  rw [atPc, if_pos hk] at hpc
  have s1 := stp b174 (by decide) s hpc (by simp [Result.obligs, b174.res, Oblig.all])
  have r1 : RegsPreserved [.x5, .x24] s (b174.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b174.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u5 : (b174.res.toState s).getReg .x5 = BitVec.ofNat 64 (mnodeA P) := H.x24
  have u24 : (b174.res.toState s).getReg .x24 = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getReg, b174.res, RegFile.get, E.eval, BinOp.eval, H.x24]
    exact (bv_ofNat_add _ 32).trans (congrArg _ (by unfold mnodeA; omega))
  have up : (b174.res.toState s).pc = pcv 157 := rfl
  generalize b174.res.toState s = u at *
  have H' : Nd s0 l tree lf (P + 1) k idx 0 cur u := ⟨H.lr.keep r1 (by decide), (r1 _ (by decide)).trans H.x20, (r1 _ (by decide)).trans H.x21, H.hb,
    (r1 _ (by decide)).trans H.x22, (r1 _ (by decide)).trans H.x23, u24, (r1 _ (by decide)).trans H.x25, (r1 _ (by decide)).trans H.x26⟩
  have hs' : Sib u (mnodeA P) cur sib := by
    simpa only [Sib, m1] using hs
  refine (simPre s1 (body_spec hl hk hi (by decide) H' up u5 (by unfold mnodeA; omega) (by unfold mnodeA; omega) hs') (Q := _) ?_).conseq
    (by decide) (fun _ _ _ h _ => h)
  rintro t ans c ⟨q1, q2, q3, inp, q4, q5, q6⟩
  exact ⟨q1, q2, q3, inp, (r1.mono (by decide)).trans q4 (fun _ h => h) (fun _ h => h), fun a ha => (q5 a ha).trans (m1 a), costMono (costAdd (costSteps _ _) q6) (by simp only [b174.res]; split_ifs <;> unfold mnodeA at * <;> omega) (by decide)⟩

theorem climb_loop (V : Env s0 gd p authTop) {l tree lf b sh : Nat} (hl : l < 4) (hb : b + (htHeight l - 1 - (sh + 1)) ≤ 36) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState),
    sh + 1 ≤ k → k + n = htHeight l - 1 → idx < 1024 → Fr s0 s → Nd s0 l tree lf (b + (k - sh - 1)) k idx 0 cur s → s.pc = atPc l k →
    SimRun verifyImage s (climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt gd.pos p (b + (k - sh - 1))) n k idx cur) (93 * n) (fun t r c =>
      t.pc = atPc l (htHeight l - 1) ∧ Nd s0 l tree lf (b + (htHeight l - 1 - sh - 1)) (htHeight l - 1) (idx / 2 ^ n) 0 r t ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (99 * n) n) := by
  intro n
  induction n with
  | zero =>
    intro k idx cur s _ hkn _ _ H hpc
    obtain rfl : k = htHeight l - 1 := by omega
    rw [climbM]
    exact simPure _ (Steps.refl s) ⟨hpc, by simpa using H, RegsPreserved.refl _ _, fun _ _ => rfl, costSteps 0 0⟩
  | succ n ih =>
    intro k idx cur s hk hkn hi hF H hpc
    have hc : htHeight l - 1 ≤ climbN l := by interval_cases l <;> decide
    rw [climbM]
    refine (SimRun.bind_flat (turn_spec hl (by omega) hi (by omega) H hpc (slot_sib V hF (by omega) cur H.hb)) (m₂ := 93 * n) (fun t ans c ht _ => ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, -, -, q4, q5, q6⟩ := ht
    rw [if_neg (by omega)] at q6
    rw [show b + (k - sh - 1) + 1 = b + (k + 1 - sh - 1) by omega] at q2
    refine (ih (k + 1) (idx / 2) (merkleNodeOf ans) t (by omega) (by omega) (by omega) (hF.step q5 (by simp)) q2 q1).conseq le_rfl ?_
    rintro u r c' ⟨w1, w2, w3, w4, w5⟩ _
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at w2
    exact ⟨w1, w2, q4.trans w3 (fun _ h => h) (fun _ h => h), q5.trans w4, costMono (costAdd q6 w5) (by omega) (by omega)⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
