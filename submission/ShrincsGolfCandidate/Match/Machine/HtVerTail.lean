-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): `packedCode` words 75..82 hold the moved block
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): `packedWords` is `Pk.loopCode`; `packed_run` 93 steps / 115 cycles
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): the packed-key routine's dead words 8..16 hold the generator glue (0x20d4).
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): a jump re-encoded for the start-up code that moved down 6 words.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the packed-key routine's dead words 8..16 hold the start-up fold body and exit (`packedWords`).
-- Modified 2026-12-18 (Yukon, Q4 = P4 = W2a on PR 1018: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.HtVerClimb
import ShrincsGolfCandidate.Match.Machine.HtVerHead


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
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b154 := symRun { noAlias := true } (sl 139 6) (pcv 139) 60
shrincs_block b164 := symRun { noAlias := true } (sl 145 1) (pcv 145) 60
shrincs_block b165 := symRun { noAlias := true } (sl 146 3) (pcv 146) 60
shrincs_block b168 := symRun { noAlias := true } (sl 149 6) (pcv 149) 60
shrincs_block b211 := symRun { noAlias := true } (sl 192 1) (pcv 192) 60
shrincs_block b212 := symRun { noAlias := true } (sl 193 2) (pcv 193) 60
shrincs_block b218 := symRun { noAlias := true } (sl 199 4) (pcv 199) 60
shrincs_block bPair := symRun { noAlias := true } (sl 203 12) (pcv 203) 60
shrincs_block b236 := symRun { noAlias := true } (sl 215 2) (pcv 215) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

theorem codeAt_VF_leaf_pos : CodeAt verifyImage VF_PC_leaf_pos CODE_leaf_pos := by
  have link := CodeAt.sub codeAt_routines 89 7 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 89).take 7 = CODE_leaf_pos by decide +kernel] at link
  exact link

def pc_vf_root : Word := 0x1fd4#64
def pc_vf_packed : Word := 0x1fdc#64
def CODE_vf_root_p6e : List (BitVec 32) := [0x00300293#32, 0xc85414e3#32]

theorem codeAt_vf_root : CodeAt verifyImage pc_vf_root CODE_vf_root_p6e := by
  have link := CodeAt.sub codeAt_routines 959 2 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 959).take 2 = CODE_vf_root_p6e by decide +kernel] at link
  exact link

theorem codeAt_qcopy_ht : CodeAt verifyImage 0x10d8#64 Pk.qcopyCode := by
  have link := CodeAt.sub codeAt_routines 0 6 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 0).take 6 = Pk.qcopyCode by decide +kernel] at link
  simpa using link

/-- Yukon #8 (idea: RKursatV, submission 0ba8e4cd) + P6e (`qcopy`): 2-turn hash loop (`Pk.loopCode`, 69w) + moved `vend` + `handoffJ` (9w). -/
def packedWords := Pk.loopCode
def packedCode := packedWords ++ ([0xbd1ff06f#32] ++ [0x0054b023#32, 0x00848493#32, 0x16a49ee3#32, 0x25048513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32, 0xf48ff06f#32])

theorem codeAt_vf_packed : CodeAt verifyImage pc_vf_packed packedCode := by
  have link := CodeAt.sub codeAt_routines 961 78 (by rw [routineWords_length])
  rw [show (routineWords.drop 961).take 78 = packedCode by decide +kernel] at link
  exact link

def PackedSpec : Prop :=
  ∀ {im : Image} {base : Word}, CodeAt im base packedWords → CodeAt im 0x10d8#64 Pk.qcopyCode → base = 0x1fdc#64 →
    ∀ (s : MachineState) (p : Node × Node) (a : BitVec 256),
    s.pc = base → RootInput s p → nodeHiBit p.1 = 0 → nodeHiBit p.2 = 0 → HoutAt s a →
    s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2) →
    SimRun im s (Pk.repeats p a) 133 (fun t pk c =>
      t.pc = Pk.pc base 69 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Pk.Frame s t ∧ Cost c 155 2)

shrincs_block br0 := symRun ⟨true⟩ CODE_vf_root_p6e pc_vf_root 60
shrincs_block br74 := symRun ⟨true⟩ ((packedCode.drop 69).take 1) (Pk.pc pc_vf_packed 69) 60

theorem dispatch {s : MachineState} {l : Nat} (hpc : s.pc = pcv 192)
    (hx : s.getReg .x8 = BitVec.ofNat 64 l) (hl : l < 4) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (if l = 3 then pc_vf_packed else pcv 193) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := stp b211 (by decide) s hpc trivial
  have su := symRun_sound br0 codeAt_vf_root (b211.res.toState s) rfl trivial
  have ru : RegsPreserved [.x5] s (b211.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_,st.trans su,?_,ru.trans (SymState.regsPreserved (clob := [.x5]) rfl _ _)
    (fun _ x => x) (fun _ x => x),fun _ => rfl⟩
  change (if (s.getReg .x8 != 3#64) = true then pcv 193 else pc_vf_packed) = _
  simp only [bne_iff_ne, ne_eq, hx]
  have hne : BitVec.ofNat 64 l = 3#64 ↔ l = 3 := by
    clear * - hl; revert l; decide
  simp only [hne]
  split_ifs <;> rfl

section
variable (PK : PackedSpec)
include PK in
theorem packed_run {s : MachineState} (hp : s.pc = pcv 192) (hx : s.getReg .x8 = 3#64)
    (p : Node × Node) (a : BitVec 256) (hi : RootInput s p) (ho : HoutAt s a)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0)
    (hsum : s.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf p.1 p.2)) :
    SimRun verifyImage s (Pk.repeats p a) 137 (fun t pk c =>
      t.pc = pcv 217 ∧ PackedAt t pk ∧ Pk.Frame s t ∧ Cost c 159 2) := by
  obtain ⟨u,su,pu,ru,mu⟩ := dispatch (l := 3) hp hx (by decide)
  rw [if_pos rfl] at pu
  have code : CodeAt verifyImage pc_vf_packed packedWords :=
    CodeAt.sub codeAt_vf_packed 0 69 (by decide)
  have fu : Pk.Frame s u := ⟨ru.mono (by decide),fun a _ => mu a⟩
  have run := PK code codeAt_qcopy_ht rfl u p a pu (by simpa only [RootInput,mu] using hi) ha hb
    (fun i h => (mu _).trans (ho i h)) ((mu _).trans hsum)
  refine simPre su (SimRun.then_exists_steps (k := 1) run (Q := fun t pk c =>
    t.pc = pcv 217 ∧ PackedAt t pk ∧ Pk.Frame u t ∧ Cost c 156 2) ?_) ?_
  · rintro v pk c ⟨pv,_,key,fv,cv⟩ _
    have vt := symRun_sound br74 (CodeAt.sub codeAt_vf_packed 69 1 (by decide)) v pv trivial
    exact ⟨_,1,1,le_rfl,vt,rfl,key,fv.trans ⟨SymState.regsPreserved rfl v _,fun _ _ => rfl⟩,
      costAdd cv (costSteps _ _)⟩
  · rintro t pk c ⟨pt,key,ft,ct⟩
    exact ⟨pt,key,fu.trans ft,costAdd (costSteps _ _) ct⟩

end

theorem sp_eq (V : Env s0 gd p authTop) (a b : Nat) (ha : a < 160) (hb : b < 160) :
    (BitVec.ofNat 64 (spn s0 + a) = BitVec.ofNat 64 (spn s0 + b)) = (a = b) := by
  have h := V.spn_spec
  apply propext
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
  omega

theorem sp_valid (V : Env s0 gd p authTop) (a : Nat) (ha : a + 8 ≤ 160) (h8 : a % 8 = 0) : accessValid (BitVec.ofNat 64 (spn s0 + a)) 8 = true := by
  have h := V.spn_spec
  exact ofNat_valid (by omega) (by omega)

theorem sp_off (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

def MsgAt (s0 t : MachineState) (m : Node × Node) : Prop := NdA t (spn s0 + 104) m.1 ∧ NdA t (spn s0 + 128) m.2
def PtrAt (s0 t : MachineState) (P : Nat) : Prop := t.getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA P)


abbrev initClob : List Reg := [.x1, .x5, .x6, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25, .x26]

theorem climb_init (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l tree P : Nat} (hl : l < 4) (hR : LR s0 l tree (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 139) {nd : Node} (hmk : InMerkle nd) (hn : NodeRegs s .x10 .x11 .x12 nd) (hP : PtrAt s0 s P) :
    ∃ t n, n ≤ 23 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 157 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧
      Nd s0 l tree (gd.pos.leafAt l) P (shallow l (gd.pos.leafAt l)) (leafIdx l (gd.pos.leafAt l)) 0 nd t ∧ RegsPreserved initClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ initClob, r ∈ initClob := fun _ h => h
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have s1 := stp b154 (by decide) s hpc (by
    simp only [Result.obligs, b154.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, and_true]
    exact hval 0 (by decide))
  have p1 : (b154.res.toState s).pc = if l = 3 then pcv 146 else pcv 145 := by
    simp only [Result.toState, SymState.toState_pc, b154.res, E.eval, CmpOp.eval, hR.x8, eq3 l hl, decide_eq_true_eq]
  have r1 : RegsPreserved initClob s (b154.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b154.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have n1 : (b154.res.toState s).getReg .x20 = nodeLo0 nd := hn.1
  have n2 : (b154.res.toState s).getReg .x21 = nodeLo1 nd := hn.2.1
  have n3 : (b154.res.toState s).getReg .x22 = BitVec.ofNat 64 0 <<< 33 := rfl
  have x1 : (b154.res.toState s).getReg .x23 = BitVec.ofNat 64 (htHeight l) := by
    refine Eq.trans ?_ (hrow 0 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, hR.x9]
    exact congrArg s.getMem (BitVec.add_zero _).symm
  generalize b154.res.toState s = u at *
  obtain ⟨v, n, hn1, s2, p2, x2, rv, m2⟩ : ∃ v n, n ≤ 1 ∧ Steps verifyImage u n n v ∧ v.pc = pcv 146 ∧
      v.getReg .x23 = BitVec.ofNat 64 (climbN l) ∧ RegsPreserved [.x23] u v ∧ ∀ a, v.getMem a = u.getMem a := by
    by_cases h3 : l = 3
    · rw [if_pos h3] at p1
      subst h3
      exact ⟨u, 0, by decide, Steps.refl _, p1, x1, RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg h3] at p1
      refine ⟨_, _, by decide, stp b164 (by decide) u p1 (by simp [Result.obligs, b164.res, Oblig.all]), rfl, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
      simp only [Result.toState, SymState.toState_getReg, b164.res, RegFile.get, E.eval, BinOp.eval, x1]
      interval_cases l <;> first | rfl | omega
  have r2 : RegsPreserved initClob s v := r1.trans rv hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have v9 := (r2 .x9 (by decide)).trans hR.x9
  have s3 := stp b165 (by decide) v p2 (by
    simp only [Result.obligs, b165.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]
    exact hval 13 (by decide))
  have rw3 : RegsPreserved [.x1, .x10, .x11] v (b165.res.toState v) := SymState.regsPreserved rfl v _
  have m3 : ∀ a, (b165.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have a3 : (b165.res.toState v).getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) := (r2 .x19 (by decide)).trans hR.x19
  have b3 : (b165.res.toState v).getReg .x11 = BitVec.ofNat 64 (htDeep l) := by
    refine Eq.trans ?_ (hrow 13 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b165.res, RegFile.get, E.eval, BinOp.eval, v9, mv]
  have p3 : (b165.res.toState v).pc = VF_PC_leaf_pos := rfl
  have l3 : (b165.res.toState v).getReg .x1 = pcv 149 := rfl
  generalize b165.res.toState v = w at *
  obtain ⟨y, s4, y10, y11, yp, yr, ym⟩ := leafPos_spec codeAt_VF_leaf_pos w p3 l _ hl (leafAt_lt _ _ hl) a3 b3
  have ry : RegsPreserved [.x1, .x5, .x10, .x11] v y := rw3.trans yr (by decide) (by decide)
  have r4 : RegsPreserved initClob s y := r2.trans ry hid (by decide)
  have m4 : ∀ a, y.getMem a = s.getMem a := fun a => (ym a (by simp)).trans (m3 a)
  have y2 := (r4 .x2 (by decide)).trans hR.x2
  have s5 := stp b168 (by decide) y (by rw [yp, l3]; decide) (by
    simp only [Result.obligs, b168.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y2, and_true]
    exact (sp_off (s0 := s0) 152).symm ▸ sp_valid V 152 (by decide) (by decide))
  have r5 : RegsPreserved initClob s (b168.res.toState y) := r4.trans (SymState.regsPreserved (clob := initClob) rfl y _) hid hid
  refine ⟨_, _, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, rfl, rfl, ⟨hR.keep r5 (by decide), ?_, ?_, merkle_hiBit_zero hmk, ?_, ?_, ?_, y10, y11⟩,
    r5, fun a => (SymState.memEq_of_nil rfl y _ a).trans (m4 a)⟩
  · change 6 + n + 3 + 7 + 6 ≤ 23; omega
  · exact ((ry .x20 (by decide)).trans (rv .x20 (by decide))).trans n1
  · exact ((ry .x21 (by decide)).trans (rv .x21 (by decide))).trans n2
  · exact ((ry .x22 (by decide)).trans (rv .x22 (by decide))).trans n3
  · exact (ry .x23 (by decide)).trans x2
  · simp only [Result.toState, SymState.toState_getReg, b168.res, RegFile.get, E.eval, BinOp.eval, y2, m4]
    exact (congrArg s.getMem (sp_off 152)).trans hP


theorem sp_frame (V : Env s0 gd p authTop) {a : Word} {ws : SymMem} {u : MachineState} (ha : a.toNat < spn s0 + 104 ∨ spn s0 + 160 ≤ a.toNat)
    (h : ∀ kv ∈ ws, ∃ k, 104 ≤ k ∧ k < 160 ∧ kv.1.eval u = BitVec.ofNat 64 (spn s0 + k)) : memEval u ws a = u.getMem a := by
  apply memEval_eq_of_ne
  intro kv hkv e
  obtain ⟨k, h1, h2, h3⟩ := h kv hkv
  have hs := V.spn_spec
  rw [h3] at e
  rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha
  omega

abbrev nxClob : List Reg := [.x1, .x5, .x6, .x7, .x8, .x24, .x28, .x29, .x30, .x31]

theorem next_layer (V : Env s0 gd p authTop) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 192) (hP : P < 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hs : Sib s (mnodeA P) cur sib) :
    ∃ t n c, n ≤ 38 ∧ c ≤ 50 ∧ Steps verifyImage s n c t ∧ t.pc = pcv 16 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t (order idx cur sib) ∧ PtrAt s0 t (P + 1) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside [(spn s0 + 104, spn s0 + 160)] s t := by
  have hid : ∀ r ∈ nxClob, r ∈ nxClob := fun _ h => h
  obtain ⟨u,s1,p1,rz,m1⟩ := dispatch hpc H.lr.x8 (by omega)
  rw [if_neg (by omega)] at p1
  have r1 : RegsPreserved nxClob s u := rz.mono (by decide)
  have u24 : u.getReg .x24 = _ := (rz .x24 (by decide)).trans H.x24
  have u8 : u.getReg .x8 = _ := (rz .x8 (by decide)).trans H.lr.x8
  have e32 : BitVec.ofNat 64 (mnodeA P) + 32#64 = BitVec.ofNat 64 (mnodeA (P + 1)) := (bv_ofNat_add _ _).trans (congrArg _ (by unfold mnodeA; omega))
  have o152 := sp_off (s0 := s0) 152
  have vs := sp_valid V 152 (by decide) (by decide)
  simp only [Sib, if_neg (show mnodeA P ≠ mnodeA 36 by unfold mnodeA; omega)] at hs
  obtain ⟨g0, g8, gh⟩ := hs
  simp only [← m1] at g0 g8
  have valid (i : Nat) (hi : i % 8 = 0) (hi' : i ≤ 24) :
      accessValid (BitVec.ofNat 64 (mnodeA P) + BitVec.ofNat 64 i) 8 = true := by
    rw [bv_ofNat_add]
    exact ofNat_valid (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have j := stp b212 (by decide) u p1 trivial
  have k := jstep jHtSlot (by decide) (b212.res.toState u) rfl (by
    simp only [Result.obligs, jHtSlot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, Result.toState_getReg, b212.res, RegFile.get, u24]
    repeat' first | constructor | exact valid 0 (by decide) (by decide) | exact valid 8 (by decide) (by decide) |
      exact valid 16 (by decide) (by decide) | exact valid 24 (by decide) (by decide))
  let x := jHtSlot.res.toState (b212.res.toState u)
  have sx : Steps verifyImage s 20 32 x := (s1.trans j).trans k
  have px : x.pc = pcv 199 := by
    simp only [x, Result.toState_pc, jHtSlot.res, Result.toState_getReg, b212.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have rx : RegsPreserved nxClob s x :=
    (r1.trans (SymState.regsPreserved (clob := nxClob) rfl u _) hid hid).trans
      (SymState.regsPreserved (clob := nxClob) rfl _ _) hid hid
  have mx : ∀ a, x.getMem a = s.getMem a := m1
  have x6 : x.getReg .x6 = nodeLo0 sib := by
    refine Eq.trans ?_ g0
    simp only [x, Result.toState_getReg, jHtSlot.res, b212.res, RegFile.get, E.eval, BinOp.eval, u24,
      r1 .x20 (by decide), r1 .x21 (by decide), H.x20, H.x21, residue]
    rfl
  have x7 : x.getReg .x7 = nodeLo1 sib := by
    refine Eq.trans ?_ g8
    simp only [x, Result.toState_getReg, jHtSlot.res, b212.res, RegFile.get, E.eval, BinOp.eval, u24,
      r1 .x20 (by decide), r1 .x21 (by decide), H.x20, H.x21, residue]
    rfl
  have x24 : x.getReg .x24 = _ := u24
  have x8 : x.getReg .x8 = _ := u8
  clear_value x
  have x2 := (rx .x2 (by decide)).trans H.lr.x2
  have s2 := stp b218 (by decide) x px (by simp [Result.obligs, b218.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x2, o152, vs])
  have n29 : (b218.res.toState x).getReg .x29 = BitVec.ofNat 64 (idx % 2) := by
    simp only [Result.toState, SymState.toState_getReg, b218.res, RegFile.get, E.eval, BinOp.eval, rx .x25 (by decide), H.x25, and_one]
  have n6 : (b218.res.toState x).getReg .x6 = nodeLo0 sib := x6
  have n7 : (b218.res.toState x).getReg .x7 = nodeLo1 sib := x7
  have n28 : (b218.res.toState x).getReg .x28 = BitVec.ofNat 64 0 := rfl
  have r2 : RegsPreserved nxClob s (b218.res.toState x) := rx.trans (SymState.regsPreserved (clob := nxClob) rfl x _) hid hid
  have v152 : (b218.res.toState x).getMem (BitVec.ofNat 64 (spn s0 + 152)) = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getMem, b218.res, memEval, Addr.eval, E.eval, BinOp.eval, x2, x24, o152, e32, if_true]
  have m2 : MemEqOutside [(spn s0 + 104, spn s0 + 160)] s (b218.res.toState x) := fun a ha => by
    rw [← mx]
    refine sp_frame V (by simpa using ha) ?_
    simp only [b218.res, List.forall_mem_cons, Addr.eval, E.eval, x2, o152]
    exact ⟨⟨152, by decide, by decide, rfl⟩, by simp⟩
  have w8 : (b218.res.toState x).getReg .x8 = BitVec.ofNat 64 l := x8
  have v_pc : (b218.res.toState x).pc = pcv 203 := rfl
  generalize b218.res.toState x = v at *
  have c20 := (r2 .x20 (by decide)).trans H.x20
  have c21 := (r2 .x21 (by decide)).trans H.x21
  have c22 : v.getReg .x22 = BitVec.ofNat 64 0 := ((r2 .x22 (by decide)).trans H.x22).trans (by decide)
  have w2 := (r2 .x2 (by decide)).trans H.lr.x2
  have o104 := sp_off (s0 := s0) 104; have o112 := sp_off (s0 := s0) 112; have o120 := sp_off (s0 := s0) 120
  have o128 := sp_off (s0 := s0) 128; have o136 := sp_off (s0 := s0) 136; have o144 := sp_off (s0 := s0) 144
  have b_sp := V.spn_spec
  have h104e : BitVec.ofNat 64 (spn s0) + (0#64 <<< ((4#64).toNat % 64) + 0#64 <<< ((3#64).toNat % 64)) + 104#64 = BitVec.ofNat 64 (spn s0 + 104) := by simpa using o104
  have h112e : BitVec.ofNat 64 (spn s0) + (0#64 <<< ((4#64).toNat % 64) + 0#64 <<< ((3#64).toNat % 64)) + 112#64 = BitVec.ofNat 64 (spn s0 + 112) := by simpa using o112
  have h120e : BitVec.ofNat 64 (spn s0) + (0#64 <<< ((4#64).toNat % 64) + 0#64 <<< ((3#64).toNat % 64)) + 120#64 = BitVec.ofNat 64 (spn s0 + 120) := by simpa using o120
  have h128e : BitVec.ofNat 64 (spn s0) + 128#64 - (0#64 <<< ((4#64).toNat % 64) + 0#64 <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (spn s0 + 128) := by simpa using o128
  have h136e : BitVec.ofNat 64 (spn s0) + 128#64 - (0#64 <<< ((4#64).toNat % 64) + 0#64 <<< ((3#64).toNat % 64)) + 8#64 = BitVec.ofNat 64 (spn s0 + 136) := by rw [h128e, bv_ofNat_add]
  have h144e : BitVec.ofNat 64 (spn s0) + 128#64 - (0#64 <<< ((4#64).toNat % 64) + 0#64 <<< ((3#64).toNat % 64)) + 16#64 = BitVec.ofNat 64 (spn s0 + 144) := by rw [h128e, bv_ofNat_add]
  have sh24 : (1#64 <<< ((4#64).toNat % 64) + 1#64 <<< ((3#64).toNat % 64) : Word) = 24#64 := rfl
  have h104o : BitVec.ofNat 64 (spn s0) + (1#64 <<< ((4#64).toNat % 64) + 1#64 <<< ((3#64).toNat % 64)) + 104#64 = BitVec.ofNat 64 (spn s0 + 128) := by rw [sh24, bv_ofNat_add, bv_ofNat_add]
  have h112o : BitVec.ofNat 64 (spn s0) + (1#64 <<< ((4#64).toNat % 64) + 1#64 <<< ((3#64).toNat % 64)) + 112#64 = BitVec.ofNat 64 (spn s0 + 136) := by rw [sh24, bv_ofNat_add, bv_ofNat_add]
  have h120o : BitVec.ofNat 64 (spn s0) + (1#64 <<< ((4#64).toNat % 64) + 1#64 <<< ((3#64).toNat % 64)) + 120#64 = BitVec.ofNat 64 (spn s0 + 144) := by rw [sh24, bv_ofNat_add, bv_ofNat_add]
  have h128o : BitVec.ofNat 64 (spn s0) + 128#64 - (1#64 <<< ((4#64).toNat % 64) + 1#64 <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (spn s0 + 104) := by
    rw [sh24, o128]; exact bv_ofNat_sub (a := spn s0 + 128) (b := 24) (by omega) (by omega)
  have h136o : BitVec.ofNat 64 (spn s0) + 128#64 - (1#64 <<< ((4#64).toNat % 64) + 1#64 <<< ((3#64).toNat % 64)) + 8#64 = BitVec.ofNat 64 (spn s0 + 112) := by rw [h128o, bv_ofNat_add]
  have h144o : BitVec.ofNat 64 (spn s0) + 128#64 - (1#64 <<< ((4#64).toNat % 64) + 1#64 <<< ((3#64).toNat % 64)) + 16#64 = BitVec.ofNat 64 (spn s0 + 120) := by rw [h128o, bv_ofNat_add]
  have sh0 : (0#64 <<< ((4#64).toNat % 64) + 0#64 <<< ((3#64).toNat % 64) : Word) = 0#64 := rfl
  have a136e : BitVec.ofNat 64 (spn s0 + 128) + 8#64 = BitVec.ofNat 64 (spn s0 + 136) := bv_ofNat_add _ _
  have a144e : BitVec.ofNat 64 (spn s0 + 128) + 16#64 = BitVec.ofNat 64 (spn s0 + 144) := bv_ofNat_add _ _
  have a112o : BitVec.ofNat 64 (spn s0 + 104) + 8#64 = BitVec.ofNat 64 (spn s0 + 112) := bv_ofNat_add _ _
  have a120o : BitVec.ofNat 64 (spn s0 + 104) + 16#64 = BitVec.ofNat 64 (spn s0 + 120) := bv_ofNat_add _ _
  have s3 := stp bPair (by decide) v v_pc (by
    simp only [Result.obligs, bPair.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w2, n29, BitVec.add_zero]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · rw [h, show BitVec.ofNat 64 0 = 0#64 from rfl, h104e, h112e, h120e, h128e, a144e, a136e]
      exact ⟨sp_valid V 144 (by decide) (by decide), sp_valid V 136 (by decide) (by decide), sp_valid V 128 (by decide) (by decide),
        sp_valid V 120 (by decide) (by decide), sp_valid V 112 (by decide) (by decide), sp_valid V 104 (by decide) (by decide)⟩
    · rw [h, show BitVec.ofNat 64 1 = 1#64 from rfl, h104o, h112o, h120o, h128o, a120o, a112o]
      exact ⟨sp_valid V 120 (by decide) (by decide), sp_valid V 112 (by decide) (by decide), sp_valid V 104 (by decide) (by decide),
        sp_valid V 144 (by decide) (by decide), sp_valid V 136 (by decide) (by decide), sp_valid V 128 (by decide) (by decide)⟩)
  have r3 : RegsPreserved [.x29, .x30, .x31] v (bPair.res.toState v) := SymState.regsPreserved rfl v _
  have y_pc : (bPair.res.toState v).pc = pcv 215 := rfl
  have q3 : MsgAt s0 (bPair.res.toState v) (order idx cur sib) := by
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · rw [order, if_pos h]
      simp only [MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, bPair.res, memEval, Addr.eval, E.eval, BinOp.eval, w2, n29, h, show BitVec.ofNat 64 0 = 0#64 from rfl,
        h104e, h112e, h120e, h128e, a144e, a136e, BitVec.add_zero, Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, n28, H.hb, gh, and_self]
    · rw [order, if_neg (show ¬ idx % 2 = 0 by omega)]
      simp only [MsgAt, NdA, Nat.add_assoc, Result.toState, SymState.toState_getMem, bPair.res, memEval, Addr.eval, E.eval, BinOp.eval, w2, n29, h, show BitVec.ofNat 64 1 = 1#64 from rfl,
        h104o, h112o, h120o, h128o, a120o, a112o, BitVec.add_zero, Nat.reduceAdd, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, c20, c21, c22, n6, n7, n28, H.hb, gh, and_self]
  have t3 : PtrAt s0 (bPair.res.toState v) (P + 1) := by
    rw [PtrAt, ← v152]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · simp only [Result.toState, SymState.toState_getMem, bPair.res, memEval, Addr.eval, E.eval, BinOp.eval, w2, n29, h, show BitVec.ofNat 64 0 = 0#64 from rfl,
        h104e, h112e, h120e, h128e, a144e, a136e, BitVec.add_zero, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
    · simp only [Result.toState, SymState.toState_getMem, bPair.res, memEval, Addr.eval, E.eval, BinOp.eval, w2, n29, h, show BitVec.ofNat 64 1 = 1#64 from rfl,
        h104o, h112o, h120o, h128o, a120o, a112o, BitVec.add_zero, sp_eq V, Nat.reduceLT, Nat.reduceEqDiff, if_false]
  have m3 : MemEqOutside [(spn s0 + 104, spn s0 + 160)] v (bPair.res.toState v) := fun a ha => by
    refine sp_frame V (by simpa using ha) ?_
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · simp only [bPair.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro kv (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [Addr.eval, E.eval, BinOp.eval, w2, n29, h, show BitVec.ofNat 64 0 = 0#64 from rfl,
          h104e, h112e, h120e, h128e, a144e, a136e, BitVec.add_zero]
      exacts [⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩,
        ⟨120, by decide, by decide, rfl⟩, ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩]
    · simp only [bPair.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro kv (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [Addr.eval, E.eval, BinOp.eval, w2, n29, h, show BitVec.ofNat 64 1 = 1#64 from rfl,
          h104o, h112o, h120o, h128o, a120o, a112o, BitVec.add_zero]
      exacts [⟨120, by decide, by decide, rfl⟩, ⟨112, by decide, by decide, rfl⟩, ⟨104, by decide, by decide, rfl⟩,
        ⟨144, by decide, by decide, rfl⟩, ⟨136, by decide, by decide, rfl⟩, ⟨128, by decide, by decide, rfl⟩]
  have y8 : (bPair.res.toState v).getReg .x8 = BitVec.ofNat 64 l := (r3 .x8 (by decide)).trans w8
  generalize bPair.res.toState v = y at s3 r3 y_pc q3 t3 m3 y8
  have s4 := stp b236 (by decide) y y_pc (by simp [Result.obligs, b236.res, Oblig.all])
  have m4 : ∀ a, (b236.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
  refine ⟨_, _, _, ?_, ?_, ((sx.trans s2).trans s3).trans s4, rfl, ?_, ?_, (m4 _).trans t3, ?_, fun a ha => (m4 a).trans ((m3 a ha).trans (m2 a ha))⟩
  · change 20 + 4 + 12 + 2 ≤ 38; omega
  · change 32 + 4 + 12 + 2 ≤ 50; omega
  · simp only [Result.toState, SymState.toState_getReg, b236.res, RegFile.get, E.eval, BinOp.eval, y8]
    exact bv_ofNat_add _ _
  · simpa only [MsgAt, NdA, m4] using q3
  · exact (r2.trans (r3.mono (by decide)) hid hid).trans (SymState.regsPreserved (clob := nxClob) rfl y _) hid hid


def tailM (q : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) (auth0 : Node) (l : Nat) (leaf : Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) := do
  let tree := htTree l q.nat
  let lf := q.leafAt l
  let s := shallow l lf
  let i := leafIdx l lf
  let o := order i leaf auth0
  let ans ← hQuery (wireHN l tree (i / 2) s 0 o.1 o.2)
  let n := pathLen l lf - 2
  let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt q sg (laySlot q l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
  let t := order (i / 2 ^ (n + 1)) nd (if l = 3 then topJoin pkSum authTop nd else sibAt q sg (laySlot q l + n) nd)
  if l = 3 then do
    let pk ← pkChainM t
    pure (some ((0, 0), pk))
  else pure (some (t, 0))

def Done (q : HTPos) (s0 t : MachineState) (l : Nat) (r : (Node × Node) × PublicKey) : Prop :=
  (l < 3 ∧ t.pc = pcv 16 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt s0 t r.1 ∧ PtrAt s0 t (laySlot q (l + 1))) ∨
    (l = 3 ∧ t.pc = pcv 217 ∧ PackedAt t r.2)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

theorem top_idx (lf : Nat) (h : lf < htN 3) : leafIdx 3 lf / 2 ^ (pathLen 3 lf - 2 + 1) / 2 = 0 := by
  unfold leafIdx pathLen shallow
  simp only [htN, htDeep, htHeight] at *
  split_ifs <;> norm_num <;> omega

abbrev tlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (spn s0 + 104, spn s0 + 160)]

def tailK (l : Nat) : Nat := if l = 3 then 1078 else if l = 1 then 962 else 863

section
variable (PK : PackedSpec)
include PK

theorem tail_spec (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 139) {la : Node} (hmk : InMerkle la) {auth0 : Node} (hn : NodeRegs s .x10 .x11 .x12 la) (h0 : A0 s auth0) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (tailM gd.pos p (keyResidue s0) authTop auth0 l la) 1090 (fun t o c => ∃ r, o = some r ∧ Done gd.pos s0 t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside (tlRng s0) s t ∧ Cost c (tailK l) (9 + if l = 3 then 2 else 0)) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hlf := leafAt_lt gd.pos l hl
  have hs1 := shallow_le l _ hl hlf
  have hslot := lay_slots gd.pos l hl
  have hH : htHeight l = 9 + (if l = 1 then 1 else 0) := by interval_cases l <;> rfl
  have hc : climbN l = if l = 3 then 9 else htHeight l - 1 := rfl
  have hi := leafIdx_lt _ _ hl hlf
  have hpl : pathLen l (gd.pos.leafAt l) = htHeight l - shallow l (gd.pos.leafAt l) := rfl
  have hnc : 0 < 128 := by decide
  obtain ⟨u, n0, hn0, s1, up, u5, H, ur, um⟩ := climb_init V hF hl hR hpc hmk hn hP
  have hSib : Sib u 0x1360 la auth0 := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h0
    simp only [Sib, if_neg (show 0x1360 ≠ mnodeA 36 by decide), um]
    have zero : residue (nodeLo0 la) (nodeLo1 la) (s.getMem 0x1370#64) (s.getMem 0x1378#64) = 0#64 := by
      rw [a3, a4, residue]
      simp [rv64_remu, BitVec.umod_def, Nat.mod_one]
    change s.getMem 0x1360#64 + residue _ _ (s.getMem 0x1370#64) (s.getMem 0x1378#64) = _ ∧
      s.getMem 0x1368#64 + _ = _ ∧ _
    simp only [show BitVec.ofNat 64 0x1360 + 16#64 = 0x1370#64 from rfl,
      show BitVec.ofNat 64 0x1360 + 24#64 = 0x1378#64 from rfl, zero, BitVec.add_zero,
      BitVec.ult, BitVec.toNat_zero, Nat.not_lt_zero, decide_false, Bool.false_eq_true, if_false]
    exact ⟨a1,a2,a5⟩
  have hfirst := simPre s1 (body_spec hl (by split_ifs at hH hc <;> omega) hi hnc H up u5 (by decide) (by decide) hSib)
    (Q := fun t ans c => t.pc = atPc l (shallow l (gd.pos.leafAt l) + 1) ∧ Nd s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) (laySlot gd.pos l) (shallow l (gd.pos.leafAt l) + 1)
      (leafIdx l (gd.pos.leafAt l) / 2) 0 (merkleNodeOf ans) t ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 120 1)
    (fun t ans c h => by
      obtain ⟨q1, q2, -, -, q4, q5, q6⟩ := h
      rw [if_neg (by decide)] at q6
      exact ⟨q1, q2, (ur.mono (by decide)).trans (q4.mono (c₂ := allClob) (by decide)) hid hid, fun a ha => (q5 a ha).trans (um a), costMono (costAdd (costSteps _ _) q6) (by omega) (by decide)⟩)
  unfold tailM
  simp only
  generalize hsh : shallow l (gd.pos.leafAt l) = sh at *
  generalize hix : leafIdx l (gd.pos.leafAt l) = ix at *
  generalize hm : pathLen l (gd.pos.leafAt l) - 2 = m at *
  have h15 : l % 2 ≤ 1 := by omega
  have hm8 : m ≤ 8 ∧ sh + 1 + m = htHeight l - 1 := by split_ifs at hH <;> omega
  refine (SimRun.bind_flat hfirst (m₂ := 93 * m + 230) (fun t ans c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have hloop := climb_loop V (tree := htTree l gd.pos.nat) (lf := gd.pos.leafAt l) (b := laySlot gd.pos l) (sh := sh) hl (by split_ifs at hslot <;> omega) m (sh + 1) (ix / 2) (merkleNodeOf ans) t le_rfl
    hm8.2 (by omega) (hF.step t4 (by simp)) (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact t2) t1
  refine SimRun.bind_flat hloop (m₂ := 230) (fun v nd c' hv _ => ?_)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv
  rw [show htHeight l - 1 - sh - 1 = m by omega, Nat.div_div_eq_div_mul, ← pow_succ'] at v2
  have rv : RegsPreserved allClob s v := t3.trans (v3.mono (c₂ := allClob) (by decide)) hid hid
  have mv : MemEqOutside [(0x1000, 0x1060)] s v := t4.trans v4
  have hFv : Fr s0 v := hF.step mv (by simp)
  by_cases h3 : l = 3
  · subst h3
    simp only [if_true] at hslot ⊢
    rw [hslot] at v2
    have hk : htHeight 3 - 1 = 8 := rfl
    rw [hk] at v1 v2
    have hz : ix / 2 ^ (m + 1) / 2 = 0 := by rw [← hix, ← hm]; exact top_idx _ hlf
    have hq := turn_spec (by decide) (by decide) (lt_of_le_of_lt (Nat.div_le_self _ _) hi) le_rfl v2 v1 (top_sib V hFv nd v2.hb)
    rw [hz, show htTree 3 gd.pos.nat = 0 from Nat.div_eq_of_lt (posNat_lt gd.pos)] at hq
    unfold pkChainM
    rw [bind_assoc]
    refine SimRun.bind_flat hq (m₂ := 137) ?_
    rintro w raw c2 ⟨w1,w2,w3,inp,w4,w5,w6⟩ _
    rw [if_pos rfl] at w6
    let pair := order (ix / 2 ^ (m+1)) nd (topJoin (keyResidue s0) authTop nd)
    have high : nodeHiBit pair.1 = 0 ∧ nodeHiBit pair.2 = 0 := by
      have htop := merkle_hiBit_zero (topJoinR5_toNat (cur := nd) (pkSum := keyResidue s0) V.topOk).2
      unfold pair order
      split_ifs
      · exact ⟨v2.hb,htop⟩
      · exact ⟨htop,v2.hb⟩
    have sum : pkSumOf pair.1 pair.2 = keyResidue s0 := by
      have ek := (pkSumOf_topJoinR5 (pkSum := keyResidue s0) (cur := nd) V.topOk).trans (Nat.mod_eq_of_lt (key_lt V))
      unfold pair order
      split_ifs
      · exact ek
      · simp only [pkSumOf] at ek ⊢
        rw [Nat.add_comm]
        exact ek
    have load : w.getMem 0x3530#64 = BitVec.ofNat 64 (pkSumOf pair.1 pair.2) := by
      rw [sum, keyResidue, BitVec.ofNat_toNat]
      exact V.get (hFv.step w5 (by simp)) 0x3530 (by unfold Saf; decide)
    have pr := packed_run PK w1 w2.lr.x8 pair raw inp w3 high.1 high.2 load
    refine SimRun.bind_flat pr (m₂ := 0) ?_
    rintro y pk c3 ⟨py,key,fy,cy⟩ _
    refine simPure _ (Steps.refl y) ⟨_, rfl, Or.inr ⟨rfl, py, key⟩,
      (rv.trans (w4.mono (c₂ := allClob) (by decide)) hid hid).trans fy.1 hid hid,
      fun a ha => ((mv.trans w5).trans fy.2) a fun r hr => ha r (by simp at hr; simp [hr]),
      costMono (costAdd t5 (costAdd v5 (costAdd w6 (costAdd cy (costSteps 0 0)))))
        (by have e : tailK 3 = 1078 := rfl
            omega) (by omega)⟩
  · simp only [if_neg h3] at hslot ⊢
    rw [atPc, if_neg (by rw [hc, if_neg h3]; omega)] at v1
    obtain ⟨w, k, cyc, hk, hcy, s2, w1, w2, w3, w4, w5, w6⟩ := next_layer V (by omega) v1 hslot.1 v2 (slot_sib V hFv hslot.1 nd v2.hb)
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, w1, w2, w3, by rw [hslot.2]; exact w4⟩, rv.trans (w5.mono (c₂ := allClob) (by decide)) hid hid,
      fun a ha => (w6 a fun r hr => ha r (by simp at hr; simp [hr])).trans (mv a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costSteps _ _)))
        (by have e : tailK l = 863 + 99 * (htHeight l - 9) := by
              unfold tailK; rw [hH, if_neg h3]; split_ifs <;> omega
            omega) (by omega)⟩).conseq (by omega) (fun _ _ _ h _ => h)

end
end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer
