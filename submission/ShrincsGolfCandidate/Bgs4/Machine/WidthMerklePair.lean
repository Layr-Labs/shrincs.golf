import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorInstances
import ShrincsGolfCandidate.Bgs4.Machine.SignProof
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftMirror
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthMerklePair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private nodeLo0_ansNode nodeLo1_ansNode pack_wireBgsMerkle_w0 sgBlkUPairPost sgBlkUPairPre sgIndepUPairPost sgIndepUPairPre sgPresUPairPost sgPresUPairPre uPairClob uPairMem uPair_accessValid from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable [g : WidthLift.Gate WidthHooks.signMirror 0x1264#64]
include g
theorem run (pos h half : Nat)
    (hpos : pos < 2 ^ 37) (hh : h < 6) (hhalf : 1 ≤ half ∧ half ≤ 32) :
    ∀ (rem gp : Nat) (rest acc : List Node) (s : MachineState),
      1 ≤ rem → gp + rem = half → (hacc : acc.length = gp) → rest.length = 2 * rem →
      s.pc = SG_PC_sign_u_pair →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x9 = BitVec.ofNat 64 half →
      s.getReg .x18 = ADDR_RNEXT →
      s.getReg .x3 = BitVec.ofNat 64 gp →
      (∀ k (hk : k < gp),
        let nd := acc.reverse[k]'(by simp [hacc, hk])
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd)) →
      (∀ j (hj : j < rest.length),
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp + j))) = nodeLo0 rest[j] ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp + j) + 8)) = nodeLo1 rest[j] ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp + j) + 16)) = BitVec.ofNat 64 (nodeHiBit rest[j])) →
      WidthLift.Run WidthImages.signImage s (bgsMerklePairM pos h gp rest acc) (45 * rem)
        (fun t nxt cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 167) ∧
          nxt.length = half ∧
          RootBufAt ADDR_RNEXT nxt t ∧
          RegsPreserved uPairClob s t ∧
          MemEqOutside uPairMem s t ∧
          cost.steps = 45 * rem ∧
          cost.cycles = (44 + ORACLE_QUERY_RISCV_CYCLES) * rem) := by
  have hsubPre : CodeAt WidthImages.signImage SG_PC_sign_u_pair sgBlkUPairPre := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubPost : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 154)) sgBlkUPairPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hecall : signTopCode[153]? = some 0x00000073#32 := rfl
  have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro gp rest acc s _ hgpr hacc hrest hpc hx4 hx8 hx9 hx18 hx3 hdone hrem
    cases rest with
    | nil => simp at hrest
    | cons a rest1 =>
      cases rest1 with
      | nil => simp at hrest; omega
      | cons b rest' =>
        have hgp_lt : gp < half := by omega
        have hbase_read : ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) =
            ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp)) := by
          rw [bv_ofNat_shl]; congr 2; omega
        have hbase_off : ∀ c : Nat, (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6)) + BitVec.ofNat 64 c =
            ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp) + c) := fun c => by
          rw [hbase_read, BitVec.add_assoc, bv_ofNat_add]
        have hoblPre : sgSymUPairPre.res.obligs s := by
          have h0 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6)) 8 = true := by
            rw [hbase_read]; exact uPair_accessValid (32 * (2 * gp)) (by omega) (by omega)
          have h8 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 8#64) 8 = true := by
            rw [hbase_off 8]; exact uPair_accessValid _ (by omega) (by omega)
          have h16 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 16#64) 8 = true := by
            rw [hbase_off 16]; exact uPair_accessValid _ (by omega) (by omega)
          have h32 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 32#64) 8 = true := by
            rw [hbase_off 32]; exact uPair_accessValid _ (by omega) (by omega)
          have h40 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 40#64) 8 = true := by
            rw [hbase_off 40]; exact uPair_accessValid _ (by omega) (by omega)
          have h48 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 48#64) 8 = true := by
            rw [hbase_off 48]; exact uPair_accessValid _ (by omega) (by omega)
          simp only [Result.obligs, sgSymUPairPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hx18, hx3, hsh6, BitVec.add_zero, h0, h8, h16, h32, h40, h48]
          decide
        have hstPre : Steps WidthImages.signImage s 31 31 _ :=
          symRun_reloc sgSymUPairPre sgIndepUPairPre hsubPre s hpc hoblPre
        set s1 := sgSymUPairPre.res.st.toState s
          (sgSymUPairPre.res.pc.eval s + (SG_PC_sign_u_pair - 0x1000#64))
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 153) := by
          simp only [s1, SymState.toState_pc, sgSymUPairPre.res, E.eval]
          exact bv_reloc_pc0 SG_PC_sign_u_pair 0x7c#64
        have hregs1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s1 :=
          SymState.regsPreserved sgPresUPairPre s _
        have hmem1 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
          intro addr ha
          have h0 := ha (0x1000, 0x1040) (by simp)
          have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64, 0x1030#64, 0x1038#64] : List Word),
              addr ≠ k := by
            intro k hk heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at h0; simp at h0)
          simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval,
            hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
            hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
            hne 0x1030#64 (by simp), hne 0x1038#64 (by simp), ↓reduceIte]
        have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval]
        have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval, ADDR_HBUF]
        have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval]
        have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval, ADDR_HOUT]
        have hvalid : hashArgumentsValid s1 = true :=
          hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12
            le_rfl (by decide) (by decide) (by decide) (by decide)
        have ha_mem := hrem 0 (by simp)
        have hb_mem := hrem 1 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at ha_mem hb_mem
        have hquery : hashInput s1 = wireBgsMerkle pos 0 h gp a b := by
          rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
          unfold wireBgsMerkle wireCircuit
          apply mkQuery_congr; intro j hj
          have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hx8, hsh6, hsh16, hsh28, hsh40, hsh41, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide,
              BitVec.reduceEq]
            rw [hbase_off 16, hbase_off 48, ha_mem.2.2,
                show 32 * (2 * gp) + 48 = 32 * (2 * gp + 1) + 16 by omega, hb_mem.2.2]
            exact pack_wireBgsMerkle_w0 h gp a b hh (by omega)
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval,
              ADDR_HBUF, hx4, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide, BitVec.reduceEq]
            unfold bgsWord1; rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 40)]; simp
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_read]; exact ha_mem.1
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 8]; exact ha_mem.2.1
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 32, show 32 * (2 * gp) + 32 = 32 * (2 * gp + 1) by omega]; exact hb_mem.1
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 40, show 32 * (2 * gp) + 40 = 32 * (2 * gp + 1) + 8 by omega]; exact hb_mem.2.1
          · simp [s1, sgSymUPairPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
          · simp [s1, sgSymUPairPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
        have hPreHash := WidthLift.Run.steps_then hstPre (WidthLift.Gate.exec (old:=WidthHooks.signMirror) (pc:=0x1264#64) s1 _ hpc1 hs1_x5 hvalid hquery)
        unfold bgsMerklePairM
        refine (WidthLift.Run.bind hPreHash (m₂ := 13 + 45 * rem')
          (P₂ := fun _ _ _ (t : MachineState) (nxt : List Node) (c : ExecCost) =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 167) ∧
            nxt.length = half ∧
            RootBufAt ADDR_RNEXT nxt t ∧
            RegsPreserved uPairClob s t ∧
            MemEqOutside uPairMem s t ∧
            c.steps = 13 + 45 * rem' ∧
            c.cycles = 13 + (44 + ORACLE_QUERY_RISCV_CYCLES) * rem')
          (fun sH ans c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
            subst hsH
            have hpcH : (writeHash s1 ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 154) := by
              rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
            have hwOut := writeHash_getMem_words s1 ans
            rw [hs1_x12] at hwOut
            have hsH_x18 : (writeHash s1 ans).getReg .x18 = ADDR_RNEXT := by
              rw [writeHash_getReg, hregs1 .x18 (by decide), hx18]
            have hsH_x3 : (writeHash s1 ans).getReg .x3 = BitVec.ofNat 64 gp := by
              rw [writeHash_getReg, hregs1 .x3 (by decide), hx3]
            have hsH_x9 : (writeHash s1 ans).getReg .x9 = BitVec.ofNat 64 half := by
              rw [writeHash_getReg, hregs1 .x9 (by decide), hx9]
            have hwr_base : ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5) =
                ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) := by
              rw [bv_ofNat_shl]; congr 2; omega
            have hwr_off : ∀ c : Nat, (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5)) + BitVec.ofNat 64 c =
                ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + c) := fun c => by
              rw [hwr_base, BitVec.add_assoc, bv_ofNat_add]
            have hoblPost : sgSymUPairPost.res.obligs (writeHash s1 ans) := by
              have hv0 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5)) 8 = true := by
                rw [hwr_base]; exact uPair_accessValid _ (by omega) (by omega)
              have hv8 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5) + 8#64) 8 = true := by
                rw [hwr_off 8]; exact uPair_accessValid _ (by omega) (by omega)
              have hv16 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5) + 16#64) 8 = true := by
                rw [hwr_off 16]; exact uPair_accessValid _ (by omega) (by omega)
              simp only [Result.obligs, sgSymUPairPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hv0, hv8, hv16]
              decide
            have hstPost : Steps WidthImages.signImage (writeHash s1 ans) 13 13 _ :=
              symRun_reloc sgSymUPairPost sgIndepUPairPost hsubPost (writeHash s1 ans) hpcH hoblPost
            set s2 := sgSymUPairPost.res.st.toState (writeHash s1 ans)
              (sgSymUPairPost.res.pc.eval (writeHash s1 ans) + (0x1000#64 + BitVec.ofNat 64 (4 * 154) - 0x1000#64))
            have hregsPost : RegsPreserved [.x3, .x5, .x6, .x14, .x15, .x16] (writeHash s1 ans) s2 :=
              SymState.regsPreserved sgPresUPairPost _ _
            have hregs_s_s2 : RegsPreserved uPairClob s s2 :=
              (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans
                hregsPost (by decide) (by decide)
            have hmemPost_ne : ∀ addr : Word,
                addr ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) →
                addr ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8) →
                addr ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16) →
                s2.getMem addr = (writeHash s1 ans).getMem addr := fun addr h0 h8 h16 => by
              simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                h0, h8, h16, ↓reduceIte]
            have hmem_s_s2 : MemEqOutside uPairMem s s2 := by
              intro addr ha
              have h0 := ha (0x1000, 0x1040) (by simp [uPairMem])
              have h1 := ha (0x1200, 0x1220) (by simp [uPairMem])
              have h2 := ha (0x1800, 0x2000) (by simp [uPairMem])
              have hne_wr : ∀ off : Nat, off < 0x800 → addr ≠ ADDR_RNEXT + BitVec.ofNat 64 off := fun off hoff heq => by
                rw [heq, show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega)] at h2; omega
              rw [hmemPost_ne addr (hne_wr _ (by omega)) (hne_wr _ (by omega)) (hne_wr _ (by omega)),
                  writeHash_getMem_ne s1 ans addr
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
                  hmem1 addr (fun r hr => by simp at hr; subst hr; exact h0)]
            have hmem_rnext_ne : ∀ off : Nat, off < 0x800 →
                off ≠ 32 * gp → off ≠ 32 * gp + 8 → off ≠ 32 * gp + 16 →
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) = s.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) := by
              intro off hoff h0 h8 h16
              have hne : ∀ c : Nat, c < 0x800 → off ≠ c →
                  ADDR_RNEXT + BitVec.ofNat 64 off ≠ ADDR_RNEXT + BitVec.ofNat 64 c := fun c hc hnc heq => by
                have := congrArg BitVec.toNat heq
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              rw [hmemPost_ne _ (hne _ (by omega) h0) (hne _ (by omega) h8) (hne _ (by omega) h16),
                  writeHash_getMem_ne s1 ans _
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega),
                  hmem1 _ (fun r hr => by
                    simp at hr; subst hr; right
                    rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                        bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have hwr_eq :
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * gp)) = nodeLo0 (ansNode ans) ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8)) = nodeLo1 (ansNode ans) ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16)) = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) := by
              have hne08 : ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8) := by
                intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              have hne016 : ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16) := by
                intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              have hne816 : ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8) ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16) := by
                intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              refine ⟨?_, ?_, ?_⟩
              · simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                  show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                  show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                  hne08, hne016, ↓reduceIte, show (0x1200#64 : Word) = ADDR_HOUT from rfl]
                rw [hwOut.1, nodeLo0_ansNode]
              · simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                  show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                  show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                  hne816, ↓reduceIte, show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl]
                rw [hwOut.2.1, nodeLo1_ansNode]
              · simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                  show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                  show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                  ↓reduceIte, show (0x1210#64 : Word) = ADDR_HOUT + 16#64 from rfl]
                rw [hwOut.2.2.1, nodeHiBit_eq_and1]
            have hdone2 : ∀ k (hk : k < gp + 1),
                let nd := (ansNode ans :: acc).reverse[k]'(by simp [hacc, hk])
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd) := by
              intro k hk
              by_cases hkl : k < gp
              · have hget : (ansNode ans :: acc).reverse[k]'(by simp [hacc, hk]) =
                    acc.reverse[k]'(by simp [hacc, hkl]) := by
                  simp only [List.reverse_cons]
                  exact List.getElem_append_left (by simp [hacc, hkl])
                dsimp only; rw [hget]
                have hd := hdone k hkl
                exact ⟨(hmem_rnext_ne _ (by omega) (by omega) (by omega) (by omega)).trans hd.1,
                       (hmem_rnext_ne _ (by omega) (by omega) (by omega) (by omega)).trans hd.2.1,
                       (hmem_rnext_ne _ (by omega) (by omega) (by omega) (by omega)).trans hd.2.2⟩
              · have hkeq : k = gp := by omega
                subst hkeq
                have hget : (ansNode ans :: acc).reverse[k]'(by simp [hacc]) = ansNode ans := by
                  simp only [List.reverse_cons]
                  rw [List.getElem_append_right (by simp [hacc])]; simp [hacc]
                dsimp only; rw [hget]; exact hwr_eq
            have hslt : BitVec.slt (BitVec.ofNat 64 gp + 1#64) (BitVec.ofNat 64 half) =
                decide (gp + 1 < half) := by
              rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
              exact bv_ofNat_slt (by omega) (by omega)
            cases rem' with
            | zero =>
              have hrest_nil : rest' = [] := by
                cases rest' with | nil => rfl | cons _ _ => simp at hrest
              subst hrest_nil
              have hge : ¬ (gp + 1 < half) := by omega
              have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 167) := by
                simp only [s2, SymState.toState_pc, sgSymUPairPost.res, E.eval, CmpOp.eval, BinOp.eval,
                  hsH_x3, hsH_x9, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 154)) 0x34#64
              unfold bgsMerklePairM
              refine (WidthLift.Run.of_steps_val (ansNode ans :: acc).reverse hstPost).conseq (by omega) ?_
              rintro t nxt c ⟨rfl, rfl, rfl⟩ _
              refine ⟨hpc2, by simp [hacc]; omega, ⟨by simp [hacc]; omega, fun i hi => ?_⟩,
                hregs_s_s2, hmem_s_s2, by simp, by simp⟩
              simpa using hdone2 i (by simp [hacc] at hi; omega)
            | succ rem'' =>
              have hlt : gp + 1 < half := by omega
              have hpc2 : s2.pc = SG_PC_sign_u_pair := by
                simp only [s2, SymState.toState_pc, sgSymUPairPost.res, E.eval, CmpOp.eval, BinOp.eval,
                  hsH_x3, hsH_x9, hslt, hlt, decide_true, ↓reduceIte]
                decide
              have hrec := ih (gp + 1) rest' (ansNode ans :: acc) s2
                (by omega) (by omega) (by simp [hacc]) (by simp at hrest; omega) hpc2
                (by rw [hregs_s_s2 .x4 (by decide), hx4])
                (by rw [hregs_s_s2 .x8 (by decide), hx8])
                (by rw [hregs_s_s2 .x9 (by decide), hx9])
                (by rw [hregs_s_s2 .x18 (by decide), hx18])
                (by simp only [s2, SymState.toState_getReg, sgSymUPairPost.res, RegFile.get, E.eval, BinOp.eval,
                      hsH_x3, show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add])
                hdone2
                (fun j hj => by
                  have hprev := hrem (j + 2) (by simp; exact hj)
                  simp only [List.getElem_cons_succ] at hprev
                  rw [show 2 * (gp + 1) + j = 2 * gp + (j + 2) by omega]
                  exact ⟨(hmem_rnext_ne _ (by simp at hrest; omega) (by omega) (by omega) (by omega)).trans hprev.1,
                         (hmem_rnext_ne _ (by simp at hrest; omega) (by omega) (by omega) (by omega)).trans hprev.2.1,
                         (hmem_rnext_ne _ (by simp at hrest; omega) (by omega) (by omega) (by omega)).trans hprev.2.2⟩)
              refine (WidthLift.Run.steps_then hstPost hrec).conseq (by omega) ?_
              rintro t nxt c ⟨c', ⟨htpc, htlen, hbuf, hregs', hmem', hst', hcy'⟩, _, rfl⟩ _
              exact ⟨htpc, htlen, hbuf,
                hregs_s_s2.trans hregs' (fun _ h => h) (fun _ h => h),
                hmem_s_s2.trans hmem',
                by simp [WidthLift.plain,ExecCost.add, hst'],
                by simp [WidthLift.plain,ExecCost.add, hcy']⟩)).conseq (by omega) ?_
        rintro t nxt cost ⟨sH, ans, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
          ⟨htpc, htlen, hbuf, hregs, hmem, hst2, hcy2⟩, _, rfl⟩ _
        refine ⟨htpc, htlen, hbuf, hregs, hmem, ?_, ?_⟩
        · simp only [WidthLift.plain,ExecCost.add, hst2]; omega
        · simp only [WidthLift.plain,ExecCost.add, hcy2, blocks_wireBgsMerkle, ORACLE_QUERY_RISCV_CYCLES, Nat.one_mul]; omega


#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthMerklePair
