import ShrincsGolfCandidate.S2795.Machine.FtsVerRound

/-! # `bgs_verify`: the tree over the round-0 owners, entry and return -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

shrincs_block e1 := symRun {} (cut 159 7) 0x1e5c#64 40
shrincs_block e2a := symRun {} (cut 166 1) 0x1e78#64 10
shrincs_block e2b := symRun {} (cut 167 3) 0x1e7c#64 10
shrincs_block fpBr := symRun {} (CODE_vf_bgs_fpath_off.take 2) VF_PC_bgs_fpath_off 10
shrincs_block fpDbl := symRun {} ((CODE_vf_bgs_fpath_off.drop 2).take 3) (VF_PC_bgs_fpath_off + 8#64) 10
shrincs_block fpSng := symRun {} ((CODE_vf_bgs_fpath_off.drop 5).take 1) (VF_PC_bgs_fpath_off + 20#64) 10
shrincs_block fpEnd := symRun {} ((CODE_vf_bgs_fpath_off.drop 6).take 2) (VF_PC_bgs_fpath_off + 24#64) 10
shrincs_block mkBr := symRun {} (CODE_vf_bgs_mk_fin.take 2) VF_PC_bgs_mk_fin 10
shrincs_block mkRep := symRun {} ((CODE_vf_bgs_mk_fin.drop 2).take 1) (VF_PC_bgs_mk_fin + 8#64) 10
shrincs_block mkRed := symRun {} ((CODE_vf_bgs_mk_fin.drop 3).take 1) (VF_PC_bgs_mk_fin + 12#64) 10
shrincs_block e3 := symRun {} (cut 170 7) 0x1e88#64 40
shrincs_block e4 := symRun {} (cut 177 6) 0x1ea4#64 40
shrincs_block e5 := symRun {} (cut 183 7) 0x1ebc#64 40
shrincs_block e6 := symRun {} (cut 190 1) 0x1ed8#64 40
shrincs_block e7 := symRun {} (cut 191 5) 0x1edc#64 40
shrincs_block f1 := symRun {} (cut 196 7) 0x1ef0#64 40
shrincs_block f2 := symRun {} (cut 203 7) 0x1f0c#64 40
shrincs_block f3 := symRun {} (cut 210 6) 0x1f28#64 40
shrincs_block f4 := symRun {} (cut 216 3) 0x1f40#64 40
shrincs_block b1 := symRun {} (cut 0 2) 0x1be0#64 40
shrincs_block b2 := symRun {} (cut 2 6) 0x1be8#64 40

/-- In the loop `bv_mk_loop` with `h` levels: node `cur` of height `k`. -/
structure Tr (e : Env gd p) (h k idx : Nat) (cur : Node) (s : MachineState) : Prop where
  fr : Fr e s
  x21 : s.getReg .x21 = BitVec.ofNat 64 h
  x22 : s.getReg .x22 = 0x30a0#64
  x25 : s.getReg .x25 = BitVec.ofNat 64 k
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur

theorem Tr.step {e : Env gd p} {h k idx : Nat} {cur : Node} {s t : MachineState} (H : Tr e h k idx cur s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x21, .x22, .x25, .x23, .x18, .x19, .x20], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Tr e h k idx cur t where
  fr := H.fr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x21 := (hr _ (hc _ (by simp))).trans H.x21
  x22 := (hr _ (hc _ (by simp))).trans H.x22
  x25 := (hr _ (hc _ (by simp))).trans H.x25
  x23 := (hr _ (hc _ (by simp))).trans H.x23
  nd := nodeKeep hr H.nd (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))

/-- A path node. -/
theorem sibAt {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36) :
    (∀ k ≤ 16, k % 8 = 0 → accessValid (BitVec.ofNat 64 (32 * j + (0x30a0 + k))) 8 = true) ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30a0)) = nodeLo0 (p.node j) ∧ s.getMem (BitVec.ofNat 64 (32 * j + 0x30a8)) = nodeLo1 (p.node j) ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30b0)) = BitVec.ofNat 64 (nodeHiBit (p.node j)) := by
  obtain ⟨h1, h2, h3⟩ := e.sig.nodes j hj
  refine ⟨fun k hk h8 => valid8 (by omega) (by unfold MEMORY_BYTES; omega), ?_, ?_, ?_⟩ <;> rw [h.get _ (by omega)]
  · rw [← h1]; congr 2; unfold mnodeA; omega
  · rw [← h2, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 2; unfold mnodeA; omega
  · rw [← h3, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 2; unfold mnodeA; omega

theorem shl5 {j : Nat} (hj : j < 36) (k : Nat) : BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + k) := by
  rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; omega

def fpathSlot (sh k : Nat) : Nat := if k < sh then k else N_SINGLE + (k - sh)

theorem ftsSib_eq (p : ParsedSig) (k : Nat) : ftsSib gd.pos p k = p.node (fpathSlot gd.pos.sh k) := by
  unfold ftsSib fpathSlot; split_ifs <;> rfl

theorem bgsMerkleExtra_cases (pos k : Nat) : bgsMerkleExtra pos k = 0 ∨ bgsMerkleExtra pos k = 1 := by
  unfold bgsMerkleExtra; split_ifs <;> simp

theorem repHashM_bgsMerkle_second (pos k idx : Nat) (l r' : Node) :
    repHashM (bgsMerkleExtra pos k) (wireBgsMerkle pos k idx l r') (wireBgsMerkleRep pos k idx) =
      (hQuery (wireBgsMerkle pos k idx l r') >>= secondM (bgsMerkleExtra pos k) (wireBgsMerkleRep pos k idx 0)) := by
  rcases bgsMerkleExtra_cases pos k with h | h
  · rw [h, repHashM_zero]
    have : secondM 0 (wireBgsMerkleRep pos k idx 0) = pure := by funext x; rfl
    rw [this, bind_pure]
  · rw [h, repHashM_one]; rfl

theorem vf_fpath_off {k : Nat} (hk : k < gd.pos.uLog - 1) (s : MachineState) (hpc : s.pc = VF_PC_bgs_fpath_off)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (gd.pos.uLog - 1)) (h25 : s.getReg .x25 = BitVec.ofNat 64 k)
    (hra : s.getReg .x1 = 0x1e7c#64) :
    ∃ t n, n ≤ 7 ∧ Steps verifyImage s n n t ∧ t.pc = 0x1e7c#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 (32 * fpathSlot gd.pos.sh k) ∧
      RegsPreserved [.x5, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsh : gd.pos.sh = 0 ∨ gd.pos.sh = 1 ∨ gd.pos.sh = 2 := by unfold HTPos.sh shallow; split_ifs <;> omega
  have hu : gd.pos.uLog - 1 = gd.pos.sh + 3 := by unfold HTPos.uLog; omega
  rw [hu] at hk h21
  have st1 := symRun_sound fpBr (CodeAt.sub codeAt_VF_bgs_fpath_off 0 2 (by decide)) s hpc (by simp [Result.obligs, fpBr.res, Oblig.all])
  set u := fpBr.res.toState s with hu1
  have ur : RegsPreserved [.x6] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hbr : u.pc = if k < gd.pos.sh then VF_PC_bgs_fpath_off + 20#64 else VF_PC_bgs_fpath_off + 8#64 := by
    simp only [hu1, Result.toState_pc, fpBr.res, E.eval, BinOp.eval, CmpOp.eval, h21, h25]
    have hk' : k < gd.pos.sh + 3 := by omega
    rcases hsh with hs | hs | hs <;> rw [hs] at hk' ⊢ <;> interval_cases k <;> decide
  have hmid : ∃ v n1, n1 ≤ 5 ∧ Steps verifyImage s n1 n1 v ∧ v.pc = VF_PC_bgs_fpath_off + 24#64 ∧
      v.getReg .x5 = BitVec.ofNat 64 (fpathSlot gd.pos.sh k) ∧ v.getReg .x1 = 0x1e7c#64 ∧
      RegsPreserved [.x5, .x6] s v ∧ ∀ a, v.getMem a = s.getMem a := by
    by_cases hlt : k < gd.pos.sh
    · rw [if_pos hlt] at hbr
      have st2 := symRun_sound fpSng (by simpa using CodeAt.sub codeAt_VF_bgs_fpath_off 5 1 (by decide)) u hbr (by simp [Result.obligs, fpSng.res, Oblig.all])
      set v := fpSng.res.toState u with hv
      have vr : RegsPreserved [.x5] u v := resRegs rfl u
      refine ⟨v, 3, by decide, st1.trans st2, by simp [hv, Result.toState_pc, fpSng.res, E.eval]; decide, ?_,
        (vr .x1 (by decide)).trans ((ur .x1 (by decide)).trans hra),
        (ur.mono (by decide)).trans vr (fun _ h => h) (by decide), fun a => (resMem rfl u a).trans (um a)⟩
      simp only [hv, Result.toState_getReg, fpSng.res, RegFile.get, E.eval, BinOp.eval, (ur .x25 (by decide)).trans h25, fpathSlot, if_pos hlt, BitVec.add_zero]
    · rw [if_neg hlt] at hbr
      have st2 := symRun_sound fpDbl (by simpa using CodeAt.sub codeAt_VF_bgs_fpath_off 2 3 (by decide)) u hbr (by simp [Result.obligs, fpDbl.res, Oblig.all])
      set v := fpDbl.res.toState u with hv
      have vr : RegsPreserved [.x5] u v := resRegs rfl u
      refine ⟨v, 5, le_rfl, st1.trans st2, by simp [hv, Result.toState_pc, fpDbl.res, E.eval]; decide, ?_,
        (vr .x1 (by decide)).trans ((ur .x1 (by decide)).trans hra),
        (ur.mono (by decide)).trans vr (fun _ h => h) (by decide), fun a => (resMem rfl u a).trans (um a)⟩
      simp only [hv, Result.toState_getReg, fpDbl.res, RegFile.get, E.eval, BinOp.eval, (ur .x25 (by decide)).trans h25, (ur .x21 (by decide)).trans h21, fpathSlot, if_neg hlt]
      rcases hsh with hs | hs | hs <;> rw [hs] at hk hlt ⊢ <;> interval_cases k <;> decide
  obtain ⟨v, n1, hn1, st12, vpc, v5, v1, vr, vm⟩ := hmid
  have st3 := symRun_sound fpEnd (by simpa using CodeAt.sub codeAt_VF_bgs_fpath_off 6 2 (by decide)) v vpc (by simp [Result.obligs, fpEnd.res, Oblig.all])
  set t := fpEnd.res.toState v with ht
  have tr : RegsPreserved [.x5] v t := resRegs rfl v
  have hslot_lt : fpathSlot gd.pos.sh k < 6 := by unfold fpathSlot N_SINGLE; split_ifs <;> omega
  refine ⟨t, n1 + 2, by omega, st12.trans st3, ?_, ?_, vr.trans tr (fun _ h => h) (by decide), fun a => (resMem rfl v a).trans (vm a)⟩
  · simp only [ht, Result.toState_pc, fpEnd.res, E.eval, BinOp.eval, v1]; decide
  · simp only [ht, Result.toState_getReg, fpEnd.res, RegFile.get, E.eval, BinOp.eval, v5, BitVec.reduceToNat, Nat.reduceMod]
    exact (bv_shl_ofNat_eq (fpathSlot gd.pos.sh k) 5 (by decide) (by omega)).trans (congrArg _ (by omega))

/-- Both children in order, at `bv_mk_merge`. -/
theorem treeA {e : Env gd p} {k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e (gd.pos.uLog - 1) k idx cur s) (hpc : s.pc = 0x1e78#64)
    (hk : k < gd.pos.uLog - 1) (hi : idx < 4096) :
    ∃ t n, n ≤ 19 ∧ Steps verifyImage s n n t ∧ Tr e (gd.pos.uLog - 1) k idx cur t ∧ t.pc = 0x1ebc#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx cur (ftsSib gd.pos p k)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (ftsSib gd.pos p k)).2 := by
  have hsh : gd.pos.sh ≤ 2 := by unfold HTPos.sh shallow; split_ifs <;> omega
  have hu : gd.pos.uLog - 1 = gd.pos.sh + 3 := by unfold HTPos.uLog; omega
  have hslot : fpathSlot gd.pos.sh k < 36 := by unfold fpathSlot N_SINGLE; split_ifs <;> omega
  have st0 := blk 166 1 e2a rfl (by decide) s hpc (by simp [Result.obligs, e2a.res, Oblig.all])
  set s1 := e2a.res.toState s with hs1
  have r0 : RegsPreserved [.x1] s s1 := resRegs rfl s
  have hTs1 : Tr e (gd.pos.uLog - 1) k idx cur s1 := H.step r0 (memAll (resMem rfl s)) (by decide)
  obtain ⟨s2, nf, hnf, stf, s2pc, s2x5, rf, mf⟩ := vf_fpath_off hk s1 rfl hTs1.x21 hTs1.x25 (by simp [hs1, Result.toState_getReg, e2a.res, RegFile.get, E.eval])
  have hTs2 : Tr e (gd.pos.uLog - 1) k idx cur s2 := hTs1.step rf (memAll mf) (by decide)
  have st1 := blk 167 3 e2b rfl (by decide) s2 s2pc (by simp [Result.obligs, e2b.res, Oblig.all])
  set u := e2b.res.toState s2 with hu1
  have ur : RegsPreserved [.x5, .x6] s2 u := resRegs rfl s2
  have hTu : Tr e (gd.pos.uLog - 1) k idx cur u := hTs2.step ur (memAll (resMem rfl s2)) (by decide)
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (32 * fpathSlot gd.pos.sh k + 0x30a0) := by
    simp only [hu1, Result.toState_getReg, e2b.res, RegFile.get, E.eval, BinOp.eval, hTs2.x22, s2x5]
    rw [show (0x30a0#64 : Word) = BitVec.ofNat 64 0x30a0 from rfl, BitVec.add_comm, bv_ofNat_add]
  have upc : u.pc = if idx % 2 = 0 then 0x1e88#64 else 0x1ea4#64 := by
    simp only [hu1, Result.toState_pc, e2b.res, E.eval, BinOp.eval, CmpOp.eval, hTs2.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  clear_value u
  obtain ⟨va, m1, m2, m3⟩ := sibAt hTu.fr hslot
  have a2 : BitVec.ofNat 64 (32 * fpathSlot gd.pos.sh k + 0x30a0) + 8#64 = BitVec.ofNat 64 (32 * fpathSlot gd.pos.sh k + 0x30a8) := bv_ofNat_add _ 8
  have a3 : BitVec.ofNat 64 (32 * fpathSlot gd.pos.sh k + 0x30a0) + 16#64 = BitVec.ofNat 64 (32 * fpathSlot gd.pos.sh k + 0x30b0) := bv_ofNat_add _ 16
  have n1 := hTu.nd.1
  have n2 := hTu.nd.2.1
  have n3 := hTu.nd.2.2
  rw [ftsSib_eq]
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 170 7 e3 rfl (by decide) u upc (by
      simp only [Result.obligs, e3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5, BitVec.add_zero, a2, a3, and_true]
      exact ⟨va 16 (by omega) (by omega), va 8 (by omega) (by omega), va 0 (by omega) (by omega)⟩)
    set w := e3.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 1 + nf + 3 + 7, by omega, Steps.of_eq (((st0.trans stf).trans st1).trans st2) rfl rfl,
      hTu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_pos h0, NodeRegs, hw, Result.toState_getReg, e3.res, RegFile.get, E.eval, BinOp.eval, u5, BitVec.add_zero, a2, a3, m1, m2, m3,
        n1, n2, n3, and_true]
  · rw [if_neg h0] at upc
    have st2 := blk 177 6 e4 rfl (by decide) u upc (by
      simp only [Result.obligs, e4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5, BitVec.add_zero, a2, a3, and_true]
      exact ⟨va 16 (by omega) (by omega), va 8 (by omega) (by omega), va 0 (by omega) (by omega)⟩)
    set w := e4.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, 1 + nf + 3 + 6, by omega, Steps.of_eq (((st0.trans stf).trans st1).trans st2) rfl rfl,
      hTu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_neg h0, NodeRegs, hw, Result.toState_getReg, e4.res, RegFile.get, E.eval, BinOp.eval, u5, BitVec.add_zero, a2, a3, m1, m2, m3,
        n1, n2, n3, and_true]

/-- One hashed level. -/
theorem treeB {e : Env gd p} {k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e (gd.pos.uLog - 1) k idx cur s) (hpc : s.pc = 0x1e78#64)
    (hk : k < gd.pos.uLog - 1) (hi : idx < 4096) :
    Sim s (ftsMerkleM gd.pos.nat k (idx / 2) (order idx cur (ftsSib gd.pos p k)).1 (order idx cur (ftsSib gd.pos p k)).2)
      95 2 (fun t nd => Tr e (gd.pos.uLog - 1) (k + 1) (idx / 2) nd t ∧ t.pc = if k + 1 < gd.pos.uLog - 1 then 0x1e78#64 else 0x1ef0#64) := by
  have hsh : gd.pos.sh = 0 ∨ gd.pos.sh = 1 ∨ gd.pos.sh = 2 := by unfold HTPos.sh shallow; split_ifs <;> omega
  have hu : gd.pos.uLog - 1 = gd.pos.sh + 3 := by unfold HTPos.uLog; omega
  obtain ⟨t, n, hn, st0, hT, tpc, hl, hr⟩ := treeA H hpc hk hi
  have st1 := blk 183 7 e5 rfl (by decide) t tpc (by simp [Result.obligs, e5.res, Oblig.all])
  set u := e5.res.toState t with hu1
  have ur : RegsPreserved [.x1, .x5, .x10, .x11, .x23] t u := resRegs rfl t
  have u1 : u.getReg .x1 = 0x1ed8#64 := by simp only [hu1, Result.toState_getReg, e5.res, RegFile.get, E.eval]
  have hsr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := shr1 idx (by omega)
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu1, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, hT.x23, BitVec.reduceToNat, Nat.reduceMod, hsr]
  have u10 : u.getReg .x10 = packHdr0 0 KIND_BGS_MERKLE 0 (idx / 2) k 0 0 := by
    simp only [hu1, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, hT.x23, hT.x25, BitVec.reduceToNat, Nat.reduceMod, hsr]
    exact hdrMerkle _ _ (by omega) (by omega)
  have hw1 : bgsWord1 gd.pos.nat 0 0 = gd.pos.nat := by
    unfold bgsWord1; rw [Nat.mod_eq_of_lt (lt_trans gd.pos.nat_lt (by decide))]; simp
  have u11 : u.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 0) := by
    rw [hw1]; exact (show u.getReg .x11 = t.getReg .x8 by simp only [hu1, Result.toState_getReg, e5.res, RegFile.get, E.eval]).trans hT.fr.x8
  have hTu : Tr e (gd.pos.uLog - 1) k (idx / 2) cur u := ⟨hT.fr.step ur (memAll (resMem rfl t)) (by decide), (ur _ (by decide)).trans hT.x21,
    (ur _ (by decide)).trans hT.x22, (ur _ (by decide)).trans hT.x25, u23, nodeKeep ur hT.nd (by decide)⟩
  have ul := nodeKeep ur hl (by decide)
  have ur' := nodeKeep ur hr (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  clear_value u
  have heq : ftsMerkleM gd.pos.nat k (idx / 2) (order idx cur (ftsSib gd.pos p k)).1 (order idx cur (ftsSib gd.pos p k)).2 =
      (hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (ftsSib gd.pos p k)).1 (order idx cur (ftsSib gd.pos p k)).2) >>= fun ans =>
        secondM (bgsMerkleExtra gd.pos.nat k) (wireBgsMerkleRep gd.pos.nat k (idx / 2) 0) ans >>= fun ans' =>
          pure (merkleNodeOf (bgsMerkleExtra gd.pos.nat k) ans')) := by
    unfold ftsMerkleM; dsimp only; rw [repHashM_bgsMerkle_second, bind_assoc]
  rw [heq]
  have hbe_le : bgsMerkleExtra gd.pos.nat k ≤ 1 := by rcases bgsMerkleExtra_cases gd.pos.nat k with h | h <;> omega
  refine Sim.mono (K := 19 + (8 + (20 + (41 + (5 + 0))))) (B := 1 + (bgsMerkleExtra gd.pos.nat k + 0)) ?_ (by omega) (by omega) (fun _ _ h => h)
  refine Sim.steps st0 19 hn hn (Sim.steps st1 8 (by decide) (by decide) ?_)
  refine Sim.bind (mergeCallBuf u upc KIND_BGS_MERKLE 0 _ (idx / 2) k _ _ u10 u11 ul ur') ?_
  rintro v ans ⟨vpc, vm, v10, v12, vb0, vb8, vr, vme⟩
  rw [u1] at vpc
  have hTv := hTu.step vr vme (by decide)
  have st2 := blk 190 1 e6 rfl (by decide) v (vpc.trans rfl) (by simp [Result.obligs, e6.res, Oblig.all])
  set w := e6.res.toState v with hw
  have wr : RegsPreserved [.x1] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have w1 : w.getReg .x1 = 0x1edc#64 := by simp only [hw, Result.toState_getReg, e6.res, RegFile.get, E.eval]
  have wpc : w.pc = VF_PC_bgs_mk_fin := rfl
  have st3 := symRun_sound mkBr (CodeAt.sub codeAt_VF_bgs_mk_fin 0 2 (by decide)) w wpc (by simp [Result.obligs, mkBr.res, Oblig.all])
  set z := mkBr.res.toState w with hz
  have zr : RegsPreserved [.x5] w z := resRegs rfl w
  have zm : ∀ a, z.getMem a = w.getMem a := resMem rfl w
  have zbr : z.pc = if bgsMerkleExtra gd.pos.nat k = 1 then VF_PC_bgs_mk_fin + 8#64 else VF_PC_bgs_mk_fin + 12#64 := by
    have hme : bgsMerkleExtra gd.pos.nat k = if gd.pos.sh ≤ k + 1 then 1 else 0 := by unfold bgsMerkleExtra; rw [posSh_nat]
    rw [hme]
    simp only [hz, Result.toState_pc, mkBr.res, E.eval, BinOp.eval, CmpOp.eval, (wr .x25 (by decide)).trans hTv.x25, (wr .x21 (by decide)).trans hTv.x21, hu]
    have hk' : k < gd.pos.sh + 3 := by omega
    rcases hsh with hs | hs | hs <;> rw [hs] at hk' ⊢ <;> interval_cases k <;> decide
  have hdisp : ∃ y, Steps verifyImage v 4 4 y ∧
      y.pc = (if bgsMerkleExtra gd.pos.nat k = 1 then VF_PC_hout_node_c1 + CORE_rep_nodem else VF_PC_hout_nodem) ∧
      y.getReg .x1 = 0x1edc#64 ∧ RegsPreserved [.x1, .x5, .x6, .x13] v y ∧ ∀ a, y.getMem a = v.getMem a := by
    rcases bgsMerkleExtra_cases gd.pos.nat k with hme | hme
    · rw [hme] at zbr ⊢
      have st4 := symRun_sound mkRed (by simpa using CodeAt.sub codeAt_VF_bgs_mk_fin 3 1 (by decide)) z zbr (by simp [Result.obligs, mkRed.res, Oblig.all])
      have yr : RegsPreserved [] z (mkRed.res.toState z) := resRegs rfl z
      refine ⟨mkRed.res.toState z, Steps.of_eq ((st2.trans st3).trans st4) rfl rfl, by simp only [Result.toState_pc, mkRed.res, E.eval]; decide, (yr .x1 (by decide)).trans ((zr .x1 (by decide)).trans w1),
        ((wr.mono (by decide)).trans zr (fun _ h => h) (by decide)).trans yr (fun _ h => h) (by decide),
        fun a => (resMem rfl z a).trans ((zm a).trans (wm a))⟩
    · rw [hme] at zbr ⊢
      have st4 := symRun_sound mkRep (by simpa using CodeAt.sub codeAt_VF_bgs_mk_fin 2 1 (by decide)) z zbr (by simp [Result.obligs, mkRep.res, Oblig.all])
      have yr : RegsPreserved [] z (mkRep.res.toState z) := resRegs rfl z
      refine ⟨mkRep.res.toState z, Steps.of_eq ((st2.trans st3).trans st4) rfl rfl, by simp only [Result.toState_pc, mkRep.res, E.eval]; decide, (yr .x1 (by decide)).trans ((zr .x1 (by decide)).trans w1),
        ((wr.mono (by decide)).trans zr (fun _ h => h) (by decide)).trans yr (fun _ h => h) (by decide),
        fun a => (resMem rfl z a).trans ((zm a).trans (wm a))⟩
  obtain ⟨y, sty, ypc, y1, yr, ym⟩ := hdisp
  have htail := bufTail_spec (repAt_of_core coreAt_VF) codeAt_VF_hout_nodem (bgsMerkleExtra gd.pos.nat k)
    (bgsMerkleExtra_cases gd.pos.nat k) v y 4 sty ypc ADDR_HBUF (Or.inl rfl) yr ym KIND_BGS_MERKLE 0 _ (idx / 2) k _ (by decide) ans
    v10 v12 vb0 vb8 vm.1 vm.2.1 vm.2.2.1 vm.2.2.2
  have htail' : Sim v (secondM (bgsMerkleExtra gd.pos.nat k) (wireBgsMerkleRep gd.pos.nat k (idx / 2) 0) ans)
      41 (bgsMerkleExtra gd.pos.nat k) (fun x ans' =>
      Tr e (gd.pos.uLog - 1) k (idx / 2) cur x ∧ x.pc = 0x1edc#64 ∧ NodeRegs x .x10 .x11 .x12 (merkleNodeOf (bgsMerkleExtra gd.pos.nat k) ans')) := by
    refine htail.conseq (by omega) ?_
    rintro x ans' c ⟨xpc, x10, x11, x12, _, xr, xm, rfl⟩ _
    refine ⟨⟨hTv.step xr (fun a ha => xm a (repRange_hbuf ha)) (by decide), by rw [xpc, y1]; rfl, ⟨x10, x11, x12⟩⟩, ?_, le_rfl⟩
    simp only [ORACLE_QUERY_RISCV_CYCLES]; omega
  refine Sim.bind htail' fun x ans' ⟨hTx, xpc, xn⟩ => ?_
  have st4 := blk 191 5 e7 rfl (by decide) x xpc (by simp [Result.obligs, e7.res, Oblig.all])
  refine Sim.steps st4 5 (by decide) (by decide) (Sim.pure ?_)
  have yr : RegsPreserved [.x18, .x19, .x20, .x25] x (e7.res.toState x) := resRegs rfl x
  have h25 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
  refine ⟨⟨hTx.fr.step yr (memAll (resMem rfl x)) (by decide), (yr _ (by decide)).trans hTx.x21, (yr _ (by decide)).trans hTx.x22, ?_,
    (yr _ (by decide)).trans hTx.x23, ?_⟩, ?_⟩
  · simp only [Result.toState_getReg, e7.res, RegFile.get, E.eval, BinOp.eval, hTx.x25, h25]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, e7.res, RegFile.get, E.eval, xn.1, xn.2.1, xn.2.2]
  · simp only [Result.toState_pc, e7.res, E.eval, BinOp.eval, CmpOp.eval, hTx.x25, hTx.x21, h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h1 : k + 1 < gd.pos.uLog - 1
    · rw [if_pos h1, decide_eq_true h1]; rfl
    · rw [if_neg h1, decide_eq_false h1]; rfl

/-- The loop: `n + 1` levels left. -/
theorem tree {e : Env gd p} : ∀ (n k idx : Nat) (cur : Node) (s : MachineState), k + (n + 1) = gd.pos.uLog - 1 → idx < 4096 →
    Tr e (gd.pos.uLog - 1) k idx cur s → s.pc = 0x1e78#64 →
    Sim s (ftsVerifyTreeM gd.pos.nat (ftsSib gd.pos p) (n + 1) k idx cur) (95 * (n + 1)) (2 * (n + 1)) (fun t nd =>
      Tr e (gd.pos.uLog - 1) (gd.pos.uLog - 1) (idx / 2 ^ (n + 1)) nd t ∧ t.pc = 0x1ef0#64)
  | 0, k, idx, cur, s, hk, hi, H, hpc => by
    simp only [ftsVerifyTreeM]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hi) (K' := 0) (B' := 0) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    rw [if_neg (by omega)] at tpc
    refine Sim.pure ⟨?_, tpc⟩
    have : k + 1 = gd.pos.uLog - 1 := by omega
    rw [pow_one, ← this]; rw [← this] at hT; exact hT
  | n + 1, k, idx, cur, s, hk, hi, H, hpc => by
    rw [ftsVerifyTreeM]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hi) (K' := 95 * (n + 1)) (B' := 2 * (n + 1)) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    rw [if_pos (by omega)] at tpc
    refine (tree n (k + 1) (idx / 2) nd t (by omega) (by omega) hT tpc).mono le_rfl le_rfl ?_
    intro u a hu
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hu

/-- The pair below the root, and the return. -/
theorem tail {e : Env gd p} {idx : Nat} {cur : Node} {s : MachineState} (H : Tr e (gd.pos.uLog - 1) (gd.pos.uLog - 1) idx cur s)
    (hpc : s.pc = 0x1ef0#64) (hi : idx < 4096) :
    ∃ t n c, n ≤ 20 ∧ c ≤ 20 ∧ Steps verifyImage s n c t ∧ t.pc = e.ra &&& ~~~1#64 ∧ t.getReg .x2 = e.sp + 144#64 ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧
      NodeRegs t .x10 .x11 .x12 (order idx cur (ftsSib gd.pos p (gd.pos.uLog - 1))).1 ∧
      NodeRegs t .x13 .x14 .x15 (order idx cur (ftsSib gd.pos p (gd.pos.uLog - 1))).2 := by
  have htop : ftsSib gd.pos p (gd.pos.uLog - 1) = p.node 5 := by
    unfold ftsSib N_SINGLE HTPos.uLog
    rw [if_neg (by omega)]; congr 1; omega
  rw [htop]
  obtain ⟨va, m1, m2, m3⟩ := sibAt H.fr (j := 5) (by decide)
  have st1 := blk 196 7 f1 rfl (by decide) s hpc (by
    simp only [Result.obligs, f1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, H.x22, BitVec.add_zero, and_true]
    exact ⟨va 16 (by omega) (by omega), va 8 (by omega) (by omega), va 0 (by omega) (by omega)⟩)
  set u := f1.res.toState s with hu
  have ur : RegsPreserved [.x5, .x6, .x7, .x28] s u := resRegs rfl s
  have hTu := H.step ur (memAll (resMem rfl s)) (by decide)
  have u5 : u.getReg .x5 = nodeLo0 (p.node 5) := by
    simp only [hu, Result.toState_getReg, f1.res, RegFile.get, E.eval, BinOp.eval, H.x22, BitVec.add_zero]; exact m1
  have u6 : u.getReg .x6 = nodeLo1 (p.node 5) := by
    simp only [hu, Result.toState_getReg, f1.res, RegFile.get, E.eval, BinOp.eval, H.x22]; exact m2
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (nodeHiBit (p.node 5)) := by
    simp only [hu, Result.toState_getReg, f1.res, RegFile.get, E.eval, BinOp.eval, H.x22]; exact m3
  have upc : u.pc = if idx % 2 = 0 then 0x1f0c#64 else 0x1f28#64 := by
    simp only [hu, Result.toState_pc, f1.res, E.eval, BinOp.eval, CmpOp.eval, H.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  clear_value u
  have n1 := hTu.nd.1
  have n2 := hTu.nd.2.1
  have n3 := hTu.nd.2.2
  have fin : ∀ v : MachineState, Fr e v → v.pc = 0x1f40#64 → Steps verifyImage v 3 3 (f4.res.toState v) ∧ (f4.res.toState v).pc = e.ra &&& ~~~1#64 ∧
      (f4.res.toState v).getReg .x2 = e.sp + 144#64 ∧ RegsPreserved [.x1, .x2] v (f4.res.toState v) ∧
      ∀ a, (f4.res.toState v).getMem a = v.getMem a := fun v hF hv => by
    have hra := hF.ra
    refine ⟨blk 216 3 f4 rfl (by decide) v hv ?_, ?_, ?_, resRegs rfl v, resMem rfl v⟩
    · simp only [Result.obligs, f4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hF.x2, and_true]
      exact e.slotOk (k := 0) (by omega) (by omega)
    · simp only [Result.toState_pc, f4.res, E.eval, BinOp.eval, hF.x2, BitVec.add_zero, hra]; rfl
    · simp only [Result.toState_getReg, f4.res, RegFile.get, E.eval, BinOp.eval, hF.x2]
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 203 7 f2 rfl (by decide) u upc (by simp [Result.obligs, f2.res, Oblig.all])
    set w := f2.res.toState u with hw
    have wr : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u w := resRegs rfl u
    have hTw := hTu.step wr (memAll (resMem rfl u)) (by decide)
    have g1 : NodeRegs w .x10 .x11 .x12 cur := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f2.res, RegFile.get, E.eval, n1, n2, n3]
    have g2 : NodeRegs w .x13 .x14 .x15 (p.node 5) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f2.res, RegFile.get, E.eval, u5, u6, u7]
    have wpc : w.pc = 0x1f40#64 := rfl
    clear_value w
    obtain ⟨s1, s2, s3, s4, s5⟩ := fin w hTw.fr wpc
    simp only [order, if_pos h0]
    exact ⟨_, _, _, by decide, by decide, (st1.trans st2).trans s1, s2, s3, hTw.fr.gp.trans s4 (fun _ h => h) (by decide),
      hTw.fr.mem.trans (memAll s5), nodeKeep s4 g1 (by decide), nodeKeep s4 g2 (by decide)⟩
  · rw [if_neg h0] at upc
    have st2 := blk 210 6 f3 rfl (by decide) u upc (by simp [Result.obligs, f3.res, Oblig.all])
    set w := f3.res.toState u with hw
    have wr : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u w := resRegs rfl u
    have hTw := hTu.step wr (memAll (resMem rfl u)) (by decide)
    have g1 : NodeRegs w .x10 .x11 .x12 (p.node 5) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f3.res, RegFile.get, E.eval, u5, u6, u7]
    have g2 : NodeRegs w .x13 .x14 .x15 cur := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f3.res, RegFile.get, E.eval, n1, n2, n3]
    have wpc : w.pc = 0x1f40#64 := rfl
    clear_value w
    obtain ⟨s1, s2, s3, s4, s5⟩ := fin w hTw.fr wpc
    simp only [order, if_neg h0]
    exact ⟨_, _, _, by decide, by decide, (st1.trans st2).trans s1, s2, s3, hTw.fr.gp.trans s4 (fun _ h => h) (by decide),
      hTw.fr.mem.trans (memAll s5), nodeKeep s4 g1 (by decide), nodeKeep s4 g2 (by decide)⟩

/-- Entry: save `ra`, load the position, start with round 14. -/
theorem entry {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getReg .x1 = e.ra) : ∃ t, Steps verifyImage s 8 8 t ∧ Rh e 14 0 t := by
  have hlo := e.lo
  have hhi := e.hi
  have e0 : e.sp + BitVec.ofNat 64 0 = e.sp := BitVec.add_zero _
  have st1 := blk 0 2 b1 rfl (by decide) s hpc (by
    simp only [Result.obligs, b1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, and_true]
    have := e.slotOk (k := 0) (by omega) (by omega)
    rwa [e0] at this)
  set u := b1.res.toState s with hu
  have ur : RegsPreserved [.x2] s u := resRegs rfl s
  have u2 : u.getReg .x2 = e.sp := by simp only [hu, Result.toState_getReg, b1.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have uo : ∀ b, b ≠ e.sp → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [b1.res, List.mem_singleton] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, hsp]; exact hb
  have ura : u.getMem e.sp = e.ra := by
    simp only [hu, Result.toState_getMem, b1.res, memEval, Addr.eval, E.eval, hsp, if_true, hra]
  have upc : u.pc = 0x1be8#64 := rfl
  clear_value u
  have um : MemEqOutside e.rg e.s0 u := fun b hb => by
    rw [hs]
    refine uo b ?_
    rintro rfl
    have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at this; omega
  have upos : u.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := by
    rw [uo _ (fun h => by have := congrArg BitVec.toNat h; rw [← this] at hlo; revert hlo; decide), ← hs]; exact e.dg.pos
  have st2 := blk 2 6 b2 rfl (by decide) u upc (by simp [Result.obligs, b2.res, Oblig.all])
  have vr : RegsPreserved [.x5, .x8, .x9, .x18, .x19, .x20] u (b2.res.toState u) := resRegs rfl u
  have vm : ∀ a, (b2.res.toState u).getMem a = u.getMem a := resMem rfl u
  refine ⟨_, Steps.of_eq (st1.trans st2) rfl rfl, ⟨(vr _ (by decide)).trans u2, ?_, um.trans (memAll vm), (vm _).trans ura, ?_⟩, rfl, ?_,
    fun h => absurd rfl h, fun h => absurd rfl h⟩
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval, upos]
  · rw [hs]; exact ur.trans vr (by decide) (by decide)
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval]

/-- From the top of round 0 to the tree loop. -/
theorem mid {e : Env gd p} {s : MachineState} {cur : Node} (h : Fr e s) (hpc : s.pc = 0x1e5c#64) (hn : NodeRegs s .x18 .x19 .x20 cur) :
    ∃ t, Steps verifyImage s 7 7 t ∧ Tr e (gd.pos.uLog - 1) 0 (gd.owner 0) cur t ∧ t.pc = 0x1e78#64 := by
  have h1 : s.getMem 4368#64 = BitVec.ofNat 64 (gd.owner 0) := (h.get 4368 (by omega)).trans e.dg.own0
  have h2 : s.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := (h.get 4376 (by omega)).trans e.dg.uLog
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have st := blk 159 7 e1 rfl (by decide) s hpc (by simp [Result.obligs, e1.res, Oblig.all])
  have tr : RegsPreserved [.x5, .x21, .x22, .x23, .x25] s (e1.res.toState s) := resRegs rfl s
  refine ⟨_, st, ⟨h.step tr (memAll (resMem rfl s)) (by decide), ?_, ?_, ?_, ?_, nodeKeep tr hn (by decide)⟩, rfl⟩
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, h2]
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, h1]

/-- The whole routine. -/
theorem whole {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getReg .x1 = e.ra) :
    Sim s (ftsVerifyM gd p) 30000 600 (fun t r => t.pc = e.ra &&& ~~~1#64 ∧ t.getReg .x2 = e.sp + 144#64 ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2) := by
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have how := owner_lt gd 0
  obtain ⟨n, hn⟩ : ∃ n, gd.pos.uLog - 1 = n + 1 := ⟨gd.pos.uLog - 2, by omega⟩
  have hK : sumK (14 + 1) ≤ 27000 ∧ sumB (14 + 1) ≤ 580 := by decide
  obtain ⟨t, st, ht⟩ := entry (e := e) hs hpc hsp hra
  unfold ftsVerifyM
  simp only
  refine Sim.mono (K := 9 + (sumK (14 + 1) + (8 + (95 * (n + 1) + (20 + 0))))) (B := sumB (14 + 1) + (2 * (n + 1) + 0)) ?_ (by omega) (by omega) (fun _ _ h => h)
  refine Sim.steps st 9 (by decide) (by decide) (Sim.bind (rounds 14 0 t (by decide) ht) ?_)
  rintro u q ⟨hF, upc, un⟩
  obtain ⟨v, st2, hT, vpc⟩ := mid hF upc un
  refine Sim.steps st2 8 (by decide) (by decide) ?_
  have hn' : 0 + (n + 1) = gd.pos.uLog - 1 := by omega
  have htree := tree n 0 (gd.owner 0) q.1 v hn' (by omega) hT vpc
  rw [show gd.pos.uLog - 1 = n + 1 from hn]
  refine Sim.bind htree ?_
  rintro w nd ⟨hW, wpc⟩
  rw [← hn]
  obtain ⟨x, n', c, h1, h2, st3, h3, h4, h5, h6, h7, h8⟩ := tail hW wpc (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  rw [← hn] at h7 h8
  exact Sim.steps st3 20 h1 h2 (Sim.pure ⟨h3, h4, h5, h6, h7, h8⟩)

end ShrincsGolfCandidate.S2795.Machine.FtsVerP
