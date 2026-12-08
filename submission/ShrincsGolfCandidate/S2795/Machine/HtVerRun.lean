import ShrincsGolfCandidate.S2795.Machine.HtVerHead
import ShrincsGolfCandidate.S2795.Machine.HtVerLeaf
import ShrincsGolfCandidate.S2795.Machine.HtVerTail

/-! # `ht_verify`: one layer, four layers, the whole routine -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

shrincs_block b0 := symRun { noAlias := true } (sl 0 9) (pcv 0) 60
shrincs_block b231 := symRun { noAlias := true } (sl 231 2) (pcv 231) 60
shrincs_block b233 := symRun { noAlias := true } (sl 233 1) (pcv 233) 60
shrincs_block b234 := symRun { noAlias := true } (sl 234 3) (pcv 234) 60

/-! ### One layer -/

theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (authTop : Node) (l : Nat) (msg : Node × Node) :
    verifyLayerM q sg authTop l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => (do
          let ends ← seqM (fun c => htChainM l (htTree l q.nat) (q.leafAt l) c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (sg.chainLike (1 + htChainOff l + c))) (htL l) 0
          hQuery (wireWotsLeaf l (htTree l q.nat) (q.leafAt l) ends)) >>= fun la => tailM q sg authTop auth0 l (merkleNodeOf 0 la)) := by
  unfold verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO
  rcases decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  cases auth0Join l (sg.carried (l + 1)) c with
  | none => rfl
  | some nd => simp only [bind_assoc]; rfl

/-- Memory that a layer changes: neither the saved return address nor anything that the next layer reads. -/
abbrev lyRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (spn s0 - 48, spn s0), (spn s0 + 104, spn s0 + 152)]

theorem layer_spec (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 9)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hm : MsgAt s0 s msg) :
    SimRun verifyImage s (verifyLayerM gd.pos p authTop l msg) 24375 (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c 24898 (htV l + 25) ∧
      match o with
      | none => t.pc = pcv 233
      | some r => Done s0 t l r) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ lyRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (lyRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside (lyRng s0) s t → Fr s0 t := fun h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  rw [verifyLayerM_eq]
  have h1 := SimRun.then_steps_var (M := 13056) (head_hash V hl hF hpc hx2 hx8 hm.1 hm.2)
    (Q := fun t a c => LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c 13628 1 ∧
      match headO p l a with
      | none => t.pc = pcv 233
      | some (ds, nd) => t.pc = pcv 89 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ NdA t 0x1360 nd) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp)) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide), (u5.mono (by decide)).trans tr hid (by decide), (sub _ (by simp) u6).trans (sub _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := 10410 + 860) (fun t a c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by decide) (by omega), t5⟩).conseq (by decide) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4⟩ := t5
    refine SimRun.bind_flat (leaf_spec V hl hlf q2 (big t3) t1 q3 q1) (fun u la c' hu _ => ?_)
    obtain ⟨u1, u2, u3, u4, u5⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    have n0 : NdA u 0x1360 nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1378 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq _ (by omega) (by omega)).trans q4.2.2⟩
    refine (tail_spec V (big mu) hl (t1.keep u3 (by decide)) u1 u2 n0).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans v2 hid hid, mu.trans (sub _ (by simp) v3), costMono (costAdd t4 (costAdd u5 v4)) (by decide) (by omega), v1⟩

/-! ### All layers -/

/-- Compressions of layers `l` to `l + n`. -/
def blks : Nat → Nat → Nat
  | 0, l => htV l + 25
  | n + 1, l => htV l + 25 + blks n (l + 1)

theorem layers_spec (V : Env s0 gd p authTop) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 9 →
    s.getReg .x2 = BitVec.ofNat 64 (spn s0) → s.getReg .x8 = BitVec.ofNat 64 l → MsgAt s0 s msg →
    SimRun verifyImage s (layersM gd.pos p authTop n l msg) (24375 * (n + 1)) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c (24898 * (n + 1)) (blks n l) ∧ match o with
      | none => t.pc = pcv 233
      | some raw => t.pc = pcv 231 ∧ HoutAt t raw) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx8 hm
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V (by omega) hF hpc hx2 hx8 hm) (m₂ := 0) (fun t o c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | r
    · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by decide) le_rfl, t4⟩
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, q2⟩
      · omega
      · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by decide) le_rfl, q1, q2⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx8 hm
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V (by omega) hF hpc hx2 hx8 hm) (m₂ := 24375 * (n + 1)) (fun t o c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | r
    · exact (simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by omega) (by unfold blks; omega), t4⟩).conseq (by omega) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q3⟩ | ⟨h, _⟩
      swap
      · omega
      have hFt : Fr s0 t := hF.step t2 (by
        simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        omega)
      refine (ih (l + 1) r.1 t (by omega) hFt q1 ((t1 .x2 (by decide)).trans hx2) q2 q3).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4⟩ _
      exact ⟨t1.trans u1 hid hid, t2.trans u2, costMono (costAdd t3 u3) (by omega) le_rfl, u4⟩

/-! ### Entry and exit -/

theorem entry (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    ∃ t, Steps verifyImage s0 9 9 t ∧ t.pc = pcv 9 ∧ t.getReg .x2 = BitVec.ofNat 64 (spn s0) ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧ MsgAt s0 t msg ∧
      t.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 ∧ RegsPreserved [.x2, .x8] s0 t ∧ Fr s0 t := by
  have hsp := V.spn_spec
  have e2 : s0.getReg .x2 = BitVec.ofNat 64 (spn s0 + 160) := by rw [← hsp.2.2.2]; simp
  have hk : ∀ k ≤ 160, s0.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 160 + k) = BitVec.ofNat 64 (spn s0 + k) := fun k hk => by
    rw [e2, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have o0 : s0.getReg .x2 + 18446744073709551456#64 = BitVec.ofNat 64 (spn s0 + 0) := hk 0 (by decide)
  have o104 : s0.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (spn s0 + 104) := hk 104 (by decide)
  have o112 : s0.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (spn s0 + 112) := hk 112 (by decide)
  have o120 : s0.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (spn s0 + 120) := hk 120 (by decide)
  have o128 : s0.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (spn s0 + 128) := hk 128 (by decide)
  have o136 : s0.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (spn s0 + 136) := hk 136 (by decide)
  have o144 : s0.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (spn s0 + 144) := hk 144 (by decide)
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144]
    exact ⟨sp_valid V 144 (by decide) (by decide), sp_valid V 136 (by decide) (by decide), sp_valid V 128 (by decide) (by decide), sp_valid V 120 (by decide) (by decide), sp_valid V 112 (by decide) (by decide), sp_valid V 104 (by decide) (by decide), sp_valid V 0 (by decide) (by decide)⟩)
  have g : ∀ k < 160, (b0.res.toState s0).getMem (BitVec.ofNat 64 (spn s0 + k)) = if k = 144 then s0.getReg .x15 else if k = 136 then s0.getReg .x14 else
      if k = 128 then s0.getReg .x13 else if k = 120 then s0.getReg .x12 else if k = 112 then s0.getReg .x11 else if k = 104 then s0.getReg .x10 else
      if k = 0 then s0.getReg .x1 else s0.getMem (BitVec.ofNat 64 (spn s0 + k)) := fun k hk => by
    simp only [Result.toState, SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144]
    simp only [sp_eq V k _ hk, Nat.reduceLT]
  refine ⟨_, s1, rfl, o0, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, SymState.regsPreserved rfl s0 _, fun a ha => ?_⟩
  · exact (g 104 (by decide)).trans hL.1
  · exact (g 112 (by decide)).trans hL.2.1
  · exact (g 120 (by decide)).trans hL.2.2
  · exact (g 128 (by decide)).trans hR.1
  · exact (g 136 (by decide)).trans hR.2.1
  · exact (g 144 (by decide)).trans hR.2.2
  · exact g 0 (by decide)
  · have h := ha (stk s0 208) (by simp)
    simp only [stk, hsp.2.2.2] at h
    apply memEval_eq_of_ne
    simp only [b0.res, List.forall_mem_cons, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega)

/-- `hv_ret`. -/
theorem leave (V : Env s0 gd p authTop) {s : MachineState} (hpc : s.pc = pcv 234) (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0))
    (hra : s.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsp := V.spn_spec
  have s1 := stp b234 (by decide) s hpc (by
    simp only [Result.obligs, b234.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2, and_true]
    exact (sp_off (s0 := s0) 0).symm ▸ sp_valid V 0 (by decide) (by decide))
  refine ⟨_, s1, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState, SymState.toState_pc, b234.res, E.eval, BinOp.eval, hx2, hra]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b234.res, RegFile.get, E.eval, BinOp.eval, hx2]
    refine (sp_off 160).trans ?_
    rw [← hsp.2.2.2]; simp

theorem run_spec (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s0 (layersM gd.pos p authTop 3 0 msg) 112000 (fun t r c =>
      Ret s0 t allClob (rng s0) ∧ Cost c 110000 1740 ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw) := by
  have hsp := V.spn_spec
  obtain ⟨u, s1, u1, u2, u3, u4, u5, u6, u7⟩ := entry V hpc hL hR
  have h := simPre s1 (layers_spec V 3 0 msg u rfl u7 u1 u2 u3 u4) (Q := fun t o c => RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 99601 1740 ∧
      match o with
      | none => t.pc = pcv 233
      | some raw => t.pc = pcv 231 ∧ HoutAt t raw) (fun t o c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, costMono (costAdd (costSteps _ _) h3) (by decide) (by decide), h4⟩)
  refine (SimRun.then_steps_var (M := 5) h (Q := _) (fun t o c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  -- the return, after `a0` is set
  have fin : ∀ (v : MachineState) (n : Nat) (x : Word), n ≤ 2 → Steps verifyImage t n n v → v.pc = pcv 234 → v.getReg .x10 = x → RegsPreserved [.x10] t v →
      (∀ a, v.getMem a = t.getMem a) → ∃ w, Steps verifyImage t (n + 3) (n + 3) w ∧ Ret s0 w allClob (rng s0) ∧ w.getReg .x10 = x ∧ ∀ a, w.getMem a = t.getMem a := by
    intro v n x _ sv vp v10 vr vm
    have hra : v.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 := by
      rw [vm, t2 _ (by
        intro r hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega), u5]
    obtain ⟨w, sw, w1, w2, w3, w4⟩ := leave V vp (((vr .x2 (by decide)).trans (t1 .x2 (by decide))).trans u2) hra
    refine ⟨w, sv.trans sw, ⟨w1, fun r hr => ?_, ?_⟩, (w3 .x10 (by decide)).trans v10, fun a => (w4 a).trans (vm a)⟩
    · by_cases h2 : r = .x2
      · rw [h2, w2]
      · have e1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
        have e8 : r ≠ .x8 := fun h => hr (h ▸ by decide)
        have e10 : r ≠ .x10 := fun h => hr (h ▸ by decide)
        rw [w3 r (by simp [h2, e1]), vr r (by simp [e10]), t1 r hr, u6 r (by simp [h2, e8])]
    · refine Fr.step u7 (rs := lyRng s0) (fun a ha => ((w4 a).trans (vm a)).trans (t2 a ha)) ?_
      simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      omega
  rcases o with _ | raw
  · obtain ⟨w, sw, w1, w2, _⟩ := fin _ _ 0#64 (by decide) (stp b233 (by decide) t t4 (by simp [Result.obligs, b233.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2⟩
  · obtain ⟨w, sw, w1, w2, w3⟩ := fin _ _ 1#64 (by decide) (stp b231 (by decide) t t4.1 (by simp [Result.obligs, b231.res, Oblig.all])) rfl rfl (SymState.regsPreserved rfl t _)
      (SymState.memEq_of_nil rfl t _)
    exact ⟨_, _, w, by decide, sw, w1, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), w2, fun i hi => (w3 _).trans (t4.2 i hi)⟩

end ShrincsGolfCandidate.S2795.Machine.HtVer
