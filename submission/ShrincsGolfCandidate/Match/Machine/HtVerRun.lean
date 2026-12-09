import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.HtVerHead
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.HtVerTail

/-! # `ht_verify`: one layer, four layers, the whole routine -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {pk : PublicKey} {gd : GoodDigest} {p : ParsedSig} {carry : Nat}

shrincs_block b0 := symRun { noAlias := true } (sl 0 15) (pcv 0) 60
shrincs_block b238 := symRun { noAlias := true } (sl 227 1) (pcv 227) 60

/-! ### One layer -/

theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (l : Nat) (msg : Node × Node) :
    verifyLayerM q sg l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => leafO l (htTree l q.nat) (q.leafAt l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun o => match o with
          | none => pure none
          | some la => tailM q sg auth0 l la) := by
  unfold verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO leafO
  rcases decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  by_cases h : FoldOK l ds
  · rw [if_neg (not_not.2 h)]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_pos h, bind_map_left]; rfl
  · rw [if_pos h]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_neg h, pure_bind]

/-- Memory that a layer changes: neither the saved return address nor anything that the next layer reads. -/
abbrev lyRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x19c0), (0x3900, 0x3bd0), (spn s0 - 48, spn s0), (spn s0 + 104, spn s0 + 160)]

/-- The same before the climb: the slot address stays. -/
abbrev hlRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x19c0), (0x3900, 0x3bd0), (spn s0 - 48, spn s0)]

theorem layer_spec (V : Env s0 pk gd p carry) (X : FoldV) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 15)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hm : MsgAt s0 s msg) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (verifyLayerM gd.pos p l msg) 28325 (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c 28848 (htV l + 11) ∧
      match o with
      | none => t.pc = FAILT
      | some r => Done gd.pos s0 t l r) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ lyRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (lyRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have sub' : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ hlRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (hlRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside (lyRng s0) s t → Fr s0 t := fun h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  rw [verifyLayerM_eq]
  have h1 := SimRun.then_steps_var (M := 13056) (head_hash V hl hF hpc hx2 hx8 hm.1 hm.2)
    (Q := fun t a c => LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ RegsPreserved allClob s t ∧ MemEqOutside (hlRng s0) s t ∧ Cost c 13628 1 ∧
      match headO p l a with
      | none => t.pc = FAILT
      | some (ds, nd) => t.pc = pcv 91 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp)) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide), (u5.mono (by decide)).trans tr hid (by decide), (sub' _ (by simp) u6).trans (sub' _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := 14520 + 700) (fun t a c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3h, t4, t5⟩ := ht
  have t3 : MemEqOutside (lyRng s0) s t := sub _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) t3h
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by decide) (by omega), t5⟩).conseq (by decide) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4⟩ := t5
    refine SimRun.bind_flat (leaf_spec V X hl hlf q2 (big t3) t1 q3 q1) (fun u o c' hu _ => ?_)
    obtain ⟨u3, u4, u5, u1⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    rcases o with _ | la
    · exact (simPure _ (Steps.refl u) ⟨t2.trans u3 hid (by decide), mu, costMono (costAdd t4 (costAdd u5 (costSteps 0 0))) (by decide) (by omega), u1⟩).conseq (by decide) (fun _ _ _ h _ => h)
    obtain ⟨u1, raw, rfl, u2⟩ := u1
    have n0 : A0 u nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq _ (by omega) (by omega)).trans q4.2.2.1, q4.2.2.2⟩
    have hPu : PtrAt s0 u (laySlot gd.pos l) := ((t3h.trans (sub' _ (by simp) u4)) _ (by
      intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)).trans hP
    refine (tail_spec V (big mu) hl (t1.keep u3 (by decide)) u1 u2 n0 hPu).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans v2 hid hid, mu.trans (sub _ (by simp) v3), costMono (costAdd t4 (costAdd u5 v4)) (by decide) (by omega), v1⟩

/-! ### All layers -/

/-- Compressions of layers `l` to `l + n`. -/
def blks : Nat → Nat → Nat
  | 0, l => htV l + 11
  | n + 1, l => htV l + 11 + blks n (l + 1)

theorem layers_spec (V : Env s0 pk gd p carry) (X : FoldV) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 15 →
    s.getReg .x2 = BitVec.ofNat 64 (spn s0) → s.getReg .x8 = BitVec.ofNat 64 l → MsgAt s0 s msg → PtrAt s0 s (laySlot gd.pos l) →
    SimRun verifyImage s (layers4M gd.pos p n l msg) (28325 * (n + 1)) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c (28848 * (n + 1)) (blks n l) ∧ match o with
      | none => t.pc = FAILT
      | some r => t.pc = VF_PC_vf_try_top3 ∧ Nd s0 3 0 (gd.pos.leafAt 3) 36 8 (leafIdx 3 (gd.pos.leafAt 3) / 2 ^ (pathLen 3 (gd.pos.leafAt 3) - 1)) 0 r.1 t) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [layers4M]
    refine (layer_spec V X (by omega) hF hpc hx2 hx8 hm hP).conseq le_rfl (fun t o c ht _ => ?_)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    refine ⟨t1, t2, costMono t3 (by decide) le_rfl, ?_⟩
    rcases o with _ | r
    · exact t4
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, q2⟩
      · omega
      · exact ⟨q1, q2⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx8 hm hP
    rw [layers4M]
    refine (SimRun.bind_flat (layer_spec V X (by omega) hF hpc hx2 hx8 hm hP) (m₂ := 28325 * (n + 1)) (fun t o c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | m
    · exact (simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by omega) (by unfold blks; omega), t4⟩).conseq (by omega) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q3, q5⟩ | ⟨h, _⟩
      swap
      · omega
      have hFt : Fr s0 t := hF.step t2 (by
        simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        omega)
      refine (ih (l + 1) m t (by omega) hFt q1 ((t1 .x2 (by decide)).trans hx2) q2 q3 q5).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4⟩ _
      exact ⟨t1.trans u1 hid hid, t2.trans u2, costMono (costAdd t3 u3) (by omega) le_rfl, u4⟩

/-! ### Entry and exit -/

theorem entry (V : Env s0 pk gd p carry) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    ∃ t, Steps verifyImage s0 15 15 t ∧ t.pc = pcv 15 ∧ t.getReg .x2 = BitVec.ofNat 64 (spn s0) ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧ MsgAt s0 t msg ∧ PtrAt s0 t (laySlot gd.pos 0) ∧
      RegsPreserved [.x2, .x5, .x6, .x8] s0 t ∧ Fr s0 t := by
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
  have o152 : s0.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (spn s0 + 152) := hk 152 (by decide)
  have gU : s0.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := V.dig.uLog
  have hU : gd.pos.uLog < 32 := by
    have h1 := shallow_le 1 _ (by decide) gd.pos.lf1.isLt
    have h3 := shallow_le 3 _ (by decide) gd.pos.lf3.isLt
    unfold HTPos.uLog HTPos.sh; omega
  have ne : ∀ k < 160, BitVec.ofNat 64 (spn s0 + k) ≠ 4376#64 := fun k hk => ofNat_ne (b := 4376) (by omega) (by decide) (by omega)
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp [sp_valid V, ne, show accessValid 4376#64 8 = true by decide, Ne.symm (ne _ _)])
  have wU : BitVec.ofNat 64 gd.pos.uLog <<< 5 + 12448#64 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) := by
    rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega)]; exact (bv_ofNat_add _ 12448).trans (congrArg _ (by simp only [laySlot, mnodeA]; omega))
  have g : ∀ k < 160, (b0.res.toState s0).getMem (BitVec.ofNat 64 (spn s0 + k)) = if k = 152 then BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) else if k = 144 then s0.getReg .x15 else if k = 136 then s0.getReg .x14 else if k = 128 then s0.getReg .x13 else if k = 120 then s0.getReg .x12 else if k = 112 then s0.getReg .x11 else if k = 104 then s0.getReg .x10 else
      s0.getMem (BitVec.ofNat 64 (spn s0 + k)) := fun k hk => by
    rw [← wU, ← gU]
    simp only [Result.toState, SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, BinOp.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    simp only [sp_eq V k _ hk, Nat.reduceLT]
    rfl
  refine ⟨_, s1, rfl, o0, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, g 152 (by decide), SymState.regsPreserved rfl s0 _, fun a ha => ?_⟩
  · exact (g 104 (by decide)).trans hL.1
  · exact (g 112 (by decide)).trans hL.2.1
  · exact (g 120 (by decide)).trans hL.2.2
  · exact (g 128 (by decide)).trans hR.1
  · exact (g 136 (by decide)).trans hR.2.1
  · exact (g 144 (by decide)).trans hR.2.2
  · have h := ha (stk s0 208) (by simp)
    simp only [stk, hsp.2.2.2] at h
    apply memEval_eq_of_ne
    simp only [b0.res, List.forall_mem_cons, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144, o152]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega)

/-- The whole routine. A failed layer and a top sibling that no `b` completes go to the failing exit of `vf_start`; when
`vf_try_top3` finds the public key, one jump goes to the accepting exit. The stack pointer stays where the prologue put it. -/
theorem run_spec (V : Env s0 pk gd p carry) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s0 (layersTopM pk gd.pos p carry msg) 118500 (fun t ok c =>
      Cost c 117000 1740 ∧
      match ok with
      | false => t.pc = 0x1108#64
      | true => t.pc = 0x10fc#64) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have X : FoldV := ⟨runFoldLow_VF, runFoldHigh_VF, foldBuf_VF, foldOk_VF⟩
  have hsp := V.spn_spec
  obtain ⟨u, s1, u1, u2, u3, u4, uP, u6, u7⟩ := entry V hpc hL hR
  have hL4 := simPre s1 (layers_spec V X 3 0 msg u rfl u7 u1 u2 u3 u4 uP) (Q := fun t o c => RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 115408 1731 ∧
      match o with
      | none => t.pc = FAILT
      | some r => t.pc = VF_PC_vf_try_top3 ∧ Nd s0 3 0 (gd.pos.leafAt 3) 36 8 (leafIdx 3 (gd.pos.leafAt 3) / 2 ^ (pathLen 3 (gd.pos.leafAt 3) - 1)) 0 r.1 t)
      (fun t o c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, costMono (costAdd (costSteps _ _) h3) (by decide) (by decide), h4⟩)
  have hTop : SimRun verifyImage s0 (layersTopM pk gd.pos p carry msg) (15 + 28325 * 4 + 200) (fun t ok c =>
      RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 115608 1734 ∧
      match ok with
      | false => t.pc = FAILT
      | true => t.pc = pcv 227 ∧ t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64) := by
    unfold layersTopM
    refine SimRun.bind_flat hL4 (m₂ := 200) (fun t o c ht _ => ?_)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨nd3, _⟩
    · exact (simPure false (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by decide) (by decide), t4⟩).conseq (by decide) (fun _ _ _ h _ => h)
    · obtain ⟨tp, tNd⟩ := t4
      have hFt : Fr s0 t := u7.step t2 (by
        simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        omega)
      refine (try_top3_spec V hFt tp tNd).conseq le_rfl ?_
      rintro v ok k ⟨v1, v2, v3, v4⟩ _
      exact ⟨t1.trans v1 hid hid, t2.trans (fun a ha => v2 a fun r hr => ha r (by simp at hr; simp [hr])),
        costMono (costAdd t3 v3) (by decide) (by decide), v4⟩
  refine (SimRun.then_steps_var (M := 5) hTop (Q := _) (fun t ok c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨-, -, t3, t4⟩ := ht
  -- either exit is one jump: to the failing exit of `vf_start`, or to its accepting exit
  cases ok with
  | false =>
    exact ⟨_, _, _, by decide, stpt t40 (by decide) t (t4.trans (by decide)) (by simp [Result.obligs, t40.res, Oblig.all]),
      costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), rfl⟩
  | true =>
    exact ⟨_, _, _, by decide, stp b238 (by decide) t t4.1 (by simp [Result.obligs, b238.res, Oblig.all]),
      costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), rfl⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
